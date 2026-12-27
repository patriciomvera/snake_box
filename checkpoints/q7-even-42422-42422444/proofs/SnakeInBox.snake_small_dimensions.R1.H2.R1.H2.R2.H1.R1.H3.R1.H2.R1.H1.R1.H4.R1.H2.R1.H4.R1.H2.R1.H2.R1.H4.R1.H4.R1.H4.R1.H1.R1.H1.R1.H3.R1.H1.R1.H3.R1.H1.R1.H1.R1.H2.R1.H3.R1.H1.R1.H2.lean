import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 90117) (lf 90117)) (node (lf 123156108132496) (lf 8486484157588052852788) (lf 123156108132496) (lf 123156108132496)) (node (lf 118761216065672) (lf 134703462809670) (lf 118761216065672) (lf 118761216065672)) (node (lf 1071986469458690250) (lf 8781559999676346351658) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 86321394720901) (lf 1053958868151468043) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 1117019159478976566) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 6493929530858903093260) (lf 16040714443) (lf 16040714443)) (lf 974931)) (node (node (lf 10403094675) (lf 8412553052910864777244) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 8486511192379956658252) (lf 3691405347) (lf 3691405347)) (node (lf 14094483606) (lf 7453376399873705295892) (lf 14094483606) (lf 14094483606)) (lf 3178765)) (node (node (lf 120409073901723) (lf 8412634126500250615852) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7453340377673756033056) (lf 6913040483) (lf 6913040483)) (lf 3178833))) (node (node (node (lf 1597575) (lf 123154362794038) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 8855491096656953032756) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206509461699) (lf 7453151213295266594824) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 936859785516154954) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1035951066443415563) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 8486511182484352008250) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353743) (lf 76972793561100) (lf 132506252353743) (lf 132506252353743)) (lf 2007221)) (node (node (lf 5704425477) (lf 9150539909450900865052) (lf 5704425477) (lf 5704425477)) (node (lf 1098979476296319124) (lf 8486511196778003169364) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909840411) (lf 828753600967917590) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 88521223397525) (lf 8634085127377715462188) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150469) (lf 1103500665894404116) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 96764002959396) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1116994970222805003) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 136347495432246) (lf 15503515811) (lf 15503515811)) (node (lf 43985633050636) (lf 7453250292487068925960) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507192058031) (lf 909835982688829510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695879) (lf 1080992560946429963) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 981901273039798336) (lf 11879702699) (lf 11879702699)) (node (lf 12470404363979179180050) (lf 7674755338759085572108) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2007277)) (node (node (lf 954862087519248516) (lf 9150620974244193681436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34088820293658) (lf 8634085152666482901082) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101305037) (lf 7453205266386399789082) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 2214846487) (lf 1026919677798301748) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 16442523684) (lf 14295801989) (lf 14295801989)) (node (lf 61029808136231) (lf 855785095410728998) (lf 61029808136231) (lf 61029808136231)) (lf 981870486713761803))) (node (node (node (lf 1122313) (lf 136347495432203) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1026940568519524406) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 666609713080860684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129789796432)) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1117015860944044096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216432660) (lf 792714901499183124) (lf 48384216432660) (lf 48384216432660)) (lf 3162371)) (node (node (lf 48380659269640) (lf 1008900880973873196) (lf 48380659269640) (lf 48380659269640)) (node (lf 35738356211743) (lf 9150621011627589025888) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332622901280) (lf 7969903251635556663322) (lf 53332622901280) (lf 53332622901280)) (lf 3309887)) (node (node (lf 1318945) (lf 1116991671687970868) (lf 1318945) (lf 1318945)) (node (lf 1892551) (lf 134703329247300) (lf 1892551) (lf 1892551)) (node (lf 1621361844068098150) (lf 8781559997477323096102) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 954857684640038923)))) (node (node (node (node (lf 155659) (lf 1035926877187244043) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1103500669920936016) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7453376415266868084784) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 1117009263874179083) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 1026922976333267002) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 828747003226963980) (lf 62128917192781) (lf 62128917192781)) (lf 679987)) (node (node (lf 12013723795) (lf 1026906483658850332) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8855464088253328293964) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 909808495569223700) (lf 8120901717) (lf 8120901717)) (lf 3293453)) (node (node (lf 981886983952629915) (lf 8043735273822407524396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15235326147) (lf 1103496267310956556) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 7969903254934091546656) (lf 7181459523) (lf 7181459523)) (lf 3342673))) (node (node (node (lf 873787397950718084) (lf 126452897726518) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275589) (lf 1008908577555300406) (lf 55528894275589) (lf 55528894275589)) (node (lf 1053955576194228418) (lf 7453160220494521352200) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856897103) (lf 1071967774337515594) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 1080987063388209163) (lf 647179) (lf 647179)) (node (lf 129754184654988) (lf 8486529196882861523002) (lf 129754184654988) (lf 129754184654988)) (node (lf 132506252353741) (lf 7231889365801174908940) (lf 132506252353741) (lf 132506252353741)) (lf 2039929)) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680279) (lf 8486529211176512684116) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733439179) (lf 909828289865531414) (lf 121510733439179) (lf 121510733439179)) (lf 3326235)) (node (node (lf 121506572230797) (lf 8855464070661142249516) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 134702523662358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57181383442468) (lf 909834881834975268) (lf 57181383442468) (lf 57181383442468)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 119855827861568) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 1035940071326974006) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 7453340364479616499720) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 1071965570348073030) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 927837191354318982) (lf 1117024657037197323) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 1053958868151468096) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8781559983183671934988) (lf 14295916691) (lf 14295916691)) (lf 17248936127)) (node (node (lf 10671546515) (lf 810742494550982700) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 8634103167064992415834) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 7453232287984164061210) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 4228112411) (lf 1116991671687888948) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1103492970520854566) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 936849888703545382) (lf 127008828350631) (lf 127008828350631)) (lf 1026906483658555403))) (node (node (node (lf 1122437) (lf 1053954470104891403) (lf 1122437) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 1117012562409111606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 828743704692031500) (lf 6376005711) (lf 6376005711)) (lf 132507192107185)) (node (node (lf 10805715081) (lf 9150395794262824747036) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1080990361923141696) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 7453232284685629177876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3252619)) (node (node (lf 50031738707987) (lf 1080958476085542956) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 8634112179761805312100) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 972862188887408666) (lf 123709890896033) (lf 123709890896033)) (lf 3227973)) (node (node (lf 53328528777233) (lf 8633995059783214399540) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564253893) (lf 134704671424600) (lf 14564253893) (lf 14564253893)) (node (lf 61030076604459) (lf 7969786166841337839658) (lf 61030076604459) (lf 61030076604459)) (lf 1053936877918584843)))) (node (node (node (node (lf 548883) (lf 1116991671687872519) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150593965840568942644) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 134706147213416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 909823888732012592) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309604) (lf 8265096210403906191418) (lf 26391299309604) (lf 26391299309604)) (node (lf 12396716465226540220432) (lf 7969687071156861091852) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 8265060165114212745244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 9150639015030982262860) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777877) (lf 6125039690877872898070) (lf 1777877) (lf 1777877)) (lf 3244303)) (node (node (lf 18143888236565) (lf 8634031084182186917932) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 134700106809364) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 101166210138148) (lf 15369789635) (lf 15369789635)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 136347495350279) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1116994970222805046) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 828750301493461000) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 7674755366246876266558) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 1053967664244621323) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 9150620990736868098106) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 765688909446594572) (lf 15101206673) (lf 15101206673)) (lf 8121139288)) (node (node (lf 117108525670533) (lf 8855446047466539712540) (lf 117108525670533) (lf 117108525670533)) (node (lf 531458844581576726) (lf 8634112170965712289876) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 120960977551514) (lf 7453376400973216923670) (lf 120960977551514) (lf 120960977551514)) (lf 3178789)) (node (node (lf 121506572181645) (lf 9150638997438796218412) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543875) (lf 1103492969715548186) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260036) (lf 111056983244836) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 128651921014795))) (node (node (node (lf 73735) (lf 125353386082368) (lf 73735) (lf 73735)) (node (lf 12349472934) (lf 981901273039798326) (lf 12349472934) (lf 12349472934)) (node (lf 121510062301325) (lf 7969903241739952013320) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 8781587038866296668234) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 8486276978811053899804) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1026940568519524416) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 7453160227091591118868) (lf 14698569923) (lf 14698569923)) (lf 17181819070)) (node (node (lf 5972877333) (lf 8486313016404165951532) (lf 5972877333) (lf 5972877333)) (node (lf 104466155454618) (lf 9150621008329054142554) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913153249393756454942) (lf 765696605356900378) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178801)) (node (node (lf 6375858207) (lf 8855274923874838855732) (lf 6375858207) (lf 6375858207)) (node (lf 1468216364241534982) (lf 1103492970789290026) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 127008761233574) (lf 1071957877524906022) (lf 127008761233574) (lf 127008761233574)) (lf 1116978477548142599))) (node (node (node (lf 352267) (lf 981901273039798283) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 1080987063388209206) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 141303419117745)) (node (node (lf 14027071633) (lf 954848888547098652) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 1117024657037197376) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 891813891221798932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326211)) (node (node (lf 85232590957989897410068490) (lf 9150422824656682041388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362584112) (lf 9150666049822886068324) (lf 4362584112) (lf 4362584112)) (node (lf 141302345375905) (lf 828753601639006240) (lf 141302345375905) (lf 141302345375905)) (lf 3227975)) (node (node (lf 53330676293649) (lf 8265096207105371308084) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253833) (lf 1103492972131467326) (lf 14564253833) (lf 14564253833)) (node (lf 58830449360938) (lf 101166479114282) (lf 58830449360938) (lf 58830449360938)) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 4295409675) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 9150611980239078457396) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 6493884492663606050824) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 909834889216999492) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453732493) (lf 1117012562409111563) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 8412697184591615311930) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 7969714092754625363980) (lf 123709085573325) (lf 123709085573325)) (lf 134155586912434)) (node (node (lf 29139004465171) (lf 8412670146501176623132) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140413874196) (lf 8486484175180238897236) (lf 29140413874196) (lf 29140413874196)) (node (lf 2040025) (lf 7969714098252183502870) (lf 2040025) (lf 2040025)) (lf 3227927)) (node (node (lf 17594132414484) (lf 8412697176895033917484) (lf 17594132414484) (lf 17594132414484)) (node (lf 55530505150531) (lf 1103486372243030036) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 972870983906312228) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 981886979388424203) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 125351036977206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 792708304429416456) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 8781560010671462629438) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 1053968763756265483) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1035940071326974016) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 909828289194442764) (lf 1728595) (lf 1728595)) (lf 1153058410180837560)) (node (node (lf 954848892909928580) (lf 8855464061865049227292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 909809595080851478) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 990878240020267148) (lf 918833285130797108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295867589) (lf 134700912672800) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 828755801064947750) (lf 61029942616135) (lf 61029942616135)) (lf 837755296490422283))) (node (node (node (lf 1122439) (lf 128651921014848) (lf 1122439) (lf 1122439)) (node (lf 12349472904) (lf 1053958868151468086) (lf 12349472904) (lf 12349472904)) (node (lf 8117504253868195217548) (lf 972852293282758664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1071967769371328586) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 810733698457960476) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 1117012562409111616) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 7969687075554907602964) (lf 48933972254741) (lf 48933972254741)) (lf 2105569)) (node (node (lf 2214764553) (lf 837764092583657516) (lf 2214764553) (lf 2214764553)) (node (lf 35738356244535) (lf 8634103170363527299168) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 7453340374375221149722) (lf 53332690018385) (lf 53332690018385)) (lf 3326257)) (node (node (lf 10671579287) (lf 1026919677798383668) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 1103500667773452336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 7674755353052736733222) (lf 66527500755045) (lf 66527500755045)) (lf 837764092583575563))) (node (node (node (lf 80999653353768227677749252) (lf 1026937272333533268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 1080989262411497526) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 666609717644263436) (lf 14027448523) (lf 14027448523)) (lf 9445818464107209818288)) (node (node (lf 1812111379) (lf 1053928081825644572) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8855392030659290234956) (lf 3691421747) (lf 3691421747)) (node (lf 14497235142) (lf 101165002719252) (lf 14497235142) (lf 14497235142)) (lf 3227913)) (node (node (lf 120407060603027) (lf 1116987273641459756) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 9150666053121420951658) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 7453277327278972731424) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162443)) (node (node (lf 88521290514576) (lf 8855392017465150701620) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564335753) (lf 1103512763743715396) (lf 14564335753) (lf 14564335753)) (node (lf 131407411962059) (lf 7674755355251759988778) (lf 131407411962059) (lf 131407411962059)) (lf 918833285130780683))))) (node (node (node (node (node (lf 155653) (lf 1008905279020367883) (lf 155653) (lf 155653)) (node (lf 123156108116112) (lf 8634058110177997701172) (lf 123156108116112) (lf 123156108116112)) (node (lf 118761216049288) (lf 1103512763877933126) (lf 118761216049288) (lf 118761216049288)) (node (lf 1071986469458690218) (lf 972878686393663536) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112709673787525) (lf 1080980466318344203) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578930204834) (lf 1080992560946430006) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714439) (lf 7453160222693544607756) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 12013707411) (lf 8633913981795782049820) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 9150593979034708475980) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 7674755343157132083220) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 120409073868947) (lf 8486421102795223040044) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570650179) (lf 1103469879031496716) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 7453367399271520305184) (lf 7181475939) (lf 7181475939)) (lf 3211601))) (node (node (node (lf 1335443) (lf 123151745204235) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 9150639001836842729524) (lf 29140078338053) (lf 29140078338053)) (node (lf 129207314800843) (lf 7969660047360073564168) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 972888582535184458) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 1053965467167572064) (lf 647185) (lf 647185)) (node (lf 129754184655018) (lf 8634085135074296856634) (lf 129754184655018) (lf 129754184655018)) (node (lf 15101206733) (lf 828753600296828940) (lf 15101206733) (lf 15101206733)) (lf 8121147495)) (node (node (lf 5704687637) (lf 8265123215508996046876) (lf 5704687637) (lf 5704687637)) (node (lf 134152566751380) (lf 8634085149367948017748) (lf 134152566751380) (lf 134152566751380)) (node (lf 51683154083914) (lf 7453232285785140805654) (lf 51683154083914) (lf 51683154083914)) (lf 3244315)) (node (node (lf 88521223397517) (lf 8855446056262632734764) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 134700107284500) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139264549) (lf 111063023042596) (lf 57731139264549) (lf 57731139264549)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 112155286831115) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 954875276826345526) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 7453277314084833198088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 8781560015069509140550) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433759) (lf 1117021359509012586) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1008922871206674496) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 7969903243938975268876) (lf 1745107) (lf 1745107)) (lf 2007261)) (node (node (lf 1237015) (lf 8855491083462813499420) (lf 1237015) (lf 1237015)) (node (lf 34088820228122) (lf 8855446081551400173658) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101304989) (lf 7969714100451206758426) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 4228128799) (lf 1035926877187260468) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 134706147213348) (lf 15369543813) (lf 15369543813)) (node (lf 4353927054535982596166) (lf 882806693175001126) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1008892087498440732))) (node (node (node (lf 1140924421) (lf 954875276826345483) (lf 1140924421) (lf 1140924421)) (node (lf 58827831861283) (lf 1035947767908483126) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 62129789796400)) (node (node (lf 10805715085) (lf 8486313007608072929308) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1035953265466703936) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 101165002162196) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 1269787) (lf 1026915279751790636) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8855491120846208843872) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622835744) (lf 909811793433018394) (lf 53332622835744) (lf 53332622835744)) (lf 3350935)) (node (node (lf 53330676293663) (lf 7822338320538517733428) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503777987) (lf 134703463465030) (lf 15503777987) (lf 15503777987)) (node (lf 1621361844068098148) (lf 972868785957175334) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1008900883591462956)))) (node (node (node (node (lf 286731) (lf 1053941277911760948) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 8486511179185817124916) (lf 3422855203) (lf 3422855203)) (node (lf 58829174300739) (lf 134704133898320) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175177963) (lf 7674755358550294872112) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293049477) (lf 1008926172358901850) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 1116994970222854202) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 7305604284502109274124) (lf 62127843418129) (lf 62127843418129)) (lf 64877763379250)) (node (node (lf 14161207443) (lf 1035913683047809052) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9150611993433217990732) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 8781559987581718446100) (lf 8120967257) (lf 8120967257)) (lf 3326221)) (node (node (lf 981886983818403986) (lf 8265096202707324796972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624729795) (lf 134699570413580) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 909815091967901728) (lf 7181459491) (lf 7181459491)) (lf 3277139))) (node (node (node (lf 1089541) (lf 126450682740747) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1026922976333217846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053962173398221003) (lf 7969669054559328321544) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856897071) (lf 114361558171728) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385031) (lf 1117015860944044039) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 8855464078357723643962) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 7305676342096147333132) (lf 123709085556881) (lf 123709085556881)) (lf 66528440295513)) (node (node (lf 117108525670547) (lf 8412724189696705167388) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 8634103163766457532500) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 972878684648833046) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 88521223348365) (lf 9150611975841031946284) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565911115702276) (lf 1103489670912180246) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 55531914428452) (lf 909835981346619428) (lf 55531914428452) (lf 55531914428452)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 119852807749643) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1053954470104891446) (lf 12416508041) (lf 12416508041)) (node (lf 121509793849485) (lf 7453367386077380771848) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411994799) (lf 7969930299621600002122) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 774704901438930972) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1080980466318344256) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 972854492306014220) (lf 1794259) (lf 1794259)) (lf 2097390)) (node (node (lf 86871553228934) (lf 7527082324569524437036) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 8855464095949909688410) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265136760400524181660) (lf 6494019610548032061466) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260715)) (node (node (lf 6375596059) (lf 8264979113515059462196) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1103500667102363686) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 972878685722574886) (lf 131407143297191) (lf 131407143297191)) (lf 1035913683047514123))) (node (node (node (lf 1187977) (lf 1080976068271767563) (lf 1187977) (lf 1187977)) (node (lf 90068884532267569981440010) (lf 1026943867054456886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (lf 141303419363537)) (node (node (lf 11879456905) (lf 837755296490635292) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 1117019159478976576) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 7453250299084138692628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 1116987273641377836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 8855473108646722584676) (lf 12819325087) (lf 12819325087)) (node (lf 141302345441489) (lf 101165807468576) (lf 141302345441489) (lf 141302345441489)) (lf 3342661)) (node (node (lf 53330676293661) (lf 8855355988668131672116) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277897) (lf 16443179102) (lf 13356277897) (lf 13356277897)) (node (lf 60480320979018) (lf 792726999885283370) (lf 60480320979018) (lf 60480320979018)) (lf 1080958476085461003)))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8486529193584326639668) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 5460866824533992112136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 8781560002974881234992) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907479523460) (lf 1035947767908483083) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26391299309580) (lf 8634031091878768312378) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396716473473078771728) (lf 8781343810401557757964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1859795)) (node (node (lf 1220629) (lf 8633995046589074866204) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9150666036628746534988) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 828750302432985110) (lf 16711885013) (lf 16711885013)) (lf 3260687)) (node (node (lf 18143888236557) (lf 8855392013067104190508) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1103473178103300116) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 909818389160312868) (lf 15369789603) (lf 15369789603)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 136348502523958) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 112155286831158) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 7453205256490795139080) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 7969903271426765963326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 1080989262411497483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 9150639005135377612858) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 7453277316283856453644) (lf 16174948497) (lf 16174948497)) (lf 8121024600)) (node (node (lf 117110136348821) (lf 9150593952646429409308) (lf 117110136348821) (lf 117110136348821)) (node (lf 531454995955236886) (lf 8855473099850629562452) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 990912328639266970) (lf 7674755344256643710998) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 720662262378037388) (lf 9150666019036560490540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 134702523744288) (lf 117111747289283) (lf 117111747289283)) (node (lf 134156258156740) (lf 111057654333476) (lf 134156258156740) (lf 134156258156740)) (lf 136348502523915))) (node (node (node (lf 188423) (lf 125351036977163) (lf 188423) (lf 188423)) (node (lf 11812520072) (lf 1008922871206674486) (lf 11812520072) (lf 11812520072)) (node (lf 130306155323533) (lf 909801897828368392) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 972888576495386698) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 8633850931400998748188) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 1035947767908483136) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 7969669061156398088212) (lf 14698569875) (lf 14698569875)) (lf 1949886)) (node (node (lf 2214780937) (lf 8633886968994110799916) (lf 2214780937) (lf 2214780937)) (node (lf 104466155389082) (lf 9150639022727563657306) (lf 104466155389082) (lf 104466155389082)) (node (lf 1576312652513787934) (lf 7453277323980437848090) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211569)) (node (node (lf 10805829787) (lf 9150422829054728552500) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 134701583761450) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857387475110) (lf 7453340380972290916390) (lf 130857387475110) (lf 130857387475110)) (lf 1116978477548142603))) (node (node (node (lf 614411) (lf 1008922871206674439) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 1117015860944044086) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837136)) (node (node (lf 14027202705) (lf 1008892084880850972) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8043735291414593568844) (lf 16174686353) (lf 16174686353)) (node (lf 14564352199) (lf 909828289731313684) (lf 14564352199) (lf 14564352199)) (lf 3350935)) (node (node (lf 102815008792731) (lf 918828887084367916) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362584096) (lf 8855491124144743727206) (lf 4362584096) (lf 4362584096)) (node (lf 1153045214430691536) (lf 7305658338692754096160) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3260743)) (node (node (lf 87046201075363972919820304) (lf 8412670159695316156468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335813) (lf 1103490773510832196) (lf 14564335813) (lf 14564335813)) (node (lf 131407546245323) (lf 7453340383171314171946) (lf 131407546245323) (lf 131407546245323)) (lf 98959670804491)))) (node (node (node (node (lf 1597573) (lf 116557292929078) (lf 1597573) (lf 1597573)) (node (lf 1017911383730471075) (lf 8634112153373526245428) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 909835988728627270) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453707908) (lf 1026943869403299936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577771) (lf 8634058113476532584506) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595533) (lf 765688905285795852) (lf 132505178595533) (lf 132505178595533)) (lf 2040053)) (node (node (lf 46732801122323) (lf 8486457122796149047324) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557064724) (lf 8634058127770183745620) (lf 3557064724) (lf 3557064724)) (node (lf 15101272277) (lf 720658410730946582) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 17594132414476) (lf 9150566939844758159404) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042021443) (lf 1103489670777962516) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 93465468026916) (lf 15772442819) (lf 15772442819)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 1026922976333217803) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 126450682822710) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099844) (lf 909801896485879816) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192090799) (lf 972885278631592004) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 1080990361923141643) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1053954470104891456) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 7453340366678639755276) (lf 6107603027) (lf 6107603027)) (lf 2105589)) (node (node (lf 954862087519248530) (lf 9150611967044938924060) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 9150666041026793046100) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8781559988681230073878) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 990879889489035404) (lf 954862082686631988) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369609413) (lf 16443179044) (lf 15369609413) (lf 15369609413)) (node (lf 61029942616103) (lf 7453250308979743342630) (lf 61029942616103) (lf 61029942616103)) (lf 85766202163211))) (node (node (node (lf 1237127) (lf 131950455947328) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1080980466318344246) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 118754235891800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 7527082315773431414812) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1026943867054456896) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 828750302298767380) (lf 48384216547396) (lf 48384216547396)) (lf 17249018097)) (node (node (lf 5972959253) (lf 918828887084285996) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244527) (lf 8855464099248444571744) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018337) (lf 7453367395972985421850) (lf 53332690018337) (lf 53332690018337)) (lf 3211583)) (node (node (lf 12819095707) (lf 1035926877187342388) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 134701986414640) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 7969903258232626429990) (lf 66528037642343) (lf 66528037642343)) (lf 94562295316491))) (node (node (node (lf 81000833945388945089052676) (lf 1026937269984591883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 1117018059967332406) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (lf 1153054011731607728)) (node (node (lf 5570207763) (lf 1080949679992520732) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 9150539935839179931724) (lf 3959857203) (lf 3959857203)) (node (lf 14497235094) (lf 7453340371076686266388) (lf 14497235094) (lf 14497235094)) (lf 3260681)) (node (node (lf 120409073885339) (lf 7822338316140471222316) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 882806692772347936) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195211)) (node (node (lf 1008894837821505680) (lf 9150539922645040398388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118761216065732) (lf 1103496271203270726) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407411962027) (lf 7969903260431649685546) (lf 131407411962027) (lf 131407411962027)) (lf 954862086109429812))))) (node (node (node (node (node (lf 286725) (lf 1026919680147488820) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1103496271471706186) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 7453340386469849055280) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 1117009263874179079) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 1117021358502264886) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 6125012663782550487052) (lf 1712209) (lf 1712209)) (lf 811091)) (node (node (lf 14161191059) (lf 8855274910680699322396) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 8486529206778466173004) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 7969903248337021779988) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 837756402579759250) (lf 8855355984270085161004) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 6778806307) (lf 7453376406470775062560) (lf 6778806307) (lf 6778806307)) (lf 3244369))) (node (node (node (lf 1597587) (lf 125351036895239) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 9150666023434607001652) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 6272568599774962565128) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 111063023206474) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253963) (lf 1053965465221333003) (lf 253963) (lf 253963)) (node (lf 1062946280693907596) (lf 8855446063959214129210) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948557) (lf 7453232280287582666764) (lf 16174948557) (lf 16174948557)) (lf 8121147447)) (node (node (lf 46732801187861) (lf 8486484144393913319452) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152768102548) (lf 8855446078252865290324) (lf 134152768102548) (lf 134152768102548)) (node (lf 51683154083866) (lf 7453250300183650320406) (lf 51683154083866) (lf 51683154083866)) (lf 3277083)) (node (node (lf 86322065875085) (lf 9150593961442522431532) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868503918561476612) (lf 134700107366420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139018789) (lf 118759604551716) (lf 57731139018789) (lf 57731139018789)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 116557292929088) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1008918473160097846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 909828288926007304) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194287) (lf 936857580453101638) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695903) (lf 1117021358502264843) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1026937269984591936) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 909804096851623948) (lf 14698586323) (lf 14698586323)) (lf 1941725)) (node (node (lf 3691241495) (lf 9150638988642703196188) (lf 3691241495) (lf 3691241495)) (node (lf 32438948806682) (lf 9150593986731289870426) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832804045) (lf 909811792090529818) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 6375612447) (lf 1053941275965177908) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 134702523793446) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599)) (lf 1008892084880637963))) (node (node (node (lf 1188959098322862084) (lf 1026932871938015243) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 1053962166686400566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 62129789599792)) (node (node (lf 11879456909) (lf 8633886960198017777692) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 1080989262411497536) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307415701) (lf 909808493555646484) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 50031738724379) (lf 1035922479140749356) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 9150639026026098540640) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332220182560) (lf 909811794104107034) (lf 53332220182560) (lf 53332220182560)) (lf 3178821)) (node (node (lf 4362346525) (lf 8265060178308352278580) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 134703731900490) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 828759099868315690) (lf 1925227) (lf 1925227)) (lf 1008900880973791243)))) (node (node (node (node (lf 548875) (lf 1053941275965161483) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8634085131775761973300) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1103512764549021776) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 7969903263730184568880) (lf 15906726117) (lf 15906726117))) (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 8265060181606887161914) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771788) (lf 7453178237092054122508) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 2007267)) (node (node (lf 12013756563) (lf 1080949679992602652) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 8855473095452583051340) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297300) (lf 7453178242589612261398) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3162383)) (node (node (lf 981886983952621714) (lf 8412670155297269645356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161600707) (lf 134699570495500) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 909815092638990368) (lf 15504023779) (lf 15504023779)) (lf 3277145))) (node (node (node (lf 872488965) (lf 131950455947318) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1035930175722176566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173263995074) (lf 7453178234893030866952) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076833839) (lf 7453367415764194721854) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 9150611983537613340730) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 7453250294686092181516) (lf 132505178579089) (lf 132505178579089)) (lf 66528373178456)) (node (node (lf 117110136283283) (lf 8486511165991677591580) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161687) (lf 8855464092651374805076) (lf 65425170161687) (lf 65425170161687)) (node (lf 120960977617098) (lf 7453340372176197894166) (lf 120960977617098) (lf 120960977617098)) (lf 3211553)) (node (node (lf 121506840682645) (lf 8855473077860397006892) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931139) (lf 1103490770423824406) (lf 13758931139) (lf 13758931139)) (node (lf 134156258156770) (lf 936859778536783908) (lf 134156258156770) (lf 134156258156770)) (lf 125353386082315))) (node (node (node (lf 882786900221427845) (lf 123154362794048) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12416589961) (lf 1080976068271767606) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871693) (lf 7453376393276635529224) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 936859779476357194) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1117009263874179136) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 5903633724897170210836) (lf 1728707) (lf 1728707)) (lf 17181819070)) (node (node (lf 2214780949) (lf 7822230229749414133804) (lf 2214780949) (lf 2214780949)) (node (lf 102816351084699) (lf 9150612001129799385178) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 7453250302382673575962) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 4228112407) (lf 8412553066105004310580) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 134701315325990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387704518) (lf 101166210596902) (lf 130857387704518) (lf 130857387704518)) (lf 1053928083772227612))) (node (node (node (lf 106507) (lf 1117004865827602439) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1035951066443415606) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 141303419363505)) (node (node (lf 14026940553) (lf 85766202376220) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 1080992560946430016) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 7453277320681902964756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 85232590831888008332066826) (lf 8043618180232095678508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 9150621013826612281444) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709622460577) (lf 909815090625413152) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 4362346513) (lf 9150503893848021368884) (lf 4362346513) (lf 4362346513)) (node (lf 14564335815) (lf 16443179112) (lf 14564335815) (lf 14564335815)) (node (lf 60480320978986) (lf 909828291207708714) (lf 60480320978986) (lf 60480320978986)) (lf 1116987273641295879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8634103146174271488052) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 630578717038575624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 909831590682116158) (lf 16175177933) (lf 16175177933))) (node (node (lf 918820095555379332) (lf 1053962166686400523) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741830492172) (lf 8855392020763685584954) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396716473473078755344) (lf 828750301761896460) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1859763)) (node (node (lf 3556941843) (lf 9150503880653881835548) (lf 3556941843) (lf 3556941843)) (node (lf 3557179428) (lf 8265123246295321624660) (lf 3557179428) (lf 3557179428)) (node (lf 1843417) (lf 7305631311597431685142) (lf 1843417) (lf 1843417)) (lf 3293455)) (node (node (lf 15944730714125) (lf 9150539918246993887276) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1103478675661520916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 101166478606372) (lf 15772475619) (lf 15772475619)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 136347495350283) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 116553870213174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 7969714090555602108424) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 909831584642318398) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 1117018059967332359) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 9150666026733141884986) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 7969786150348663422988) (lf 132506252353681) (lf 132506252353681)) (lf 140754200461528)) (node (node (lf 117110136283269) (lf 8486529180390187106332) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 9150621005030519259220) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 7969903249436533407766) (lf 120410617757850) (lf 120410617757850)) (lf 3227941)) (node (node (lf 990879889489084564) (lf 837768490630168628) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 1103489671583268896) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1071967769371164708) (lf 1892455) (lf 1892455)) (lf 810733703893778460))) (node (node (node (lf 319495) (lf 126452897726528) (lf 319495) (lf 319495)) (node (lf 12349390984) (lf 1026937269984591926) (lf 12349390984) (lf 12349390984)) (node (lf 130305886822541) (lf 909801898499457032) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 972888577166475338) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 8855211860285916020764) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1053962166686400576) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 828747003763834900) (lf 1744981) (lf 1744981)) (lf 2105593)) (node (node (lf 5972959255) (lf 8855247897879028072492) (lf 5972959255) (lf 5972959255)) (node (lf 102816283967642) (lf 9150666044325327929434) (lf 102816283967642) (lf 102816283967642)) (node (lf 1576312102422429726) (lf 909828290133966874) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244337)) (node (node (lf 10805829783) (lf 954862082686713908) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558381068294) (lf 134702523875376) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1071983720075411622) (lf 7453367402570055188518) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 810742494416699403))) (node (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 1035953265466703926) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 7969660049559096819724) (lf 7449731143) (lf 7449731143)) (lf 1153054011731837104)) (node (node (lf 7674638256168252833928) (lf 1026906483658768412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080961229026328720) (lf 8265096220299510841420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564352151) (lf 972878684514615316) (lf 14564352151) (lf 14564352151)) (lf 3178761)) (node (node (lf 120407194837147) (lf 954857684640202796) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738289045536) (lf 9150639029324633423974) (lf 35738289045536) (lf 35738289045536)) (node (lf 1013430876934635680) (lf 7453232291282698944544) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293511)) (node (node (lf 123705863954589) (lf 8486457135990288580660) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027366537) (lf 1103500669115629636) (lf 14027366537) (lf 14027366537)) (node (lf 131407546245291) (lf 7453367404769078444074) (lf 131407546245291) (lf 131407546245291)) (lf 98965106720820)))) (node (node (node (node (lf 1204359) (lf 116553870131211) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 8855473082258443518004) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206375243971) (lf 6272559592575707807752) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 108864000032838) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 1026943867054456843) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 9150566947541339553850) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206735) (lf 909804095509135372) (lf 15101206735) (lf 15101206735)) (lf 2007269)) (node (node (lf 3557007381) (lf 8634031075386093895708) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740181) (lf 9150566961834990714964) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950553) (lf 792716001010810902) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 15944663597068) (lf 8412724198492798189612) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042086981) (lf 1103490770289606676) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 909823886718533668) (lf 15772442787) (lf 15772442787)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1035930175722176523) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 128649974513718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099788) (lf 828753600028393480) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175194343) (lf 7674755370644922777670) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1080976068271767616) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 7453367388276404027404) (lf 6107586627) (lf 6107586627)) (lf 2105581)) (node (node (lf 954862087049461892) (lf 8634112140179386712092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439015923739) (lf 8412724223781565628506) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 6272613645666841002010) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 1302559) (lf 981883680853508148) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 134703730999332) (lf 13758931077) (lf 13758931077)) (node (lf 65427989127207) (lf 828759099599880230) (lf 65427989127207) (lf 65427989127207)) (lf 954848891969896476))) (node (node (node (lf 1368199) (lf 131948912050187) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 1117009263874179126) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 7822230220953321111580) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1035951066443415616) (lf 62125695672337) (lf 62125695672337)) (node (lf 48384216547348) (lf 7453205263087864905748) (lf 48384216547348) (lf 48384216547348)) (lf 17249018081)) (node (node (lf 5972860937) (lf 954857684640120876) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244511) (lf 9150612004428334268512) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 7453376403172240179226) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 12819095703) (lf 1053941275965259828) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 1103512762401538096) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 909818390502785062) (lf 66528037642341) (lf 66528037642341)) (lf 918828891043889196))) (node (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654370) (lf 1053968763756265526) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040730831) (lf 5903633720499123699724) (lf 16040730831) (lf 16040730831)) (lf 1153054011597390000)) (node (node (lf 1812127763) (lf 1116978477548355612) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 8412697194487219961932) (lf 3557187603) (lf 3557187603)) (node (lf 118761350283414) (lf 7453367392674450538516) (lf 118761350283414) (lf 118761350283414)) (lf 3293449)) (node (node (lf 102815008776339) (lf 8043699245025388494892) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 1103492968507588616) (lf 5033730115) (lf 5033730115)) (node (lf 9445746396616225063072) (lf 909828290536620064) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244363)) (node (node (lf 123156108132508) (lf 8265123228703135580212) (lf 123156108132508) (lf 123156108132508)) (node (lf 114362498449544) (lf 1103500669249847366) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407411765419) (lf 909820589526040618) (lf 131407411765419) (lf 131407411765419)) (lf 954862082686615563))))) (node (node (node (node (node (lf 548869) (lf 1026919677798285323) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 58829040083011) (lf 134703731245130) (lf 58829040083011) (lf 58829040083011)) (node (lf 1062978719843958954) (lf 7453367408067613327408) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112710479126669) (lf 1117009264881107028) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 1117024657037197366) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 6272586616372495335436) (lf 62127843434573) (lf 62127843434573)) (lf 811059)) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 8634103159368411021388) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 909808494898135060) (lf 6510288981) (lf 6510288981)) (lf 3260685)) (node (node (lf 981871590655615122) (lf 9150503889449974857772) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161584323) (lf 1103490769752735756) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7674755349754201849888) (lf 7181492323) (lf 7181492323)) (lf 3293521))) (node (node (node (lf 1597603) (lf 125351036895243) (lf 1597603) (lf 1597603)) (node (lf 55528357404677) (lf 954865381221548086) (lf 55528357404677) (lf 55528357404677)) (node (lf 981897982156300482) (lf 828744803935240200) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929839) (lf 111063023288394) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 1080987064931844192) (lf 385035) (lf 385035)) (node (lf 129753983303820) (lf 9150593969139103825978) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027432081) (lf 828755799320117260) (lf 14027432081) (lf 14027432081)) (lf 7986798647)) (node (node (lf 46732801122309) (lf 8634058096983858167836) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680295) (lf 9150593983432754987092) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033282596890) (lf 7453277321781414592534) (lf 50033282596890) (lf 50033282596890)) (lf 3293467)) (node (node (lf 121506572230805) (lf 8486529189186280128556) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940561512599404548) (lf 1103512760522489876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57181383442500) (lf 909831583300042788) (lf 57181383442500) (lf 57181383442500)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 116553870213131) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 1026932871938015286) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 972878683709308936) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943847) (lf 8781587036667273412678) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695919) (lf 1117024658043895920) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1035944469373550656) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 909804097522712588) (lf 14295916739) (lf 14295916739)) (lf 140753864851676)) (node (node (lf 10256632915856606773254) (lf 9150666010240467468316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 8486529214475047567450) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 828753601236353050) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 2080595991) (lf 1080962874132054068) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1103490771497566246) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 909828290939273254) (lf 131407143526567) (lf 131407143526567)) (lf 1026906486007955484))) (node (node (node (lf 9731907717) (lf 1035940071326973963) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 1080983764853276726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (lf 62129386946608)) (node (node (lf 14026940557) (lf 8855247889082935050268) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1117018059967332416) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 828753600833699860) (lf 121510330671253) (lf 121510330671253)) (lf 3227907)) (node (node (lf 50031738740763) (lf 1053936877918666796) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 9150666047623862812768) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890961569) (lf 8781559990880253329434) (lf 123709890961569) (lf 123709890961569)) (lf 3195205)) (node (node (lf 6509830173) (lf 8412634130898297126964) (lf 6509830173) (lf 6509830173)) (node (lf 14027382981) (lf 134704134553680) (lf 14027382981) (lf 14027382981)) (node (lf 61030076801099) (lf 7453277332776530870314) (lf 61030076801099) (lf 61030076801099)) (lf 1026915279751708683)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 3615787041520735256611) (lf 8855446060660679245876) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 58829979607107) (lf 134704670769240) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 909823888060923952) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 1026940568519524359) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 9150503897146556252218) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 7674539165976971395084) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007251)) (node (node (lf 14161240211) (lf 1116978477548437532) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 720658406167543830) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 1286173) (lf 8486457131592242069548) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1103469879568367636) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 8781559994178788212768) (lf 15772459235) (lf 15772459235)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 131948911968267) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1080966172666970166) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173398212802) (lf 6125039683181291503624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110620845065368920025317422) (lf 7453376422963449479230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 1035953265466703883) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 8855473085556978401338) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 7969759128750899150860) (lf 16175079633) (lf 16175079633)) (lf 8121139304)) (node (node (lf 99516339626117) (lf 8634085118581622439964) (lf 99516339626117) (lf 99516339626117)) (node (lf 531458844581576742) (lf 9150611997831264501844) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 120960977617050) (lf 7453367393773962166294) (lf 120960977617050) (lf 120960977617050)) (lf 3277089)) (node (node (lf 121506840682637) (lf 9150620983040286703660) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295802051) (lf 134700241584150) (lf 14295802051) (lf 14295802051)) (node (lf 134155788370116) (lf 972888576092618788) (lf 134155788370116) (lf 134155788370116)) (lf 126452897726475))) (node (node (node (lf 1105927) (lf 123151745286155) (lf 1105927) (lf 1105927)) (node (lf 101166882275464) (lf 1117004865827602486) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724033677) (lf 7674755336560062316552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 936859780147445834) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1008926169741606976) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 828744804740546580) (lf 1728659) (lf 1728659)) (lf 2097342)) (node (node (lf 1543675913) (lf 8264952087519248678956) (lf 1543675913) (lf 1543675913)) (node (lf 104466155454634) (lf 8855473103149164445786) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393756454942) (lf 7674611231267590848538) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326251)) (node (node (lf 6375596055) (lf 8633913994989921583156) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1103512761730449446) (lf 1630279) (lf 1630279)) (node (lf 130857387704486) (lf 101166210678822) (lf 130857387704486) (lf 130857387704486)) (lf 1053928081825431563))) (node (node (node (lf 221195) (lf 981901276059746388) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 1053965465221333046) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (lf 132507191877809)) (node (node (lf 11879587985) (lf 918820090991263772) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 1117021358502264896) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 855785094202769428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 8412553061706957799468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 9150639028225121796196) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 87967909838880) (lf 141302345441441) (lf 141302345441441)) (lf 3211591)) (node (node (lf 6510092321) (lf 8043735278220454035508) (lf 6510092321) (lf 6510092321)) (node (lf 14027382921) (lf 134706147819630) (lf 14027382921) (lf 14027382921)) (node (lf 60480320782378) (lf 972878685991010346) (lf 60480320782378) (lf 60480320782378)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204357) (lf 102258474139659) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8855464075059188760628) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 6272523563778688778248) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 104465953521726) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401540) (lf 1117012563415990362) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299260428) (lf 9150539925943575281722) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027448525) (lf 7453205258689818394636) (lf 14027448525) (lf 14027448525)) (lf 1728691)) (node (node (lf 5704425491) (lf 8265096193911231774748) (lf 5704425491) (lf 5704425491)) (node (lf 3557179412) (lf 8412697198885266473044) (lf 3557179412) (lf 3557179412)) (node (lf 16711950553) (lf 7453205264187376533526) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 18143888187405) (lf 8265123224305089069100) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 134702523645972) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 909820588183601188) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 954865381221548043) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 123151745286198) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 720650714149552136) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 909831585313407038) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302673) (lf 1117018059967332363) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 954875276826345536) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 792710507210866700) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140754200461496)) (node (node (lf 810733704834072708) (lf 8634103132980131954716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513972) (lf 8855491114249139077204) (lf 16644513972) (lf 16644513972)) (node (lf 15101305051) (lf 909809594409762838) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 990879889489084556) (lf 98960341909556) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 1103492970118201376) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482279) (lf 118754235842596) (lf 57731273482279) (lf 57731273482279)) (lf 810733698323546123))) (node (node (node (lf 581639) (lf 126450682822667) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 1035944469373550646) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707854109071898132676) (lf 8781559980984648679432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 111057654497354) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 1080983764853276736) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972369429) (lf 7453178241490100633620) (lf 48933972369429) (lf 48933972369429)) (lf 2105585)) (node (node (lf 5972877321) (lf 9150395803058917769260) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 101165405372442) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 12819112095) (lf 1008905279020466228) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558850871302) (lf 1103490772168654896) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 62129454243941) (lf 7453376409769309945894) (lf 62129454243941) (lf 62129454243941)) (lf 94561624227851))) (node (node (node (lf 42334217805837) (lf 1008922871206674443) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 1053967664244621366) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 666609716973174796) (lf 7449862223) (lf 7449862223)) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 1035913683047727132) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8634031101774372962380) (lf 1466419) (lf 1466419)) (node (lf 14564253847) (lf 101165002637332) (lf 14564253847) (lf 14564253847)) (lf 3211529)) (node (node (lf 102814874558611) (lf 1080958476085624876) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362469408) (lf 9150666050922397696102) (lf 4362469408) (lf 4362469408)) (node (lf 1153045214430691488) (lf 7453250305681208459296) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3342663)) (node (node (lf 123705863938193) (lf 8634031088580233429044) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564237449) (lf 134703328591940) (lf 14564237449) (lf 14564237449)) (node (lf 130307900137643) (lf 7453376411968333201450) (lf 130307900137643) (lf 130307900137643)) (lf 98960341893131)))) (node (node (node (node (lf 1335431) (lf 119855827861558) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 9150620987438333214772) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314784459) (lf 828743704423596040) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855504637150434525356) (lf 1071965575314260038) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8412724206189379584058) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 972854491231846412) (lf 16174948559) (lf 16174948559)) (lf 2007253)) (node (node (lf 5704491029) (lf 8855392004271011168284) (lf 5704491029) (lf 5704491029)) (node (lf 134152768102578) (lf 8412724220483030745172) (lf 134152768102578) (lf 134152768102578)) (node (lf 1794139) (lf 909809593067274262) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 17594132365324) (lf 8486511174787770613804) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128261) (lf 1103496267847827476) (lf 46734412128261) (lf 46734412128261)) (node (lf 8634112179769926238370) (lf 972874282441244708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1080966172666970123) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 131948912050230) (lf 11745419427) (lf 11745419427)) (node (lf 42336164282380) (lf 7453232278088559411208) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192058063) (lf 7969903275824812474438) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1117004865827602496) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 7453376395475658784780) (lf 6107586579) (lf 6107586579)) (lf 2105565)) (node (node (lf 7822230220957683957892) (lf 8855473069064303984668) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820293674) (lf 8486511200076538052698) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101305045) (lf 828750302701420570) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 2214846491) (lf 1008905279020384308) (lf 2214846491) (lf 2214846491)) (node (lf 15369674949) (lf 134704670638116) (lf 15369674949) (lf 15369674949)) (node (lf 57731273252903) (lf 7453277330577507614758) (lf 57731273252903) (lf 57731273252903)) (lf 954848888546885643))) (node (node (node (lf 1630343) (lf 136348502523968) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 1008926169741606966) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 5903624713299868942348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129454063665)) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1080987063388209216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734747664404) (lf 7969714097152671875092) (lf 46734747664404) (lf 46734747664404)) (lf 17248952545)) (node (node (lf 5972959241) (lf 981879282806997036) (lf 5972959241) (lf 5972959241)) (node (lf 35738356211759) (lf 8855473106447699329120) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 7674755346455666966554) (lf 53332287299617) (lf 53332287299617)) (lf 3277119)) (node (node (lf 855771900802187414) (lf 1080962874132135988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1695943) (lf 134702926594110) (lf 1695943) (lf 1695943)) (node (lf 1621357445551800420) (lf 909818391173873702) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 918828887084204043))) (node (node (node (lf 81000834017453136398098442) (lf 1053958870097805396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053937981860438178) (lf 1080990361923141686) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13893198023) (lf 675616912335618060) (lf 13893198023) (lf 13893198023)) (lf 974947)) (node (node (lf 10134659219) (lf 8264979100320919928860) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9150566957436944203852) (lf 3959873587) (lf 3959873587)) (node (lf 14497136790) (lf 7674728321559367811092) (lf 14497136790) (lf 14497136790)) (lf 3326217)) (node (node (lf 120407194820755) (lf 8265060173910305767468) (lf 120407194820755) (lf 120407194820755)) (node (lf 5570601027) (lf 134699302060040) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 101165808025632) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 1008894837821505680) (lf 8412697181293080428596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760544960648) (lf 134703462727750) (lf 118760544960648) (lf 118760544960648)) (node (lf 129207851638955) (lf 909820590197129258) (lf 129207851638955) (lf 129207851638955)) (lf 981883680853491723))))))
set_option maxRecDepth 524288 in
private def p34946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x376a7a7c32b1fca3432374cff11e9e3fc403781c91fe636fc6dd8c3f1a463294158833b00a203f414586e904d13fce0e4806f00aa0aec7f98de71a4e0cec10680fd1ff309ac374c6e90e913fce15d805500de3fcc7fbc33b041a3fd613587490f4e1cf47734ff39a4a310406b81571bf637f415d8f9708e611a46fb83ed1bf13fc66e98e051ab237cc6248cbb00aa0abc037820d01ae00b41458f9304cd3d3e6a48d53191a353402a82bb00da0a2c7a74fef9ec609aa7f6c4cb0a693f8e7f187229fd718441524fe98c6e3f9e36b86d09ec73d8c3924fe580de015415d832b1a4e30a46928c8301ae0cec106802d1f2609aa7f1c7a70df201923b0c7970ec11d7615d81c906763b9c1b3873d0f4e1d727f0cdc7065634a23bfc7630efd3f7e25284569d533b9c12f8ea89fbb1e9c3d587350e7a1d4c11682371eb3175c1704741802a3d643a04fdb83aa03227ecc3e109f93cf679e826a9faf197c2494fd5851e03447724b6b8b4a2daa7e9c4a301293f4602a82369f9f0dbc7724fcd81be11a405947138e2602ca7e5c781091d3f2602a832b1e0d3f1e0798fc588f603227e1c20704693f0624180c89f7f0bac0644fbd81d603227ddc4af0cf93ee61958ee69f6f1db437a4fb58e421dba7d9c18f03f13ec607380989f5f02cc3bd870e9e0f3c1c0594fad856a3b9a7d5c0f31f4d3ea63b7877b8f561dea7d3c2c101913e9603782bb1f470144059870d0f521bd403280051dd50bc617880c89f4303bc0fd4f9b80920252388c0b30e1a1c443d487a70dea1dc47cd83d09f3f017416180c89f3b12a433e4f97839201bc7cb4f9b800e01927ccc0b30e221e9c3b8838107a13e5e07e832b0e313e5625380c89f2701947c8cf350e913e3e06b846d1e353e3623280511e250f4e02883d29f1711cc7bd4f8981ae11cc2df8f1a9f0f02cc38687a90f021242778cef101653e1616682849f070fb427d47178e2e02ca7c0c0511ef53dfe2ae8e8c9e37014478d46ef8dde0f5a196c28905bd0ca619683290d153df638680b29ef702cc38687a90dea0192775ceeb046d3de63a087970e3a051a7bbc51509f53dd61b782e29ee715742494f079e0e08ea7b8c3e10ba11d7e3d0875e9def00540598ef70dc93dbe3cb874c8ed31e9c3b44f6d81fe3d023bbc7630eed3c7e78f80b29ed71c3c0594ef9867602cc77c816a9d1b02cc2498e8d0e193da6163867284cb0cec1324b05968e10245824f6780e209927b2c0b30a9a07ca7b1c7a10e953d863c487630e153d7e03c8f5d8e9a1e5c3844f5b84220b241424f598f2e1bb27abc3e10a013d5625d850909b91c5638a80b29ea70bec18b4ea7890614023a2c7451d4e0b7a7a8c2fb06893d3e1068f279e4e3b9a7a6c03300c93d2e2ec86ae9e93038c7814f4785f60d027a2c47d01913d0e07087389dc302dc7704f4180b607740a54f3f81d207e279ec0b31dee1d1a79dc7a90e893ce60598f071dcd3cde3d3873c9e6b1e9c37c471980a61c62799c2fb06293cc60788f2f8ada0802796c38508c11c6605987110dd31ba438c81469e571d1c78682e08e071eac3814ee39dc60b82794c07100aa083478a8f2784ce1cec792c7ab0e8d3c1e783873c9e47015478a4f21837e064c059807b1e3f1c343d487009e0b012404b47398082024a379c041008606e2377c77701661bcc38b46e38e721d0437186ef0dea1dd47824f1d8e2202ca78dc0b30e1a1c4437186e90dea1dc4782cf0500c93c663d387709e2f1d043cb87749e2b083411b4f1387020f62788c2cb05093c3e03c82df0e063c363d587529e1711e40644f098f4e1c62783c7a70e211d5e37787569e0b001c1e94f0383563b82780c7a10e493aa675482de9de73bcc39c4eff8f521ce2390c7ab0e411db63d4876c9dfb02cc38886e90ee20f4277dc0b31df31c8477bc7ab0e1d3bc677887149deb03fc0a5471b8e361e8439f4ef38f521bd2778c2351ddf1bbc3a04eed8b0617aa775c74101661bbc38a4ee985960a02773c20d04693b9616f8ee381661d443d4870c9dc3011c0494edf8dae18f43664edd8d3e0ee42a284e89db7084c10a86989db301ac1fe4ed7810e118276ac39708c13b4e0b281989da30b541b84ecf8d361b6c35a4ecd89761492765c1ef06e53b260f583729d8f12143394ec58a761b1a761c69b0d693b061a88353061a09fa75fc6991d7b008c012859e9d770864166827e9d731a3473f4eb7859609f275ac2c904fd3ace1d28eb1802a1d943d486e08d6f1b5435b4eaf859609fa745c38b1d153ab623f838b085d2c265848b0d961a175c2ee8b0e961b2c4c2ec8b0c96132c2c58485db16091ae636e86b89d570b84754c7391d4f1ea43a84ea58ee63a8e3d0871a9d430c1c18f4e9f818200a274ec0e91d3707540fc4e998d2613ea74bc0e903aa07ea3c7c7a90f1d3a5607f81388407150423041fd840602dc0fe4e938a3a1ae2748c0ef05e93a3e247876d1d1b1ea43c04e8b88fe109a744c5710ad21b1a743c6a10b653a1623c84269d071a94740c50b0d6139fe2a486c69cfb102429145f58bea39ee16682809cf3084413e4e77881217ba73ac61d1ce715043634e718812149a737c5cb1cbd39b624e84b1019139ae08781869cd31a943584e67898e13240144e658d621a0c18a4e6385b6199a730c2ff06b20cfa72fc2110592091272ec2db0521) (ReplayFast.packedGroup 6 0x35c0598ff306de362c7e684731b0e36141f38f4d1b053fce0e48ff29fcb07241588ffd18653f8e01780649fab0ac46a48d7503920cec1b78fd50f561d1c8024fd58eb60d92781c16f065a3c0c10681d50562016c0a580f701fe3c5466b8c2d005e035c106807105623e4c7dc4fb388a63a227c9c0551f253c560718fb31ebd3c0e0b7832d187e35240ea805b029603fc674802f01ee0cec0e480d700a201c4374818f1fc605aa374c0e303f105be196816f1aa636fc6f3806f03920cec15d820d04d61d343cb87270dd232cc395873d1af2033c001c19300060a346ce473d80b607540a5472b80de03dc07f816b032a33b2374cde7057601bc106833b04d61d1c3d5870f0e921e9c39e81c90dd235e402a8f151c2216fc70483ef1c160374059870d88d2383a374c04100b60754781814b031e03dc7af416f865a0ac4374816f1a9a07248038d7706de1c346568d4d00de01546fe8d9720163f52386cd7706de35340e482b11aee036c6a6806f00aa365c6ff82071bfa3f940c7900b01663bac38685bf0f5237dc39583f103e6156c6fd500b88d211cc6fc83ef1bed1ce639c80970a9206d235ac5190d6940261038d96a00f016c0ea814b01fe04246f680e917a23f761918f7984020cdc36e85150d6908de02a87491fba1d1a0b7c2b100e208347bc816f046e32346a0828b2007099c3a387ab0ea61cb27fcc0d10516064c0014f659eca064c0c88c709ecb325c0ca8cdc846f08347fa82b100e20cec13587470f561d4c3a487a70e6a1cb464b80d10006065411b804319b9000e038833b04d61d343cb87091ebe000c03c472d85623fe211bc18f192e065466e80ff026e0c4c6b68037045505be0b7820d00e20ac46a28289046e099a0b7c20d00e20ac40e4833b04d61d343cb8727200605bc3a387ab0e5a1c3c106807100aa0ac411b82891ada36c406d836f1ec9400e070820d031e1ce414382369fff35f40c88cf29ff3036c1b782de846f1d1c3d587530e921e9c39e8055056208dc7fc80df01b6361c6c683ef0b7e36127fcc2b105be0b841b78d8d1fef16fc32f8d8507de361a7bcc20d00e20ac402d80e903aa052c07b80ff1ef23fdc6468cd701a20a2c01a82670e9a1e5c3848fb300f13fde10682b11ebe063c74e4ff585160a2464e4f7980b607540a5801701ee08341588f03031e3d7c7bc81d11ac53fbe6a28d65051216fc7944f798562083403880551a8a35941448f2904ce16fc3a38d5d0f560fbc3878d631f9a357a7afc07103920cec7f7816a9e0703a478187388dd30ac46dd8d4903920cec3748d7506de036c19d82b100e2364c10482890e8a09aa786cf0d0e8d1ba602d81d5029603dc37447259ebe09a2374ce9d00e21c92196c6e9065a374c7028df31ef23562793cf271c6d3f0e1448da69ef301bc773c2af1dce369c71b80df051238c479483ef1e4f16fc7174ee7841a0abc6d38e3705123ca42df82671c5e1d1c1f787ab1c621d4c32f82e0865b0cb46a98dbf1bce349c3b8c06f03920cec07e8055057608341958ff8865b0ac419687711dce0ac4038820d1e4e3434641833b04d61d243a387a70f561cd439e87530516034410680551a3e00dc78a82e1045a175c69c4f2786560834038805505623de4646828b1e4d3de6195820d00e20154158833b1fe91dc61588dbb1a92348c652807103920cec02980d1051609a43a387ab0e1e02cc6ee8fcd08e637641f78dd6865b0ac43b8832d1dcf353469281c9065603f402a8f7900aa3f0c6cb432d85620cb4686832b041a01c402a8ee70e7a1e9c3a48fb984ce0a246a2432d841a01c402a82b1067609ac3a487470e9a1e9c3d587970e7a1d4c393832d01be3ee41068055056234cc69c83ef046e3fc62df8d30865b0cec0e4805505623b9c1958ff11a2e347c1b7832c9fe33fec7f2c0e10e720104781c0950c3a0a8a3b8cdbb1a92348c0298f030146037c6ec8fe50e921e9c3b883f507de37546eb837b07a13f9619d90069e07348c07e81c91b760cec03882b11e061c960c787249e07010407082b10e72025480282870e8e1eac3a982df05c20dbc6ba81fd1bbe128c32f8dd88e4b05ac39287a10e96400a374c6e91fca374c7028d591be631246968055055e01bc10681c702a6055c0a78d811c6633ec07181ab1e060a1c71a82670e8e1eac3878fcd1c6215b40fe4fe58dd23fc46df8dbb187e352469180710676072407e8ff702d63f947ff5007856240127f2c18f00e20ac48028ddd0e8e1eac3878fe4a00b01c4801c26b200308246c94ff7867601c415887250f421d2c13482871fee3ffe0a98d749fef3d240a78ce88ec3051c38e876106cd3fc6374805505763fc41958d0d1a4e30a4692806f03920cec106826b0e921d1c3d387ab0df21c3c7fb8d369ffb0dbc1b24ffb80de063c0d5816b01f233427fbc0d701663f342398d331a620f9c7a68d2e9fe30aec02a8ff1185a35346868071041a054c7738d410e7a053c3d38cd70e923d2414382669fe30aec02a806f1fee34946208bd102a635dc0718157029e37ec67581ab008e3d2404a861d0acf07f42b3856f0d8d3d3e36c86ce8dd33fc43748f4f1b7e36ec61f8d491a46329415880710676035c0e4802d051609a43a3874d0f561e5c387870900f2063c0c98d751fca37727f9c2b106c93f9602882b11f9a37640ab81fd0ada)) (q (ReplayFast.packedGroup 6 0xa2416c82dd012e0a1c7a181af19ca2ef46d683f908a6113c6d786c71b5213c426c8acb159219ac302501788a6025a80ac6110545404e1458f96a02308347fa8f2b055a099c3d08fd51f5a331c11b865f007e33041fa8cbca01f0b4c7e0500d83ae1ba2803c1ab03f14016252867c9e570ab47958266a0070a2461d4ffd88d2314a7fcc60f0d8d3ae61dd86191d7216c26dac04101c60a1c04b84310512075c10682ad177a36cc1008fb30aae36b432f84950f0a1e0c79b8f251e4609ac2dd83391b6a3f8e169836c9fab36cc32f85bf1b5a0fbc6d54fcd9a12197c2df8d0307de34027e3c35706e5375619c836c82df05bc6ba80031baa30fc0ac8ce91eda054c6914dd582de37540014fad806e08246efc0791eba099a6eacd7501b606fc6ea8ddf19d11be6038828904121be26efc2ad00e23db46c98ddf1a460a24104805304ce3c943a98f6b05c2197c6ec8ddd07de11cc6eb4dd581b60ab46c98ddf0512082401d82670e923c9439a8753045a0b842d28dd482df000c0b78ca506ae3eb46c94dd58cbe37527c8cf9100c93f0e03c87051f733cd40324fad81a20a2c0f0807104123e5e1b986f89f270e241c386989f1f072c3cc4e738db239ca0b7c16f187e000c0eb8f8f0dd233a27c7c0e303ae08040a78d231f173d0408483551f130db41698f7d8db21b2a0b7c00303ae1ba40b78ce89eeb1cd43a4416f80b2038c0eb82ad1b26377c1448209007605bc13387491e4a1cd43a9822d05c2169406f8dd59baa0fd46ec4f73832a3c4a7afc59100513c2678481469e9b08d479fc73f1d46051a794ce6f1bfd3c862b68dfd08d237e2789c0f91cbd08ee11d8f0f9e2e0f62783c0fd028d1d860e887609d53015475446f9855a1be2775c0551dd53b9e02a8f069d43033c7904e9380e63e3a737c2af1f111b8e02b86e29cbf0adc7af475d80aa1d72132c07104c9381606c848e998b11a47b947ab85623dd23d4c4770aa91e9e15d8f968f4b11bc78947a380be3f1a1e9c46707a51e8615a8f288f3f1a6c749406580a201920b5c06f02d508d602a823480fb01b403e426780e2099a0b6c06f02d905c6037817087ab015c1ea407980da01e2209c07308250f4602b83d087b3015c1ec43d780ae0f5a11cc055047108f602a823c8477015411d414780a6051a208c073082101ee036807a80ff01b403f479d891210ea135c07104d5105603984148d6b1a6c35a46e78f4e1b9a3cdc7a70f351cd63d387348f331ea47be46e18f521b823bcc7a90ef11d8e3b187a48f2f1d8c3cf47958ec61e623c4c7630f111dae3b1876a8f1b1e5c3d1478b8f2e1e7239bc7970e6d13063d084c08ecf1e843ca475b8f421e32397c7a10e5d1b963d586e48e671eac3b346f18f561cca260c78b0981005637880148ddb1bb400a46eb8dd60052373c6e700291b9637280148dc31b8400a43638676072415b83628e9b01547d64747837e3f523a2c1d71e7d1ade34d86b68d731a6c35c45ad8d3a16b2191c6a106451cae02e8e6e848b017412244eb8d3e13aa0a5c05b029516ce34e85b28b5f1a742d745b18d3a16c2278c69f09e113b634f84ec89d31a7c27444ef8d3e13ba190c6a106410c963508324863f1a8418f47258d423a82387c05d1cbd1ba60d586e8865b1b64363416f8cb6197c6f08dd901670b4c7a24003865a000c6e98e0502de36046ac81bf1be601bc39280b318911be63a282668167036c71a8fc3041a0abc02a82670e921d1c3d387ab0df21c3c0598fcd08e638c471783e71e9a38b2392c16f1c0a360406d8d59037e37cc106806f055e015471a87250e1e1eac3a38fc304cd1c960598fcd08e638c41f78e2e82df3bd467d8d5902de31247028725039638d2392c02f01ae01bc157805502ba38cc27b8e2f1f1638d2134c6a70d1505be0378df31dce3812001c32d02de1d6c1348d53188636fc6f38cb300de072415d833b041a0334135874d0f2e1c9c395873d000635e2134c2b104d21c946a48c8d1a9a3504036828b041a400a392c2b100de1c946628c41195a35dc06b802d06de064c787828f1b2d331602a81c900de0ac419d820d04d61d243a387a70f561be43878f9301ae02cc06b8055200a325c662815f08e6330c27b8cbe9f270ac46198ff918351c9603782b11b7630fc6ba8ca50676035c0c9802d05161c92134c2691a9a36ec7dc8c4084d33bd4158807104d2335c6a48c2d191a00bc10680d705163e4c13342699dea0754158805b03920cec134814b056201c419d820d04d61d243d386f900aa03dc7af8ffd01ae3f8c6389005805a01927fecc21032a306a134c071194a33a414580f9032a09a47b1816a9deb0754706c05b1de91d6e0b7832d0eb6354c6218dbf1bce01bc0e4833b00a20aec106826b0e8e1eac3878f031af203540598e0f08e6382427b815f1c193f5603780f9032205aa781c05b03aa052c07b8f148eb705bc196875b1a9a36ec620806f039201547ea8f031aed3fce2cd80289e070ac40af8dfb1e063f960188d969fab36ec7dcc1d500b6052c07f8ceb005e01540e4806f05623c0c0ae8dfa9e07035c27b8df71f1637f23adc16f065a3c0c7ea8055041a1d6c6168d411ac6070c06b807105623f943d587471f713f9638780b308e6057c6ae84f71ac11d6e106805500e20ac40e4833b04d61d243a387a70f561be4387875b1fca) (q (ReplayFast.packedGroup 6 0x125462087871a4a3db4675815d1bf613dc6fe8df703963ca23c3c1d700de071c0ab8dfb1e6232b40168df90f0e3dea676c6f500c9125606882af0e8a365c0c78207051e00dc03c87050e121cd479b8757045a3f4417085d71bfd05be6a4816f1b751236001848d092a310c6848d7902b2054c6768f6d1a4d342639c900d1a4e053c6764495891a000c24a8c411a1233ac7b68d25201a054c6bb4d099a1239460ac8d769c0f0bec19f4d098e72053c692473981c6075c386cf8b0401114607381b108a2025224acd0901ce1234001870d1ca23424073870d01b6125400187391c0e3db40a98d391eda395c1448d1e9caf083415682670f421d242df8f351a6201941f380331a5d381e0df80db01ce0834156807102b2057c0a98d0519a2016c0ee84f71a0e34042398eeb0b8202cc6854d099a12038c24680031d56394468480e31d56125400187390196083472b8f6d02a6381c68f4e57837e032c02a82ad00e2395c0ac815f02a6341466884f71a02119c3884eab85ba350272bc1591a05342624680030e1a3424728cc2d02b2335c7b681531a1938fe17f83409a131c3424a80030e72342400b80471e8205640a98cd09c0f0ab414480311f2134266848f6d1c0e054c69c4e079eda06fc06d820d00aa0ab403881531a66197c7958287012e10c47c38db188d234da6d6c69b0d8d34266d681591a1136b60df80db041a0ab4038815902be054c6828cd11b6213dc77585bf1a011c36246800305ba30b46a081d704021ba466b8f8b029e3432246c48d0e1a36fc6f382b5008203841fa83ef1c0e38446ce8e090b4a00fc2df837b0f423c8c143873b012e1ccc21883a68e1b12343868dbb055e36b2709c2af0b76196c7558fd09b5b0fd41f78df51bfe365c6fb82070b7e0dec7e887430eee0f52386c48d092a36b43864e0f8b7e1e82386c2ad1fde0fbc6ae449582de3522246c003092a36fc70580e10e1a354c0378de7056a0154020848d1af206fc06e8e13050e025c21887990f02123c2ae8e0e9c270ad4106805504ce3c943868f6a891b03840208e111bce0ad41068d5300b2075c3a282010356063c2ab8f8b19da349c07c81c71ec60ce46d987a11e460a1c3a180970f1210c471f848d0cb23f8c7094e3f88c611ac06482d31c2536ce2dd85bf1c26403c7044495800636cc6dd84951bf11e1e2348dfc892b037c6a6806f055e015402080e11bfe365c32f8e3f050e024c04b8431092a35dc0df8f87201637f224ac18f040e197c06f8d4d055e075c1008f490aae3e2c67584951a4a03e43c287830f0e071c79b87210eae05ac11a8e6105c538fe10382af05c21d5439a8f371fa216fc6fb83eb1bea00fc2d2822c9b6736b46a48d5f041a037c6b28d450cbe40726d6c0610e730b740b7873901c2039c62780db037e083402a82ad00e23ff46d64dab8d8e1b247e64739800605bc16e87391b56094a6d6c7151ede400c1334dab9eda011c0df8dab07de0fe46d687a10512347c0aa8dae9b5b38fc0aa8e509b57036c1068055055a01c46d98f231b561c543cc8f6f0f02099c1438289012e36b47ea90289b67036c156873b0e863bfc79287890ea2099c1438289012e36cc6d684310cbe12540f782e29b5740ac06d8e4d08ce395c68f8dab02aa0fc46d74e57841a0a2472b8f2aa05711a42398d331c7a05541f88e4a9caf393432f8e56a05310c4248501d85123caa6d8cff11a051ce60df820d055a1ce40708c21032203e47b183390e9f02dc05c836c8e730834156873901b606fc02a82ad00e20d5c7928f6f1ed61d3c6d88c21029a30a402d81dd203a3f36629847718ad36c61fc8fcd1b5e056c672474f855a015406d8071037e3c947b59025055a1d2479b8f230e9e1e2406d83571f9a3f546d68cc51b613f3615687491e6e3c8c10682350d4e1d2c78080db05123cac7e6814d0e8e0cf619e83308e73099c1448287187607840208738a04f315c2dd8c54a04b3ff46274f919f22099a811c02d00c940861068f3b203f3754135501b8e261d9c2a942dd85ba0184129501386f636127b1c16b1ec609aa7fbcd8708d2362a702c7811c093fd60e38f6b1fe311a46834f97805e019265ec03100c915c6350869b066d0b760b7820d00e2000c1ab82dd0ae2325c14580d11f2d15c62b880df01a2306c66083f5197a08341568ff5193a099c01f87490e6a08b42d28cc68ae3083403883570ae2404c60d4da99c9e1e822b8c745031e404216ec16f055a0b7461985710146037c6c383f507de360c6c68d8506f616fc7878f228ae308346b68d8d05121e847fb8f2a85bb05bc00181d71b52037c16e8c4f0dd2308407181d7040215c42b68c5102a230a47a0810906aa3f761b682d30d950b7616e80029c7f39542df8e3e9c9f389c2df8e1a85bb094402080df01c61d140d582dd0e8a06ac07181d70402010402c80df0f42393c1fc84a307de025c15186c109fe3d040848fdc9ca33fc469c4e4f9c9e16fc2dd8e3d201e39426d4c00306ae36a480d8c3aa03b0b4c06484630e2a072c629501b86e61be26d4c0031b5205ba80cc20d00e23de4710474186f61d047914f7999e6389c69481c702a2388c1f88e1b0b7e36d62338eea9b53094407181d7041a0ab43a28db503561e841338f2b1f9a1d247ea803b0e6a08dc1158c0706263de25dec5bf08a70dec1ec42dd850e) (ReplayFast.packedGroup 6 0x35f47bc81bf204607742318fda9aeb3d946d14d239ffe389a629c495056a000c0778d231aea356c6168e2d056a01540eb81d5189230a46298e378676374e07e832b0ec1356e24a8003049a0fd41f78d5b0356374c6ed8de71c3235141468c8c9ba703bc16281d7040212bc17a82871b51356e15a8dd31bba32346a28d5b1aca00dc146903a9aeb03bc15a820d1aea30b46108e37031e40cc0eb82010ada3144629815103963d8a71bc0ef1d3607f4614856d1c4b05446284d759eea03bc6ba818f049a389c16281d7040201647364d7581de09340fc81fd03ae3dcc0208fd29a47000c0778495056a083402a8d751c4a30b46278d231c5b07e40c781ab2022306a712c495056a000c7128bb11a8a35948228c8d006e0a3469387a10b4a16fc6ad83eb1ab93896001824d092a0ad46ee818f0356368e6d18cb89bcf0ad47ac4ddd849a03bc6e98ddd1bce376a6eec2b5041a0cec13587491d3a3cdc7944ddb856a32ec6d38e37006e0a3469387a10b4a16fc71683eb1c5d374e126804319da1a7c8224d75800612546ba8c45000612546ba8d55000612546ba8dd3031e03bc15a901903aa3764162902308c638947ed4dd99c4e12526e9c2b51d3a40626bacd751b2709346164d75987e03bc15a820d00aa093469181f9031e40cc162870d1852071c62984691fb5348e0de81d71892412c6294ce999760b746d34ce59cbe339407c82dd18e130fe627824d1c412f2630a82f4892b352424a8c3f00a22f246ba80d502b2057c0a98ce91bb6348c7b68dd31bba364c23984f71bad0e3e1c7838d0d31364e6ba81bf20023cf25e4c495187e2f240018d9301b203346ec8ca5209233a4821cf4903560a7c821504981de053c0ae8d231bb638260ea8f2e9b7f01c415b8f3d0e2e004c3bb83d09b27000c24a8c3f209233a407780511a9241346528d931bb2413c0c78e091ba6075c7b68dbf0401382615b8e08a09f03bc0fe8e9b1b7f15b469181571bb5364e24a8c3f00063524028904919d2413465280ef1b7e075c0fc818f1b2600b41468fc29b7f374c6c981c9041236fc79e504d81de2f247a481ab200e0a7c0fc81fd1ba63a246c98ddd037a3764104904b88d23cf2824c0ef00a2352407c814f02ba348c6ed81d51d3608040c7856d1bb237740e584691df23e2c6e94ef980e20adc77c4f3d80e20adc19d8f3ca08f3c94135504581d6010c1268f4903560a7c67681fd012a3a241dc854108ad3bce7798fd0a0873a240fe50419dea320a81fc047012604dc6b68287062600c4115503d83fa15c47444fad831e3eb2781c20d1e0540ee2d28d26a073130c274500783ae401a80bc29f202d033e0678cb8a06f35f406e8e209eb3083419d826b0e923cdc77a8f589ee738541068f72a06b0934819cc491e263082818cc21032230ca817c6430d9540b625d85229bff063c0c98dff1aed05be0b782389bdb09346f6502b858a075c1b6502380b607740644f73a04632e2672cc9d1ee63392814cc831ee63342336c2c705ea185433686c6a04b183c303433d8e9a3c8c13586a70679408e7b98cf2a04319343654f6398523db48018c21067203e47b1470d83ba3db48018c21067209ac3a58f010e8e1c34619501d8326404616e8c3aa017402c6d1500d8b1e16c2805c1931af9368e16e8da2a0070774162836c9fdf06fc0e38d169fc70b140eb836d0e7a3f8608483549fb70ad4106807100aa1c547b7901e9c4b072c7124fd5841a071c7e6c0fd1f5b37547b14f91985a3dd61268d549eb30934794cfe10e99389e70a820d1cbe03e46794e19856a09346d18e271c32169401f8d269d57016c7ed4e578392071c6964e11839206fc6c04e0b8b0216aa704c2dd1b2537fe0778de783ae07e26efc51f02e136fe2348ddc9b6b15143634db38dae1b1a6bcc33b039205aa24ac4951b8d349e10482671eea08b2676c1390282040c18f4c438a22130c76e474586f60f4231cc639019112561268002891b11cc77540b383ba016c05944878b1e181a0b7cf1707ad01fe03f8f6d1a5101fe106807102aa388c1f883f91c9e386c6da8e208007000c246807f1b7e379c0b78cb31b7e0ad46a98d790326033c6ce82dd851a3eb20b7cde71966075c0b78c43019a00b470882b500ca1bd477f90211e4602fc05c8db2846f4084676416f9bce0ad465987451b3a063c1468fad01a6382c1f78e110f4216fc704407f891a000c0b782dd00fe036c6a6820d055e323414582671a8a00dc11b8d6480ff01fc243815902a633ac7b68d24890f0abc1068487005a1252243c15918e23db40a98c8280ff036c03f8cad0326121c01b8d968e1310e403d4487855e37fc6cb8207051e01e438287090e6a3cdc3ab822d1eb23f4203fc1bf00de036c1578055041a395c243807f1a4d121e72b820d037e01bc06d82af00aa05542438c1b18a20a2c01c826718963c947b583f32049121e10681bf00de036c157805500ff377c14581930072099c7928f6b01b60a2c10682af04ce3dbc384807f1e56121c21d4e57841a0abc24a8c1b055e083424a8ddf993a036c37c81e52021349e60d8c29006a3db46104d098b7e331a24ac0db03260a2c6ef42dd82de0abc246800305ba35346468d41041a0a2c06882670e923cd424a9023185912563a28d45031e3eb216ec16f055e0154246800300de0b746568d7701a2)))) (q (q (ReplayFast.packedGroup 6 0x16fc2b54bc988e615ae1f68d30891b0ad410680711a2e055c6c483ed0919077e001849500fe08dc19e874d056a01540388e111792077c629815f0ad638cc71a8c4b0e2a3bbc79184f71e4d15ae19e874d1792077c629815f1c220ad4106805506763cf4135874b0ebe315c27b856b19d211dc2398e4299d3390423a8e588ad7031406180f30cde1b3c1b286bf0ad607940f7835305ea12dc47f8cbd812206da62bc20d056a09ac3a48f35197a36ba629c2b5041a360419d826b18a61d225e4ce0d1791312e27b84731c5d2f26708820d00aa2f2479e8c4b02a634dc23b84731a7634c416387a298970cec15a80551a2e374c6c547618b3a3fca19ec2b5041a0154038833d058a1d8405b81bd03ba315c0a98d33189634dc38a87991ede1e04133828705ea195c6624c5780e23fdc78e8c539e6a32f46b64761867a1d3470682c51fde1d840a98c4b1fb51d861628ff71fb50cf615a820d00aa01c470887610286314c7188e3508d21c547778f6f0679314e10680551e7a3fdc0af8c5309ee315c23484731c79315e72684671c81314e72584691ca51d863a681df0ec131362e286988ec3383470882b5041a01545e4833b1e7a312c07e815306561d846c54bc99b02054c696474d85ba2df415a820d0e9a0cec13587491e6a3e5c106805505ba33740af8d0509ee31325becf411fc2400a3a6ccfb02b2360216ec2dd1a2e056466842dd829e054c66e423780fe125415a8003046e1d3466b8bc91abe0b740eb81d51ab234346b1815716fa358423983ed1ab92f263a68cd7056a2f246ac81d705b92f2615a82dd1ac611a45be81d51a192df615a805500e207341958f3885bb03bc0fc818f0356323416e8d448e9b03bc0a7802f02ba34346b081d5040215b46af8d630e9a3e2c6ac474d88d20ad402a807103a23dea11bc00301de01fc24a82b5046e1d345e481d7040215b407781d703f206ac0c78f6d16fa055c6d14bc98006125403f82370e9a03bc15a8bc9018606f40ea8c531a5a055c719856d03fa063c0d58ce898a70ad410680551e7a1dc469b8d3908ee11cc69d8d310cde0bd41f382871a5e347c019903a979303bc15a820d03f208040c781ab0ada314c07e815717911d36001849500fe08dc62b874c99cb167c34c4c57846e075c16282b501de07e40c781ab1eda3f545be474d856a083402a807118ae06f40ea874d1c6238d423487151ede099c1438f4919760a346d3474d856a083402a833b1e7a09ac3a48f370e9a312a62bc0ef056a07e40c781ab19d20ad41068e5f01fa314e77a8b7d99060b7468f4237846e03bc5be81d7040215b47c58bf197e2053c0ae8d3497e333440ab8d0496fb083402a8b7d041a07545f880f9029e05746968d351cbe15b40c781fc97e30ad402a8cfb19a238dc6834b7d96fa03bc0fc82010f46063c2b68bf1189b33ec6838d01039211cc79e4b7d81de030c16381f90402063c2b68b7d17e303e40ae8bc99cbe38ca5beccfb1a16341c0e484771e7919b6694814f19e508de077866d03ae07e41008543037219b40eb82c5056a1ce45be8cd1005e08da5bec1d7038e053c6818ff11fb519b615a820d00aa19b45be8cfb197606546744b7d81de0cec1358f2516fa40a474d818f19c92df6038814f1fea340a336c0ef0cda005c5be8cfb029e1cf46964b7d856a083419d81c916fa09ac06187490e9607e479b8f010e9a3c0c7fd466d81de0ad410680550cda2df467d8bf1029e05746968e3303aa3a6c10081af0ade1b1c14f8bc9012d2df615a820d00aa0cec0e48f3d04d6118c3a4874b1e6e3c043a68b7d03aa312e6d88d3296fb07e4064805b1ff51d36195874c8cdb03bc03880c3058e07e410081af0aae19b47188cfb17e238e40ae846b1c6615bc3638e35053e072c04b879908623812336c1c91e7a3c5407c8d0308d6342a1b1c0fd029e397c67d407f892a0ad4106800318a601fc6168c3317ca30b433682b51c1e06fc1b18c491a4631540798b7d056a0834038901708a2313477585bb1896315a626cb7d1b55312e36486c68e830ad4106805500e20fb41f98c4d189616fc01f874086c719b415a8e0f037e083402a833b1e7a0d8c1358c290e923cdc70a8d229c37151c3634e1581fe118c079901700b60ad41068fd118aa16d42dd85bf0296315c62680c307b619bc32a80290b3a181a336cc4f056a19b40728d228cdb0ad470781bf1a462df415a820d00aa01c47fe8f6b0e2a3c947778267050e024c04b81b10cda409c7e84e0f808e348e80e8c1a86c7083415a833b04d61d2c3af80fd0656397c0f2836297cb30cc0df8c21206205347b1903280ff12540018be51eea348c12683ef00fe1cea6bacc971ada36346c2828d1c1d01fe126807e891b36346c28d8b0b7e072c246473b856a08347278e151e460cec823873a9a470ad41268d23058a35d4075804107de36a66d48287012e129417a4e1999e635f40ad8e2297cb000c1268d55000612541268be51c59368e66182dd1b5d2f9600184951b4609345f2807f856a35f40df807e97cb368c71381b10086093470880eb041a015470a8e2117ca386c79e83eb08d6386471482870cda025a70dce151c42386c2338f3c9c4f368c1268e271c5b0ad48058cb89c4f03ac021824d1e860254676829f0a8a0ee422b4da381d63dd41268d23058a0ad410680711c42) (ReplayFast.packedGroup 6 0x7dc0fa80c89893140c35848bb82660c8a45cc2db052522be169865490cf20244508c2d1866224c06788bb1172219c40488a118921b2c31085f90be622bc6d688be833b04940ce48af915e1984242833c915f01cc03685dd115e16c41cb843e98931b2c2408c4891731b2c45c852d083e105c624c655187f0b4c36748b98d9618840398071187e17bc45c4c3f8d1e3fe2619c809114230b4037807316fa149c43e84b90a1e13e42b983e709d130b603780730a6e14fc6164bc984ea180a42bc69d0d8d20265e48c33187e224c42b8809107a1b1c3478be50f9631160bd852e90131b1c03780710d423d444044c3f98662f24037807316fa21f434f86c6987709d41a74c3380de01cc61d8c330f9530ee5f288569867151c29e8c2d90fa2df44494c2986ae1b3a5e4cc29179222ea614cc2110ce183c30c88b9180a22ba610c07300da2fc2602c07300e22eda5f8c48908792f96037806d17a307ac0cd4bc980e601c4309860b115e22e45dbc5830be12ec609984ea96fb12ec29347a180aa1dd478c8eef1e3a002c7e8478781c603223b8c53b0a651d36215842f070a080a3a5c7030edd1d061c0873b87b21ce67db80648e1b014c3d28ea5028d1ae6019866d81ae01922bdc5950c0115d666485c1197d15ae02080948acf0b1c337847d0ca91256083873c890f132c296436583b2041c0c242dd8c3a117a135c57b0d7e15d20f6c6b903fd077e0ec814a819f132c29b852c813f04040e981a1030901fe306848680230a241048f2a8007000c0088dbb1bda310403f8d7702b2057c0a98ceb1bf634946fe8f6d1be60aec06a8d4d037e01bc02a84f71bee11cc3cc86f51fca019203fcded188201fc04f8bd101b203346fc90431959027e03f809f1dea349204fcded1882353403f80cf195a00b4077805517a2071c07e81571bf6402404f8df3058a075c3c38dff03f2080415e81ad0ade3804363866905ea0a1c7e1409f8576027a067c0ef0356401c74d8df31b2e349472b82bb040e03f404fc32b1e9901fe6f68c4119d6053c0ae8d251bf6353407781d5040237f40e5856d1bf23a6c2a18f2119d600bc0dc80d91a9a01bc02a87391be60aec7bd406380de015415d81c91de10046001849500fe032c051809f01aa036403180cd019e361c64b8bb71a820ad4106805503be011c80b845105ba345c7b680ff1b020cec13587491e321cd481f818f1cbe1b1c0a580110ce2030c1e882f51b0a0a1c6c68d6d07ce07b216ec04708a2405c5db87711b020b146c686c70ce20bd414386c90f4216ec6c741ed9a4e16946c141df9a820b7466e815d1b12077c5be8d8083bf03e4038833b1cbe09ac0c7811d0e921cd43738d6d04560a1c049804909ee404c6c140cf819e077c0f6823719710d8e0ea8200846f3d240d58047053e07f4676869f1d1107b60ef866d03aa3cbc679815d1c45077e0ef8c8d03da335c0a7815d1a1a38246b041df841a077c0f6904101fa055c661856d040207f40eb818f1cbe32ea0f6cf4903560a7c81e41df841a077c0ea82010ada07b4638815d198507b615a87391e0633ec0ae8e3283bf2fc42b6820103fa075c0c7836319a23c4c69640cf998230140678d33029e055c6818e4b1e9206ac14f8566819f357c15a87391e0638c204fc0031f22077c03f8495000608dc2b5809f188a01fc24a83ef0e7607b40678d7483db01fc065804307de000c24a82c51b51027e04f82b5041a093461981ed0e1a30a47b68c49067609ac3a5875f06c91c3612680fd02aa314462a8741187515ae15a820d17ca09341fc8e18846f077c03f8003206e15ac12680dd189d077e03f8003046e077c5d88c2d208a356c64680d31abd077e11b81df0e1a356c622470d80fe032c0018495046e077c62b81d7040207e436c81ad067b14542b9423783be35540ef8495000608dc386833d1fc631141f7873a8e1b0fe46224237800630847f181df188a308474e818f1bb1077e0018d9303be3bd4001807f0196125415a820d03be075411b824d0e19077e610807f013e032c24a82b5041a000c0ef8d5b185203f43a682c503ae3eb40fc474d81fa312a0efcbc90e9a15b410081fd03ae077a3a6c24d1c4a1d32610c07f0006308406e8c3e9843000c6808c2100fe032c24a8c530005308661080031a0201fc04f80cb092a0ad4106800319d234141628d2903ae07e40c78fcc9a0b31141f8873a99d3027c3a68bc901f233a40eb824d18970ad41068c4906760cac625826a99d31d3407c809f01960ad4106823703f20b147d64c2180fe12540018c2119d234062b58d7c99d3032c629cc5318ae075c0fc81ab1c42034c65c4c57988a37740d58de71bb5314e04f80cb056a08341268c29189e03f40698c1b1e92401c1438c4904ce0cac625cf090e91308619e874d179205441268c5097930934614474d849a30822b5c24d186508de065820d046d0cf67118cf302a234a211bc1f903bf063c81a407f892a0ad4106805500e2000c03f823703be35040ac815f02a6335c6b08d0d1eda35646b181c3067a357c70684f71aba11cc38a8f6f0f1a099c143856b1ace1704319456b818603cc246c66f05e90cf60ac8cd702a634347b68d590386358c15a805500e211a42ae901a83bf08dc03f849500061d3419e81df1eda0ad410680711fde12340af81531a6a34dc69c8bc91dd6)) (q (ReplayFast.packedGroup 6 0x41de34984fca0eb1a8473f4ea180de3a82839c54519ad41c600683d8a0df18740488460a0db081c822506781820084833506b87021042834c4bb09b5419e30a860b08511cee00980050e75419617c8fd2a0c7184c2d850618dea1db41e8474b8e9601ea82fc61b0d8d417636a8ec2a0b7017c02d84c309f941660a68c269a27344c0a98159199d344e66d814f1a253cfe79f823ca0af14f40bd81b4a0ab017c02e863d0ba5414e204843ca0a314f4363504f90ea07bc422504d8c36348c18f504b8c3616ca824c05f00ba411e2c685d0a08b0abc77546e38dc63f42821c6930d2e086a820c2071f730af47e8477d819a11bc290837d086e10447dc877ca07f123c7dc8784a05f1b5c817503d8c9216542e6503b889240de1c28426a06b024c73f8096a06714840b84367857e0d9a783c1c71e0d40c602981cf0e2940a607181a30125406e26683930d31394e15a823c8cef19dc35e867a905b07340a343418a76105c24340cf8d4a0d040678a2e8ff7406434c40cf8d4a1a8c7a78f7d1ca61b64169836b105a29fc32880c9147e0d5c0678a4d095615e40f08372819f3df480d86210cfe1fec0674e538c42150429b901b149a1fec5334cbd8a2a15cc6f38e6c86833df435186a520360d0419c8f4f1efa0b4c31083570d4a1a0c19f8a6712d21fec526854106da076c0eb8e53197a23ea813c1e506e540763c3874c86833d3c1ab86830a6e0d04250501b94fe191c5415019890217e41c984289f231b642878f290aee3bd47c850178956404e6258ffe8ff719fc789434182c60d02067cf7d0c4229fc5338647019e2a0c20285ea8f7b1ef408e812312311ef6470811f13e51ed63fd87b502461ef23fdc11f023a1fea808c077033d402e31e86caa0131a8c35650078b06169a800c68109b93ffe2a185789ffb17747fdc5a91ff319fc3574ff783ae36a27fac6c5036e06d402380969fe716342d84ff18b02169a7f7c30b025a0c8a7f2c6231fc7161c2f54fe18c3a02441524fdb87620f0c0144fd58092026a779cef300c93f4e35385870d153f361ab86cc9f870a3c6534fad822613727cbc5810d153e4626184fa9f130e742d34f7b873a136a7bcc6130d8d11762a4845c9eeb048c18b4f7386ae3d3a7b2c125062d3d8e0898f149ebf146c2744f598d4a1aba7a6c2f9023a0c5a79cc2f9062d3cbe08981b89e5314fc2878cd69e4f18c43c687149e43160c2d44f158a0a2282789c4090bd53c362838e049beb0e7412f84091be93c0e2c1825f1de310242f84ea58976141c74ec12309b93a6e26285329cbf1b140db474188da1d0272cc2ff1ca5395e35086c69ca705941a04e4f86b20dca726c5051cd1392e2ee86ac9c8314147024e3d890a199264cc19519310cfe12f833e9c731aec71bc21704321a6271ac69904320d52719c46d07020f647d484149c6303cc25b4e2f88e20e042e083d89c5b10a42178e298a761282713c07308de1e62712c5590aa5388e0728299012d38860ed834b030938660778d8e9c231a8c3574df78bb61aba6ddcdf7066e36ec0eb81f9040214540eb8f890a86384424e8e158db215ca708cde703ae36a41aa81a10645379e02d8de69763130c5d84e0f8b0616aa704c70f04a5381625d84dc9c0310d42198c6c9bff2de46fdc2db06e136ee1838dba9bef075c6c582009be731d40ab8c5a9bdb182430784269bcf017c27f4ddd81e2038c6394ddb88ce1ce41eb40118bd200426ecc5210821374e2e582449b77075c1b68f89017208026d6c1d71b5a075c10080b906da0c1c6d783369b63071c07e816a9b5f1b5435a4dad9f120c1c19b8d8b8a2e362a6d5c4bb1cf936a616580c89b4f183c3014da3821a06326c9c6e50ded363e0eb80c89b171b747614d8981120a926c3c2ad05be3c347b34d858b62186430d809a9b070ab4104828904cd360623a85b907b135f60ed834b05960db26bac34b1d6d35b603b8440853f0a7c07280969acf152404881ba9ac716042d44d5f8a7e13a20a0c101030904ee0a080170275356e1dd85b09aab131476e4d3b898a13a269cc60b0d8d34de07384b69a6b1b6c3634d3380da01c4698c225052934be34385aa9a5b184c33e4d2981ce025a692c2f90629348e34a85b09a3f14e426284ea9a2f13142774d0b80da01c445c4d0782f606e2682c3bf1a03130c2764cfb8a0a1ac2674c5090d61337636f84af0af9335e26184ea99a309d41aa4cc38a0615ca660c5dd0d5d32e62c7860098af14ec20f852c98a714f46224c4f8b2216c2616c593005122fe037807316f9228626e88938d021ac243ec1ef0ac9219e33f85a69057164c7af434386861b5445f86d91142142c1a186d5117e39a4415483d8972149a404c50509ba136c0898397037611840f084850ac91f2e262852c8f5f05ec250c4cb0a5d0bc617482f0868701bc03983430972128429388928943132c1a1c8671012228461687af00de01cc627887d09421f2c5be88930a5e0d0c0ba8c330da10d0e1ab84a10f9620244508c2d00de01c4297817b068620f2619c6450c86032462584b50af112864338809114230b43d78c33112614bc62984a1096a1b3c36581db18ab19140644c5390122284616857903c201bc036819a989f20244508c2d189e31462878572989f219c40488a10d96190c32286cf185a1ebc25a80c903b614bc61988929897) (q (ReplayFast.packedGroup 6 0xa146e9c2cd0da535de2f886870b060d144e64d639c421b4c71086cf0c42096c2028e39005217bc4054d3383d61592684c0d9207d332628586b28efb00c43be4cc783923be2662c1c91e7932fe24090ac997717647084cb988d23892659c0d91bb51c360e7870c9957184484e4ca981de0d8a03ec03700f9329e0e590328e13034c3844ca5858a386264dc6d90aed325e36f8fba990718548024265856e099260dc0dd19891eae06d87aa8f5307443d447a580ae1e9260bc53f1ebd227629e90e08fcf14e43f3486b88ca42ba432c54920dd1fa62eb8d628fbf0b446e947af8a7a1eba0efc10703bd1f56183834e8f3f183465c475f8dba1e7a33dc6d72015114602384508c7f17ec75d45758daa1b321b3c2c91cf10296052860b10ca183445987d50c221fac112806d00e20a543f540a590ca1f543ef84310fd20294868861b2199029644e806f00da01cc60b8c8d00e232b435e86171d6a329405280c705020d2c368807300da18fc2418cc7068616fc65f40a5913a305c03680730faa1f7c1b3886b01490d9e036889d00e201cc60b8cad0c2e3ad4309806f191a1f5405c8281069632741798d32814b01b40398575197e1f5464e805f00da01c40398cad0c2e3ad4652806f191a1af40528c971992331c33d85bb05823e9c820828103b2076c39f8339190632ec3af832b06cd15d6036807100e632b430b8eb50faa32741e78ca500e601b464d8c1b00b2325c2ba85d30685325e309861700de01b40398c8d00e232b433485f5059a0d2c06481d3192d326e04e80a9014e01cc0368d090dc5305e3ea88650fd21f7c21890d9182e4342642c42b085213141c284ee982f1f543ef8431182e02ec2148385071612cc76c4c178faa219486c889d0fbe10c4362806d00e2326c6428ca708f2305a653c89d00e201b403786c50faa1f7c218886521b2326c6428c8720ce1fa435e8073085605d4064886b05d601cc03890d6990b01bc0368eb5188a031c240847f04fe0a040138219085a05ec6424c45885610a40138391188a0a0a64dc7d50fbe01cc0368cb310d61f5444e806d00e21f7c2188c9b0036305c2144c9b913a01b403887d50fbe10c464d8c17890211fc6558ca9182e329c1268676995302740008d7700c9326e036807100de321c30986c5085610a42958025070a32a464d8cb1026e169463284ef0f7935de00680a920c132ce3ea886521b23ad43f487df086235dc06382cd08520e2c6594d779d6a1f7c218827f004e10a4240847f196701cc03885d319260d0a620c6bd0d9522763ea88650fd21f7c2188f05219e434462080e70d8a1af4071857901ca1fa4867807300e2184c6598dfd1bf235dc2ae8c05113932ce05c8eb519660a02675c6850a4d31063f490cf0fbe10c404b804700820264037807300e2438c6a68c4119d6068c72850e38862025c00c8eb504fe0b0421880970082094a870c17b0a613c163ea88650fbe10c478280bb01ce0384214838507160ff2782c7df08624364782809700360104214847908fe0ff286fc17b21bb14bc86dc69706a9436686787e980da01c43f450398a2240e2460c06f00e23d423f4c8c10fd2184c69888b0a1af19ec86ac6210bdd32ce309806f00e601b46598c8d193a0d2c699cc9701d2094a659c0e104a5325e039806d197632cc64b836f1a661f6a649c5870be132166498c8b190a17042ea8342a1a3187c039806d00e210fc2f883970afe16ba867c61b0c2e433660288b28fd3230430b87e89ffb08947fe4d33844a214a432c7d5219a1f7c6998c2110c934ce3ea87df0d8a1af4039806d0a2a15cc435c485087921960368071114a184430687e51a6222723fcc11306351f9e0bd90b68fbf01b403887e70c36184c30c886b0fbe0a4c16d88428fcf1fe4036807110ca187430a87e711660a4c16d88528ff334cc86786110c3a1fe2867c7df0c1e30143f447f9980a21a23ead0d5100e1f543fc860f21a1203e2ee86b28fab01cc036843d219e203c3ea87f90912435c40147d58faa433c407865d00e601c430785ef1019435e242833d8d8a1af419e50d58c1a2034866c6bd00e601c486650d38a2213a2868cc051019433e3058613101a301440347d58d7a01cc03887d5101a43362f790cb8c421b2a3eac06d00e2184414987d4a1931a542e850c78b1e18342d64ded9bda180a862c30706a10f561bd83d48e5b0a2439650c389020b342fe86548dc71cec3714e53841a394a860c5dd0bb62aa26a1c39d1c1d32661ce8d6c9923324464c8d42a17f03cc077826aa17b16342e650bb966a0e7458750b9840e0aec11a456b81c215aa74ac0431d2942de262852ea16b1a647c990b38b3200a2858c5050d5942be1be8433082142b62fe8e2c9d6b084475a50ab9c6e1a642ff8284a153132c27c46e983aa1ba2853c03f0b4a0e9a852c1071e81428e307859b083a1802850c543213f1b7c83e509d84ea0a8a746c2b101be197c746509b9e320f4284cc2f90d153ee62e08fb8a12f15240dd50958a8a13ba849c5030d6542463478500a11f1b5c3654ca580da01cc6524c91832e0644648508d85b60dda845c05f00ba174203ec28f00f9422638b87950a9d421e1038234a10b097c730508380be016c3498500a1030834775507f844a0c6a791c2b51e451d4e3788752a0fb185c363507b8d060c5a83cc58d0b59) (ReplayFast.packedGroup 6 0x1a8c6fb50ff8bb6402287bd0f7128938e634984f89b0b0eec7f9491d83b2041c0c348ff923a1a747398ead04b6101447f8d850bde17c431086230afe1734590891b1c722b1a6c2cb25123e38e456548ff923a1a747398ead04b610146c288ff21e217bc2f886210c4615fc33f85cd19f624b2878c9310a0a42ae73488fa9b0b2474756825b080a23fc4a385ef0be21884311857f0b9a250247fc40504b6247447f81250be215fc34284df072e16c247fc91d1d5a096c20290f111fe27e42f785f10c42276e311857f0b9a27d247fcead04b6101447f88e70bde17c431086230afe173447148ff880a096c756869d1ce6276c85586bf21aa1b4c1ab88ff137e283c35283710bde196c35748ff84b6101428281eb1cd226f425d85f111fe15fc224808f1b09276e4ef85ef0be21884311857f0b9a276a878c5f10bde15fc2c386211717173450f491d8d3a39cc5c58b23123a2b2471cd0ff1c712e2e34e8e7317163be649789450a0a39a447c4b8b8d3a39cc8789103024a2e2c79c8a6e97173be425d8b8aa1571a743658481218610bc2c683912155440e34e8e7321e243de09290f6a2030e142d850f1941a288c81fc9f70a0a392a71cce390da5392e73489c49c731204861842f070a3fca4a1d0ef213a05fc101c9430db21b3c1b586cb090210bc878838509560224101494384b6101472589431e0a38e481f8bb70bde246431086d321ff0d5c7644e399c722edc2f8893b0cfe33ea71ccbb7024a17c434284dd0a0a38e24a1c943166e2ce459590f98bba1abc3528a58928743e44a28937125e250c87ec505101d43e609290f916ca2d645b185dd21f741ec35750f99df212ec09284dd0a0a43de79c8a849df32d4c7268a649c97101476c8e251c9643dc77c8bb711c13be65db85ef0be228644ec867f0a0a07ac77c50f7976e285a725c4051c9543d6240901b085d43ce7648918a1ab096c20290d4a1e310bc0108da89c97288c76c8e25138a14143528e4aa1df05fc86650ed877616ca875c125127943a609290e783d6067a872c5810bae169a871c4bb09bd438625d90d98b0209a617c8268a1af10bc1c88ead0a3213e2868c391004a433e0a58500a19b1a6c36a86cb090210bc1c883932155427624d909ca15f00a418790ad899e1a6224dc48109360bbc33b509d85de4272855c699068e1b3a84ec17f085e0084154826d011241be064906786d64012830c50309f13eee36f900b0d8e3fdc7dd503f95922edc5624fcf8db63f3c69ac69b1a6940ce08f8f54a02f0d2c802500b8dbe15e2802c6d70d9d3f3e222867c9f771a441a8417f803e05fa7c1c2cb202e36a2554cbb70bde2aac3118aa89ebf0f84854401f8a7602443d7801f037214bc26980bf85520b0414280190279007e3d7841702ea0244154801f05da3e9a00fc01f017e0a120bfc53b02fe128277cc5650cb21ab276ac4ad1b51240e70389029c9728847258a1491ff15942428ed509b5129e25388fe9cf339a447a4e3994f624ec5c7c1251e712e2e2828b89824a13720bfc17f0f6b1b643da48ff877a1182451c947024a2cea410c1d301911ed620b87b51df239e23dac52b0a76105c6b18ebb095602242bc80ef055105fe0b1825b080a05fc3da87c310422e3c47f8f510be238e45484821880a096c4e58a0d0be21a1c1a247c3882e106c4518b8910021f0c43a81251e7220825c4c271030614ec5c4802907921182451c41704b610144518b8a9e0b2edc2f88b1f125638e63438f649147228c5db889a971f3d4455147b582fe14ac5c787b50f8e3c12710c12506351f1e3e387b5088616ca43cc6a30d611f1e3da841704b610143e3887917111f1e3da8485082e096c20284a70f8e3aea6edc5031bcd21662828e4a8f8f1f1c42c85071a652e265c48eba8f6b1ed420b852b1df2388471c8dda9e7b0f842e947b58a76118420d825b030609c43da8f3c8f9b049427047b584e2060c29d846108360ef43da80288f8f1f1c5db87cc8f6b0e5c02f805908021ed428184e09e7b10141dd83bd005221e643f8bb710f12e8e0f58198900b20145db880a90b321445db8858971f2e3c77c8ba29e0b0d947c185009df302e405b828500460612728c101027d374e0f58af09747105c73c4b9985de19f25c7c17f0a56105c6b18b8b97063aea5c4c0f305512e0e17682a883ff2e245c5855d170505fe29581630a76105c20d825b080a01d414c8449088e023c0448e2102fe07fc35d8e511d762e3c2d886951ba642aa5c7ced9171e067447f41ff82c6096c20282870d8e1a747288ebb1db207fc5c7cf51152107fe0b18e5104b607fc09288ff9ea223fa0ffce211df2030c15582cd059205040ff8ba717262e8c5cf8b99172a2e3c23b805503a2037c7e74ef99c420a140648023042206f40e9813f17262e3c5d18b9f17322e5402a82bb01ba11a47e74ed994122edc5064ebb84da06040644e5190021f0c0ce887482ff01d40bf85b302c6096c2028e51176e24645e88ac49cf338843674e51923a2f445644e21859638840ed801d019138964f98bb713ed05fe2d9817e9bf3420c014417f80ea37e40bf4e1989ba37f634483169bf3058c12d84051bf206747a88903176e24026fcc16304b610141368181019237e40ce8bb70f8d37e60ce87cc9ac7016c02f850082ff14ac6b18023003a060c0bf8da91bb7))))) (q (q (q (ReplayFast.packedGroup 6 0x2a410182ef0dae09c44028429004200944404c8f8852322e23c89db890219ca4a1c35706e122560928f1491033f6c2d9480d8ad60aa2403c429100b11e424086788ff7134c0c1852e8f6f049479c8a768a5311e4214444b80ea0aa2101c25b01521ec410184050a5219ec22587b7176e1fec401cb3919762cc23fdcbb721ee19ec3e48bb7114232ec87547c98a0642a23dbc67b08961f2459584cb20c21eda3e4c7c919262ca23e4cc93126a2e3c53a444b88961f245db87cf9976286a294c6d70d361b3c69a86cb068e14a43fd47c9942a324c50947c7824a1f0e6fe84de8f730e7427047b78f6e2dbc3da89368f6f17c434287bd09b91ed609288a08f630e2c23f8428889728645db8a22840714f40bd852f21ba1a3c269839104e21b1c21486df0176031474f808b163502fe00f8203089602fa152c6211dd9080e0548203018a10bc1c8801f1d5a0a9436ec1dd0a010a96062842f07223ab41a981d90a01080e00f820306aa1a446d942038152061c012902f085d07fe1a781db030d02fe17782a4815314ec20b801f20ce1b5c80283690d8e1a3c6b182f11b12032200fc01f0152250c05f801f100a02a205fc01f1fce007c4ed80a8803f007c054c0a9017e441c10140bf817e02a40ff825b00de126c3d886dd1ea220da3d8c06f1ea21ee236ec06f00da067224dc7b710062f943fb4203817e126c037806d04b610141018bb710f606743e4449b80de01b440687cf033a2202101cbb7100d02a605485410dba07fc3d8849b0952080a3d8c0a90d3a39ca3d6c89516fa220224dc0a903fe150436e87ad040602a40ff80c10a82126c7dd80890e991eb605481ff0a821b7410180a903fe03042a0826d2016126c0e9901c83ff1ed471440a9a1da07fc05484790f5a111c71247ada1ae1eb2054c0a903fe1ec2054c7c303fe3ab405f86570152126c3e3842f01123cb2054c09d001a02a4037806d0862112c6458c8f0922426c3c247c783fe0304136849b20dd1f0e0ff90170f6343343d6c20303ff09c420d853b1c52060c0ff869d0d8e1eb4224808f1bf216c20ffce29069607fc22386cf0f5b1ec471441ff9c52060c29d8417083609c405f825b080a1eb40148ebb011e0aa407781ff0d8e1ec63e387c283ff01b40ff88a51e0a3b623d6c7ad176e1ec2889cf53062e0be451550f983d6393a877ce6914dd4356217847908c142760f3890895272d747348a6a813f027c2bb48ff8daa1b3a404c545077204dc277417f818a052a05fc17f11fe15240488809017d250e0488549017f249c4a1818d017e06e24a1c023004a0a14063842e924f030c0628942901323fc0bf909d100b43e449388050122152412d840515263df440490d521dd43e687c89271d5a096c2028a931efa20245db91131fca17c42bf867f0d6214142e68b56a2272d6c7268a78a1f3445487c8926a1ab17c43438ceb02c6435287ccead04b610148668a9321f23f942f8857f0cfe1a1c2c18a7b16da1754369823106ae0cba87ccbb716e1249e493911321f2445459550f9a1f22cda889d113222b1a747398808a227249c5498f7d22262d645b18b8b14dd444e28291110d6617747348a76a22339a4541480984e2024440440c180420302493c92710091b7634d86dd0d8d443e2668028a21b0b541bb49278122152420290cd16a62ce454282f9124e0c5a4edc0910a92276a882c4f90d26173287fc1231ea943be5db8b16a1ab06e476ac113062d389617782a8971717747ac4a9381221524240842f004a006c1c8839315260d341a5869915531aec3674a93827a06e24edd005205e0d2c21781b9139b009400d813c924f2df408981630371202640483b517160306060842e9013219423c85b1072610ba402c549100a1a7436380911d5a096c20290cd0dae249c4e6880913f217bc4ed85f09013152434e86c70dae2aa47398a93097638942f785f10c4615fc40485cd141538965078e4d138d2e2e2a483b5079210bc01480bb018a05dc58dc201036d2aa651285ef0be2188c2bf8b8a9527152450389fd0be21a1440449cd8a921a7436386d71ce63ab450189f71446283451084bb0a0a27344328479085e0e4c2e690ff143527361cb84da924f152434e86c70dae3614861480584b610144028e2492071b7c3394805880a096c4028bb7120612ec0488549219a286486a88091efa2822402c40504b6240c25d80910a924334511880510123df45064805a19a288c50a840504b620143108481085e0e144328485124e28842ee8660924f40148338ed49207280c5db89fe91ff05fc47f8fe71206249c8848f5b1d5a096c2029107176e273467585ef0be2188c2bf85d51552059449a49cd965a24e48828aaa924f44247ad8ead04b610148838bb7169617bc2f886230afe17545a3490382fe23fc4e6892722122a4c12d890315470d5c3694a93a1de442412d8a9b15262acc25d812509ba14147be8aa2924f05fc47f892713992a6e0b28f50924f2a6c4938b1b221704947a94fe7a2123f9c1658285004e10bc062836ca2131204166894299d733ac2f849cd82fe23fc4e69107939e0a14063842f1aef0e4c88049cf843216b24e6c25b080a38944e78bb71aee27344ff816511c1273e4e78a0311ca44160b28b7ca1df1b5436786cb059612044a1c285004e10ba47fd09d02fe43bc47f8942a207) (ReplayFast.packedGroup 6 0x144c82e5169877e45328b3d15f06a145962618698a2c7457c014916182ee2d628afc30d061e00a20bfcead085605fc280515d82c6456e0da81b901c6080286ad0d508bd4566160827ea2af0b3436651558d7a1b328a9c34f0c7e1a628a8c69d0c2636ca8a7c69d061a164c34c514d8986151c869514b8a0613c28a3c4b90d12451a8a4c35302c639c2899d1330629361630c8d84a28f3b54277514582c6149a8a1c6870629450603a81b89e5f01d4797513f94de268289ed06916a544ae3108662a2430b6c8945119891201dc21e50f385b61992870c9430da543364c88ac915ee2cc416d84890bb6199a83dc58d0b5d40d6014830d216940a62448d32a0130a3c18d4fcf8daa1b2a796c6190b6129be1128d2514dd3be60898cd69d8f4454542474d844a383a060c74d018240a2757c2250631323e53491151335322e2cc869896b30d547578350895b1a541a74319863212b42d54b2b82263ce2481d07b0d61200e3518c488fcf164c2d647cf872e383a3a6c01f098a14e43f387fb0a2213a468f804b026d12b61cb811309dd0306621801e817f036c83640a99e7239a4089850309d5007e0548ec7206a18543a6801f13ee2cac060869b0db639fc05f912b132103063a6801f0cf6200a00fd035003e02a430a86db2012030425686cf0c8a0dac3e744ad8c2a43342228d34895329547f1895c803f1d3405486d7003e2b34645874d146a19ec56386a51e962b1200fc6d70152322c3a680a92052007c36b90290c2a12a436b9029018210148478621090219142178385095a1b3c776835721e62c7a405c2d5191d1d3605486d719161b5c05480c10e9a1b3c817836906d610ac3e7cfcf01911d3636b80a9206a185400f84a9015219ec3a687cf1016240c5ba8a8521c22d4a481c0a90e9a40d433d87cf01823ab4817842f211e0e441c28645095a13e428188a1024a3be2405c67b16de2d647968b688f9f28543e78a228e9b02a440589030dae40d430a8541003e1d32645c6131915202e40580a91d8f184c36b8c8a90171b5c33d8405206a1854763869b1cfe1b2c310880b22413f3e30a82f31f9d202e776880b024a17ac79c858714e93b1e88c80a9206a40bc33d80c1080a10bc1c2908f0c4219142568eed1d8e202a256c61520ce03242568ed69d8f04947639134a2331b5c202911922793b5e2a48ed6803f185400f513d9412286488bce4d138140d60549029a05e10aa805ce6913813e0e1ce90689a5f34bc18a490388f2445a254c54109521d36805874d0902240a3a6c0c1085e1d3400d80e3206a40a4049869106aa0d440fa8f82a27708946928a68a2730894732513385ee0d3a00fc0bf003e44ca89bc123114144ce1778fe0a22f12a42154d77873a137a645cd77191610ba80ece0516993f8e1128f209f7f1a342e64c458a823112710c2f706a9215e34a85cc9007200c59540a990ae02a2489c98311a6256a42bc6c50d7a1b0430a86cf205e1b2c2149019072214bc1a486988f931e2c3ba44178d120c62054c7c90a761b5c42b87c90dae330c054908f0c8a105c489887f2265330e1b586ce91f332ec4c747b794ba295465d8a5681531f2429d86d710ae1f2429d86d7203a02a43db88f90a76423c31086d7203a101433d8eed10173f8c49a47b78f9202a440584051f7e14ec3db8d35024a1b5c29d8e211362330c88b4fbf8a76423c3108d350dae3bb40928fbf226b3ce453d480b8dae105c890880b0d9e0da41b59133819212b489851218dae19ec20286cb0c424482898c2f30cf944867769120a25f1a8c4e1512d8a0a282a616c5b30b5a0f246164ed186ae3b42895c2251a4a2962894c1eb06ed3da67b4867c8a5714ac34c512780ea0a5a891ca73222a269288fc2f30191446e73488d89c43089471051179e2a26827f3c4a90af13efe0928ec7198722842548cc29d8f049445085051e7229aa647c1e106ed3116254857293d339a44e1493d85e63efa49bc3e109f1236e25286728f9302a436b8c8f0f92236c489899114b2445459549138dae101488c867b0dae101488f8b2891b71b5c64787c9080a27dc88c89f291a71a9c7a547c9815227a433d87c911b6311448988d3127a24dc1ce8e0b844a382a622c40513d219ec36b8c451d8e445c4664c45a23e24d2583c4d7062d236e4f486d7080a236c4728ec711c127a629e90df205e31123e4c0a913d22c1c05489e90f6210143e486d7223204947f3911b00ee067c89191259e7228e2891c1eb1e7229ec535851d1d9d446e79c89628f9304943e449e9880a27a4202867b0dae446c76391219426447e2c3911d8d9618842f5511b93ce446615286ca991f35dc647511791de44561128d24a20f136470750f7873a2edc21f828d1a85437e29e90de960f101458350eb8db61ad2583c12521d62c1c03b8f39087e0e7453b4b07a0fe2c1a875c1251e72259a86ec5051cd226e286bc5051cd22522763c39d1dda1884763843aa19b1b6c339509b895e19ca837c6210b9923e647288d3126e089469288f8a03b05ec363868f0a5d405e31f85d0a0131b6c6454fe79e72291a7ddc077052927a64a98a1513d20e7403b843e8f931f244504f2d8a0a21e2782c2d5054502a60548dfc9db33ce45394ebb8bb240226fec2ef054537e61ce87c69b13080c21f4d6381ce0252402c2d506e9080e03a82a68153)) (q (ReplayFast.packedGroup 6 0x3b2c5664329932a2b3452e83071672160c1918ecb06ae43140f7832903be06940d0837718fa0a3c68751a98dae460a8d3c25b0c4217b27f1ce69137d27f636b89fd1fc6185473485d91476466e31e88da93fb08944fe8d431cd228f28c8c2f3096619da4f2c50513ca17748588fe30d4a28f28c3cb65168a26948278b02a307185473f5181891221f2537ca6f141928ce5198eeca2c3008c8b05163811a425a87bd11514a543be11287e8a19b058c0da504f881243da81fc4e11f83044c1914f95891215927b1c5071f053ae616d90f30aba0dda74dc5070246386271ac3571bf5376e1aa8d5b84b6231a519c40505b60a5c03a8e5d1c1e17a41cb8a3321e52c6603a88b8962b0e5c2d54af79c6a2d6257ac40d081e3bda579c12f0b2e458a519c48508b1231e2c185ec912f05cc2a484970192021c22c488b87be13fa24bc4971f29221e02f8fc090ff089418a48758a8e05ec74d481b8ab210ea1e4c3350d6d069e1ce900682d708040748f3107f900863d78021034e3ae436a816b22d2206c2818de7034e0f248c1881f8c32356a40dceb90daa221c8cd8e69103500860d38eb90daa05ac010881f034e3ae436a816b1116466a40fceb90daa466c44b8e4d103d0e3628286b28043069c75c86d502d6466c6ed83c90042186483483972301069e1c686d7034e1ad451941a7871a45441839187034e0c8a1c6d03f071a231c8b4887521de2c8a43ac38d060e44748b4887f10ea2c5457a8b25230610247f28323164204a42d78fdb158309047b8487f871a231c43f8a5f156f1424734487f918e21be183832302263d521c6c8c7060e44748b4869d10de2adc7b1899110fe2bdc5649183091243cc86686210b9e173434c824107192ade8b48b370a0a4442437c8c7060e44748b491a7156e3d8c437898915e62b048c1848921e618843118b190b9e0c8c2d7824102523f6a55bd1a7118e45a48c8904f12f6162455b504f860e44748b484092352413c741895ca3533a0c51a504fa2d20b6c3ce839706ee16bc8279182a34f231c8b491911d06296a8c8c8c71ec70c1c7b18322918f231c1839169234e2d9c4d28ae105b646b48c848c7918e45a48d48aff163a2d548d98ad8871b0e348b151b3891246be283887c918f0c1c8b491af118e469c4ca48c7a35e231c1839169234e2b342c4c2db0b1146c631090f2a35f0c1c19181131e19231e1839169118e469c59d519d899a1a62463c307223a46a446391830a0e467483451ad82c6250c86251ab899a0f6c1ca51a9860e469e19a831ea33b0e5c2d74887910e466e1838619223a460c2d651939cd229928bdc1631d9944760978322a1bb463c837c049037140fe6d78a3299270b6c3314c4f878616ba519c7af02d527f67348a3293cb39a451f416b82d6279450389fd22d227bc282917293cb45a40b589e513f6313c4f68a1113c2288c204895716fa058c8bd9187144a12247f282db143e41bc33249e5989e05ac4f29169192640fc86e911d0a0a45ac2448e6910fa26da8b5ce69138d447628286130b66436e1cb9068a07f278c4a689d5081240fc4fc848905b63f94332919d13e941962c68e20a07f102436b918702c639c4342911c992745a481f49e5a2d227c425d8a0d13ca10248b5816322f6466c4df8c931cd2282c28190da84bb190c24f867282d7313c0b5825c960f2c1c7e9425da2d2097458e8a691d3b0be47ba43b187c2100212ec25d0762141c74e4eb18482174274ed1690762140c8c8816321b641921d8c25d09763a7212ed1690b422c9c52e8b39110a26544448afb05f210241d89193087610f42818039234e1a1425e84bf0be20ea412e8eb0a34f2ce47388fd302c6436c59a43b1890a122459d86130dae19cc310863d0bd6161c59a416b82d60ec25a0c2090dce1d247b343b187622d0428288931cd2136c1cb86b10d4641ec5314b41a2d20ec47418a50876345a458a8b411116297c17c86a51cd20c5c26b8fd30d160ec459f51a58a1244da1d8c57f076105ae62790ff02d5467e3708765074d466e33f86a50d4617ac8378a6c9c430f842e64c938b0e324c345825b1c4143be28490eea1b745ec1f085d109f23ad486d4e7d8c2641e20b5d16902d639f48cf919aa3471884366519f8812142c8cf51a18d7a1b3a8cfc6b10cfe45f42f5919d8b1a41be1f0906ea3373a0c52c51998c2616ca8cbc58d1ee139f60b591691d06290a1d8c5af07c20f0c1d885d10482458a2c4c1ef06ed05ae8b4818f0b420ce443b887313162c8c57a840914a60be43528317062a088c10e816b0d0a12f425f85f10dc20a343b283a9087d05ae73e868b1ce2072c2c480f902d5465630985aca3272c7457d8b39081210f403a8a5d05f215940f08d25062e0a340898ceb02c606ca0b5c16b1e021baa8c8cb0322f22d147388b64a31f06d40dc80e3012d461e3099186a31b12ec738518b95ea2c54591840919d54626358868109b5461e8bd85aca30b102421d51838b2616448b14c4f8f5e18641dd8c4f079246062d885932106458a8bfc6a50d4628ea8bec6a50d46295a1e4c5490c32006c04683c921a941965398b6122f241945b2517b8d2a164c5ac5179968a12ec5935177a2be0d3a8bac0f11dad007e00f8fde900320048b151739cd226f28b8c42b22df12047e7516d8b0e188c2f6516b93fa27947388a0c8a27) (q (ReplayFast.packedGroup 6 0x3f4c18b8223043a2db4089811b1dbe2dc416d8dfb06ee0d7c1b081e103e20e340b18af516f90e360da8ec106a61afc8ab422795ce0d5c53d8dfb05f22dc47e9867b16d9050e35080211b5e26ac5b78b5d15ce1ebc5a68143218a1f540b1825b231a2df476682951616179c8d48eb916e1050e1ab8eca803f089c0a187af003e0e341cd89a1129e265c2c184bb12c21a9484c439b803e0e341138143073629bc2ad89bf19761a9450586af1dbe1774507439b871a007c537801f0286089c1c6839b06ae37ec25e855b1976136a2adc22520fe441c73244db8cf6282a25eca71222a283a1cdc9d7222a28da1c6c01f071a25840a1801f071a1ebc4cb86a1044e2e2c4d191a912fe14247c1438d844e050c00f839b071a1fbc36786d30dae18845b185dd19250e8e7b0848e87370e341ab83070d4237ec1cd91a90a1218f47348a4487372adc538438d8f5e21bc56742d99eb2294a113c01f1316089c87b89f0844f007c4c581430f5e1a8411390c50faa058c12d918b2352294c5c58b24844f2b0c529835711a637ec590867b1649050e00f81431b5e2d942c182270faa096c14ac4bf0bd9050e00f8daf0286089e8918a108287007c6d78b270f5e36bc57086a106ae26948c38dfb23522d9a00fc7af0286089c00f82950a0a435c16c83298a0a399483485a50d650b66734895e852b050c00f8505044e0a5489c85051d7639a44e289e91dbe45ac2ee84bf15910a560a1801f0a0a089c3d78357052a0b6489c85051d7641a41ce8e69138a26e44f4832922d61b5c30a919a86530b6c1c6837485b3050c00f850505b2279488a89fd14790b660a18227003e141416c916b136e1a9428286ad0bb219ec4f442d9936e1a9442c4295a27245ca00fc143044e1ebc6d784bd052a36bc0a1822705b2136c1cd904f0ab61c041128e0f072e0ca41d185490c2a007a380d0051449156e8278701044a0ca42a4855a8e03413c16d89ed06ee0e362a482db097607841c6455b897e28ca26dcdaf044e27841128d2514810b666d787af044e0b6214acdaf0f5e050c1138295097b255c752899a852b36bc3d78143044e0b641cd87af06ae0dac1b482950746160c82783290c2a1b5c25e8225222a16ac4198397092e097476b80c8897b185436b88131906097488f43a3944a445454342d9991e281a14ac29505b20e6e7638a2285b312ec16c82db209e0dd40f083290a920e361cd84dd071a044c33381b50aba45ea1cdc1e10976156c2af8ecd0a4643cc0b185e9163206da1c6c4dd09b6044c2d29127212d0ca64f69115149d0b6675289e0852b37ec56c4227844e0ca414a90fd0a0a0e342ec8e6912d23b7c4b24295844e0ca43ea825b218a058c28287af031e12f463e9193071a41a41ce839b0746169414a829116fa3b3416c854d00f6104c3bc8700897b089c19490fd0f5e23e487e87d51d6a096c282830722c21a843d789911f060e342ec88971dbe12f43db499195ae1b5c4c886cc8653141435087af21fa0ca48c990691cd244441ce91a9149523e628286a115aa2bb48d48f8315750ca61ab8ecb065118f61ce903e86530e3487e8505060e458435087af0bb20ca47c1863d112e19ec3dbc85b0f6d225e57491a9157118f618387af06523e0c8b0862111f2225c55e863d1571225e1b583070d4246a442d8ae90296225a47cc3071bb50ca656b867b15a5089e6d782270faa23e436983291361264631088c691f3089c3ea825b1b5e23e463e900516f123e686281630f5e1fbc5778b5309761494846855d23621b4a3f7c7d504b631f225ec3e1202d089e35087af1b5e12f44cd8227136646a47b18986844f12f46d789b10f5e266c47c87ef06d20dac1838f63200e261c1cb8549092e264411389af0c46376c0b18b7d080a310422b4991860e0dac1b484970a921a843d7862121ea376c22c81a5064523e62eb89af044f0f8411387ef0f5e266c1b5830722c21a847b1814b130e225c2e683230b322bca44bc3e106d21ebc87a86510a02225c34984cd077a17441208028897b36bc1ab89bb097a3b2c3d786a1132223e4564cf210cc60a2446348f9860e4584310862311f126ee7658aee897b0d5c3d786a1097a3b2c4c8cad915e246a48278abe897b0d5c18391610bae12f46fd88f990be2bac3dbc3e10b9a16642cb911d005112f61ab8dfb0d420c1c3d790f506d2458456c885f15d60f84328822702c60d2c5be8409157e225c1de83ad206a00a434984a98482086a113c3070d422bdc1aa86931d6a17420a1cdaf0042089c25e8143095232ec4c78edf1326177435786a512b912a647c89bb14b21edc2548edf0bba296a47cc6a511a6445435789f50bba3b7c4fc414386ae050c52c8ac91a1e26420a1c583166225344ae82f90d4a23e4734868b0a0612e419881431fb12cc67658b309a1f234c6fd911513ea19ec4fc4b3193aa445451a44bd844e12f43ea8eb50faa096c5988a5918fb12fc4634b318d4a31f44698b310d5e3b7c2ee8b3698fb1a943ea825b11a61abc46385dd0c421b3436b8f3d166512fe31086d2897b0d5c7418ecb1469089e6d78995044e27ec1128d2514b9089e3d7822716390ca63108d5a844f297418386a11672160c4448885132a2b3419484b9097e12f463e835706be0d843ea915304b61b342f886d7081a2cec72e908d044e087c0f88ef698fb) (ReplayFast.packedGroup 6 0x153c0b687210f21402e07481faa013399c2744fef84b6381a7f1c4cf09f9088e1118f329a6f111c69b427984f209b400f4fdf835e1b1a375c37d007e1baa7e3c433214d3f0e23987449f83119c3a24f9188da3e2e1c083d09ec303e40df816c9e7b0a0413e82190c013c860e781469e1f163c3014ed78c6e19d22b1c4890ac53b5631b86029d8314e485b48ad86b60dc2453c5951791227e23a82071d81226e2fe8428909b0efc831466f9b5e22b433788a71136440c44f467180be016c26585008cdf017402c86710cde094a338cdaf115a226c401889e8cdf213416a805f00b21004337867112861b3244dcdaf115a017c02d908b209241dc44d850320aa203c4534d939b260192766c8c704b60a8a5e4c6111791126636b8498947b024451e49918a7a264247cc54511f103462fe910880fb034403e4c3f8daa30fa763c5370941279629e89e49d53186c3f34d3b8a7234ea619c6d7186536fe0e48dbe88b707747c5426184c23aa222cc45b0d8a1162760c5c11e1e3ee275dd00906ed30fe61f86ca9d7316c43f38fda9d6b03c47a2437585b60dd262ac64318a93ac67e38f4e9d5f12ec08f84dc9a5714fc7c84c4799ea311c0a78d2a8c830bac32086769c97038404b4e0f8b220edc2d84e0381da095a6f7c105037137a60e9818c9bcb012c09e4d9f83ae06ca6cec02902ee459a689c25f052130c66898c3120b2307a6ccc4c32169365e14483709b2b0edc26384ee993b32746ce828b1b2d32d66f28fc31b2932be0bb81290371327e64f8de9196a0a346cf4c9f993e0a241478cae993f327c1458d9893cb05e44f24ddb85820b1c3014da5858209f2384c0390e113466083814a99a7076c0c64c3584be3d42615c4351d41308e6158cdf1846054c6694c2b986a30ac0ac8d18986b05340a78c3495eb2bd44ab4d5b8722109a687c4cf02213316269853d146614bc21481791d3d05d60ba852e991f06c41914b638586173a598c2fb067d2c567018da5051237ba57ac9d304be288a579c5ad0d2a16442c9832315db04a40144ad586120c2c0144ad3899628ca567c2d104892b267f78323061200a255ec13306492aee4e782849573151c7338029025613aa549c09108b929be08181050d31292e05d80c5040128f62a482dc946714f429649fd8b1e18442d649e9841a33124f2c4d30a5d26ee13a90df1376184413a89d781220a9a4ddc2750b1e184430386030902440421349978bb2177450e499182f614ca461c9af044a287a44bc3e10a2a0ffa42cc0cf0d61200600f86df093220047a74813803e1b647a7836910030dac2a18cbc8fdb1024152c2a51ef91f8e28a8e148ef326cc1128a248a3b147476144ab86d605cc1a8449986d2191436643198bae188c56442958956126406440218a8e13aa00fc7790632008414a8daf16ba007c44b8a0914d61ede2a384c301511de618c8021052a36bc5494295863236bc010829516de142c0108319052a29dc0108daf06320a547348b6e8c7b161c2f643619cd2298214ac63d060e007c010831906c20c3c18682f70d2e151c3bc80a91472258c76583150a1607bc1ab86b106ee19fc14a47799376402a31ec63d0042007c34f854706c20c6426186990afe02a451c850b03de3b2c732837706ae258c14ac289052918f61b08319004218f43a6ce8313810d8601083191b5e18f450c801f0a8e1fb418c8daf00422b9c00f84c30d3e1de218cc3190f6e0c1c1b0913f14190d8618c87b7061e0c3434b801f0a8e0d8428184eb09d204c41cb88010e9a1f8c4cb4801803e1edc34b854706c2140c275813109d20c64183830d075e20021b0c361003e151c3db87ed85ee26421b0c7b7060e0c647f18daf06321edc1838a110d2e007c2a389a505ee0d8218cc7b7061e0c3434b8daf0632007c2a387ed0a0613ac27481310a16230c4cb47ed8f6e0c643f6881305ee0c54112885890271fb418c8daf1362007c2a387b70d2e1c023f6c3190f6e0c1c6d78e4b14450c6618c87b7003e1fb42a382f70d2e204c2818ed509d5204e2a386970e02204a3f6c30f061a1a5c3f689bb8a8e140c82d84eb09d204c44cbc3af00511fb61838e69101e1ac48b586a30ac319ec4e1454d87c617321b0c5831d5d0c6600f85470f6e0bdc34b8daf0f5e265c18c822512f225ac3f887ed133607bc18b81131d960ddc66b84ef06c20d7c28183970ac21594803854d01be268632f8ee28633151c2c18318932f1edc3d783070d2236bc4ab89e1140e07bc1b9835706ee0b6c51291a90dae27b43668409054926462888ed519ad259e34c89618b2e42ca47cc61507723f7a45ac5991d61225e2a38503176121be1d984ee90b339a44b348139cd21ac440786a312d219ec4b247ef9d0627123dbc01f09861a7c8b0869915ee05cc0a585111d311c0611287008ef33b2c1ab91530da51c0618d831502261a1c58a84ee8c7b007c2f3c1330ab7151c26dc51119ad12f62cb83dd0ba10e6e1f083fa844f13342cb869882873c3456c401f803e00841138143163e0e6c50487af21fe2cf21cdc0210a120e6a113c1430042007c11384bd0f5e141473489c11d4a298225ec50500420e6e73483070f5e298425d8fc109b90e361c78500844f3a0c52a4143803e36bc0108b2f004236bc0a18a1916ba26ac5b787af169a12ec1138ae7116e22d453d82f91a4a)))) (q (q (ReplayFast.packedGroup 6 0x1df43dcca970a0e2a9a3bec77d23ba2ce23bec50716ca2d146fa8b028a3b38043be851d18fe1ee44ca4c7f8bb213744c7477d9c7639546b48e5b199631643be8db6962b185c6fe48d195ce2b6c2828ac4832740140ed80b70dae172c3ef8215004600640ee81d7066e04f48fd824907e20fac1f78c8320c619f430b8ff51c9623446708e010325234619b8b151196235c46888d3119d2c5658a8cb5199a31fc0a88cdaa3f71f7c0118019027a401419b81dd03ae30c281fccbb14d934762798698999b056c0aa8cce990300641224c2582ae05740af8ccc983b30740a88c2498ff31fc1468289190131fe63f828b1a393e6e5cb8f9b17d140d6566890f024a2782700d035207d05d629e81749a07152422b4cff9c0233fa21bd1fb1a0610dc63951fb887210cc6384ce1991232d46708c68a3f3009c10a9195079947de1bd8d80a3eb42ec5b651f3982230042e08bcc92ff10cc4bf4bcf857a3e8a5e3cbc70b7616fc6014bc7979e16e45e351f186aa076c1a7491b9236048c47151ef81da094a8f6c699068e181a8f5c10d03093c4e2c38f129cfb39f41228252a3d3168c34551e78a9206da648c4851a59064e648819299bb146c66e51e5877e3fcc3629038a3c7047448151e18a860cb28efc3bf2071236e36b861511b5477612f88c699c30a341458ce09f6f0bbc33a4c398c3a39fa60cc02d1f6e033260acc39182a0a2460c4c3985160a3461c51db849617427dacc610b4a31b23d2c7a51f6a329a891c595224530b630c8c2c8623009c0128310a3b309d465591d7854e039404a51cb85fa046418b4f9f9f3e27ea8dcc6bb0d8219f28d9c9971426176c50b4f9f873a27b2753cea70d9532f67cf85ce96ff32f45bf84d90246140c34e869b0d42142450c91b31fe2287a5bfc15102b605748dc8557197a2ebc5dc836316fd46e628191b923961a7c34d8b2723662c8434e8cbb163d473e1778c82a397140c3618f4f1efa385464d82d323623ad27cdccbd17d9113e2278f9a8e97034c7c884350e95471621a8d08a36f1a3c27d51ad926604945934f698d761b043398f6923721a3c064848309f132f6281869d0d361a848d991d5197a44c48e79192a2631a7434d869f239132f665e80c30172140c8dc86bb0d82471265ec5032366475465e91cb0a0644c48d6868f018a1aec27d90230d9d46c634781d509f546b68dc91ad019132f628186c30d7646c48db91d703ea32f28ebc6c30d7615da8eac5090a061a7434f91bf236247442ec91d38a162c7a8e8c50b16410cce0a88332a39f048c50c85d71449472e34e869b0d3e472434d86a10246141c50851b78d3a1a6c34f86a10f7a472c8db91cd9242048c47451cb8a1246fa8e4cb2f1676175c59a51c78c8a19d28e2c2eb18aa19d28e1c5db0bba25ea8dfc69d0d3e46fc8e0c5db0bba2ca28dfc69d0d3e46f659685d9166544c635d86c1096644c28ddc9310a0a247a8dcc68f00b6017c27e51b78d361a7c35091b70bae2cec0928a24a36f1a6c34f86a1166a049450f51b59282175c4a351b38d1e24da8d8c6c30d7612bc2b951ad8d1e0f7c27c519b896619f28c9c69b0d42048c50f518d8a2213ea8c5c611230f1654301517b8b2a191c301517386b239841b8825b1e0945861ac8370a2af0b547664e1b8d3e386a8a9ca6f00513f363108fcc9ff708947fd513f8b2a0f84891512784e20d52891c6470b99447e1128f32a223140c7af5109872e1102883c61b0b590f162a283c509d1227620f889ca1ff0cdc12850fd8c8e173a0f9c55d03e543de02880d7055a1c4a87ac5dd1269435e34f85390d8d40262a390089c9701047254de1809613a2295c52b06a934fe30d90789913378469f8c88a16f18642d950b5820204142974f178a8e13ba721c2cd1d6937860cb8c8887ab3c5c1ea4dd78b7e1e8211dc5bf057608ea25ec8b5097a00a2066c0cd00c9337e2a284f099b315cc0788576992b32546eb85b91bc132562df85bb1c85064e63a8cd90326337a644cc950322322269fc1951a7d41665378136a08338dc13e4c8780e201bc6434d8784120a246c346f998ce318437c8c649dcb01c415682891dc93c3e3b5870a9d73186c2d8490b925a07bc485436381d20d8a4c2d15b03aa06d24c1c04302792606074820092f72d5c594850516d91e5e2dd90410e861e5c2ef47a18f420f64006897380263baa4adc60d1e1d252e02980550665233635e82a28ee3107c3b847dd8a6e14ba28ec51d130e1f744b989850bba176c4c089830d3a16341f088b5119a29bc7ed85ae919b3ae436288cd09b625ea466c51d130e25cc4c285db130617744c0858d0b5e3ae4362851d130e25cc4c285db13060f842ee89810b1a256c82c894b05f222d434e87dd07863f6c2678699021a463c7b288cc9d7314744c38973130a176c4c183e10bba26042c6895b0d3a1f7475c84cf0d32042427e85031cd125ce28e89870cf6260c35185d912e626024bfc465092125ce4b9897b0a3a33a44c349738a3a261c26183bf182e3a044bf451d92e61b5428e897f20b730a47655059a0b20f244c3505992b641644c185d90bb626044c2861320b63a1a82cc95b20b242ce26183e10a2213e283bc247063d314629f84af0dbe314282dc3bf20b32adc4bd504f83be140269ac53d1a69412634b84faa07f265428389a4a06b142c284898aa02f) (q (ReplayFast.packedGroup 6 0x31b2377c23b18e61e9c62f80dd08ce070c6318055037a3b9463581db18ba01bc80786ef0386318c1578c670f4e317c71dc1531c75403e0e1906318c53b9611d8c730f4e317c23380dd0386318c15d906304791e9e11d8c7308ce070c631800f03a6075c6098c5d18d603643d3423b9dca319c11d8e3b9c76304a772cc790476304c1ea8c5f0386318c0de82af01b60fbc63785bf1de61e8211dcc790386318c8228ee501aa317c0ea8c5b03ae31ac807832b0b7e08ec009816e9dcb41140e18c63037a3b9463785bf0f423aae15d8eab18d547fe15e8bcea10f38dc14250778b2a17f42e7504598ee11cc807cc6f1dcb0fb479f4ddf850a10bc19c8dde9d57075c0ee8c5f0b7b054c62d41c3837a16f462f83d503aa074c0eb8c131be6317463b8c6b00de31a41238c6718c2035c1588031038631cc7c0847307da31ba2dec5bd1d551d46362867c8b7b06f40a98f3f01aa316c63481dd03b2091c6358c5d18ee318463382b100de00c427b8c6f08e63e022dbc0db01ae0e0e62f83d518250b8e15982e2864f03640e1c4691f01018e63a8f3f182606f406280c307aa317c0aa8c5b18d20764125824d18ba318c63c8c6718c201bc02a82bb040e0dbc06d81c31dd6018c7728f6b0e621d442da85bd0b6e0c9c632877b0f56195c32f85d7062e1954861868b045e17946388383007e110420940bf83aa317c634815f1826076462e806f18ee06f423b8c79049609346318c6718c216ec05f4fb58ece1dca79fcc751be6057c0ea8c5e9d6b11dc63b4eab8472304a72dcc671c87091c63442e38cb60b8a37bc05f019236a416782c518ca318c6338071041a1bdc06b8c23208937d615e84630c61305606c8f8092ff1d043cbc03118c11d760778eaa8bbf31b41bd85de8ea709246fa8c6687ab003c11cc24b18d1003e1ea8c75001e0fc4637400f87aa31d463b83f718da1e5c6318c7901d201642df837b08e60f643ba8f191dde1e147918c65059a003c62d81d51d563ad42408c7318e238ec63380df0cbe25fa007cc6318f216fc1ea8c7507ee31b41bd8c7708e60f643ba8eef1e4631943b98ea30f2e003c1958c6918d609340eb8c61182a319a007c239001e3c821eac79718c631e407480591e7e31b43a98c7308fa1d74637837b07aa31947fb82cd18d63aac63b8c5b08e60cac11d43d598c631e43ae8c6f0b7e3cfc63683d51e451d763a983ef18e51d4e79f879718c631e407480591cb631bc2418e4318ca1d4c0648eab03ae074c62d8c6b18ba0cac3ae47538f2e318c63c82c718ce037c32f820d056a31b46308fb5007e0a246c0875304591e5e3cb8f3f87ee31d463c83f507d631cc72d8c6e8f2f31e46318c7b0f2e31e432d8e548f2f31847da87969e0f0df47e34e43890603a402c8ff7059a31ac0648eab0576074c62d8c5d06563c1c38e8eef210e318260ac2cd01d201647218c7320ee032237bc5bf0b7631bc8078c7a847b0734029832b0dee3c7438c8f37001e08f237bc00900163cfa378c2ab05860b146318c6b041a0cac11e871b1e0d110e03885cb18de015c63c80cb017602dc05c8443182603b40748fbd18e6317c63384670cbe0ab41448c151dc5110e10485cb18de31e42da80cb017600c403287410dea1bdc37e8c711e7647fc378875718ce0ab41448d83045a0b842f28fb50cbe0e146398443085147fe0798c7323fe119c2358c6f0b9631ea8ffc0f318e600c42da91ff196631ba8ffc0ef18be032c02880710b9631ec15c8c150f3147f62348c76a3f7052c62d4495839e072c0e28c5b18ba125462f472b8eda1cac3878c6f0b6a0f5a7bfc4691efd47e66398ddd01da0fb462f8c1302be31d28e9c5e5050942062dd8c789f7b01647de41c383860ac43cc4fab855e0ad46338fab18c941de10382af08ce037c2408c7718e201cc83b8c5f038a418c822507780e6119c02b8f911e323c740e781cb18b6125462e50638b7e31e27ebc0e91bba304c7dcc0311d193bce2398c769d1b03640324e5b81d2016423380571de600341c08c711f72396c2408fd70b7e318c16880c9037a075c63b8c6b0ab23a3472a4fd788ce0f5a7dccc7b193e3952779c46707a2396e78c878508ce31dc2ac8e331cab319c71dc24d18d138ce06f8fd69beb327c63c4d8185120b823e4c47507ad177e2dc8fb51b021f242ef45e98b7217a47194d6980e24202670cc651afa317266dc3d9196b004c7dc462f8cb616ec157820500e201bc0058c6518ba384c7e8834b05960a1c3a182810ec617943174205855e015477587151dc60814106878d050e31943178d751d6e17941a38b58979f16ec65a8bce984733346118c6a999b074463b4c23984631dc0e790a518b532d6000800b1de5327e32e82b30b72119c1eb87750f1a18c239ecc1518be1cf4612c1071847317460ec1cb18ed30560e28c76931b02140dd4193a00a075c87581930a2a12bc13548d1877a01a42014193a00a07740c9851d898646320c9c3db090640140ed86371c5a0dac36b87df042a084c0c986a10d32347425c84cb20ee2c543ef82150426006480281db03ba075c05b8c83232a47e404b851d0806092c18f451d8b96188424283ef0a3a044c6118e01184a305460e451d8a3a23444c689ab1e2a2672468cc9f11a21df459791af16b91df628491d28a3b147464f877d18ff142465d91d08efb) (ReplayFast.packedGroup 6 0x2ac63181e907b231941068463020e317403780a1082a31bc2418c7718f6072c8408eea882b02ac63181e907b231942318055020e317403780a1082a31ec2408c7718e2072c7cc441588c6041c62e80a10b8230746b441e98156041c08583830b9231cc23c853503d2304c06b80d518ce317c24e8ca883d331741c18c7308f231c463b852108f631ec1ea81b30ba60f5462f8c63070631cc23d8c6f0b8224940f4849d167d0f6639e84630156318c02a810718ba01bc05087130e2a3c7438b8f011dde3c643bf849718f6105423f8c6f0b8232d423183d8882b041c62e806f0142118c0558c6300aa1c4c780844318d603dc0118c71082a0a1419c8ca718ed1056638846300de028402a87170efe179420a852118ed1056231841507020df46378c6d08f631dc63983eb07d21d0c609449788c603dc0118483090231bc63b8c710a42329c1c08740888702ac6318055020e31740378109014203dc01183570392125c2e487671e02110c231848309021c5c6378c7718e21dfc2908ca707020cec2f484148887125c2e4810718ba02ac63180250212042c4b987671e020d5c07b8023170231dc4f48c71194e0cec6328bbd088527a662e89e9197310bc214853b0a5d27a602a85e50bfa27a46324973970231dc2378c710f531d8c34c4767892e17240838c5d039202ac631805500de028400e800f0e26118c064875398ee11a423991f918dd172600e800f01960e0c064847d18e5125e0838c5d0156318c00e800f18f6125c0658383019231cc23d847918de31dc63885210b9117a62f2844318c917267178fb50f51125e63d810718ba07240558c6300aa01bc0508eb50e263c743b38f19092e31bc2e0897307b1125e0838c5d0392007400784f718ee31d43d48cb90a3e14846398c71092e3a2a221c351050902ae085810900462e0412280ab18de0ad62e4869881572e040858109004609140558c7b0b6a041c62e80a108860ad423a80f700460e0c639847918e231dc63c83810a420f642f4876f18ca1c843bd8ca70e83105419c91d2856b08e415a8c1288872e040858109004609140558c7b003a003c064844318261d4c0768c728887007400780c90196042c0848023048a041c62e80a1056b2e040558c7b08ea16d4037873d1e3502860118b81055602842218c7b048a0ad462d8109021602aa15ac2ab003a003c15a844318f6008c05082450c9203242da874118de02c40358c1302a60f5c62f87770dfe37d67eb8c60989b31cc6ee80ed0f4f317c0a98c128e8302842e3844318f5171e01187de8887110c05042b581420ad463d84438566396a15ac0a10556008c122865101420aac00e8023001e032415a828518ca0ab463385c7088631822e3c2f30ca90ad6155801d0142009400b80231702457c26782450157171c34c40a18556009400b801d0046003c63182bd05760abc15a8c7b18d6319c6328df518e602ac6528fbd18be304c3d3915f1d5609fc1788c610caa00c463b855d0142042c2de40a18b6a02c40508b810d32313463787411a1231c421890189d57318c15a8c650f4e009400e8017057a31ec0118b810bf642ba3d3cc63001e0aac15d80ad86da31aa055cc63057a31ec2408c71090631bc1c08c77003a37d463982b518ca0aec63580b1015a02ac05382ab01ee008c326828506720d2c6308c5d040e148465387230e521b9c3ca80310aa2304c2ae87a69beb0af463d800f08fa3eaa5dec5fb0d311e463b385548ec712042fc8e2c8e8701442348383001e31d46f9815f214a31a462f8c5d1e8201bc01280f71b7602e4077836d18ce0ce465c87910ece1c8438990f7194e0acc6328c71197e31ea377c1c51efd153e2dd82bd1fa21d0c3b18df487a711ac23a8c730f4631ba11dc5b50b960f4c63741c38f2a1ddc63681c31f8231ba0e1c55f070631dc23481c5091e10c40e18e8a83b30e0c2428c71086e119424741c38a3e153a05fc2c71e89018e632807105123b8a007c23b18e647f40078c5f177a304c0318c6b03ba316c05f8c6f02aa0fc463a4063847631cc1c186ef017e31bc0e18c5b09ee018c63a41c38386318c11d8c73070607640de82bb1f9108f60aa8c7483b308ec63983830386318c03780a718ba07640ed8c5b047a31aa5dec00f18be2ef40378c5d03b216f25dec23b18e60e0c37781c318c606f47558fa2801f08ec63983830dde070c63181bd001e074c0eb8c1318ba3e94635438381b203741c147a787aa317a377c5b5017e31bc11d8c730386318c3d38c1307aa317c1f583f118f231b463a85bb0abe31ec37780bf18de08ec63981c318c601540de8bbd1dca1c4c3cc87670f02123c2188e8b0a3e153c63b4ee5817e31bc1c581c318c60aec15a8c6b18ca076c65f4bbd847631cc638843706fa123c3c287691f8e31823d3c7a703863aac63147a78b6a3cfc05f8c6f0386318c0de83e918f231b48ff803318f63e04377c07100e601bc6328c7118ba430c0ed9004817f08ec63986ef18b6075462f80dd08ce076462e806f037a070c631805503ba31ac15d87990f0231dc2ae80bf1826123c21887130ece03142a8851f0a4231c47c09037006631b205fc23b18e6119c3778c5b03b2317403781bd0386318c02a81d518be03740ee8c6b05761c4c3b38f1d1e3231dc3d38cb918e9018e03180bf18f51e9e1fb8c79177a))) (q (ReplayFast.packedGroup 6 0xc403286ff02163e043bb85b520e1007600e81c718bd00760a38c67000a31bc0518c7b0b8207a40558c5b001e007408481c3065602b20f4c0ab18b603dc16082c518ca31ac19584431e41007600e8c5d02ee051c63380ef001e07e2051c14718ce02ac62d81cf003a317405080f7001e0b1c2e480a30e32071c1958c5f18d603bc1b6817703f1028e00e8c5d004a008c038807318ca028c63841c7828e319c0558e3b18b505c62fe8f84828f16dc084c0ab18b6073c0028c6f0142418c3d040a3890217f41428183085d007605181e918f602ac62d801d001e0b1c2e483d903d231ec0558c5b038e01bc0028c6f00a6028423184810e2e31c43bb8f8a814707a463d80ab18b6071c037800518de014c0508c670b6e05c438b8777014612047c58c708147319c2db80ab18b6071c050806f00a605c438b87951ed63c940518c63028e0cac635810918ee0cec63280a318c608340558c5b038e0284012800f0aaa147c2908c71085e179480f433b8156316c0f48c7b18ce31dc2db81c7014201bc02981710e2e1e5401285550a3e148463882b58bfa10ba0b8c0051de631ba0a3c00518de3bcc63385b7028d04262db81e918f6028c63180ab18b6071c0028c6f014203dc01280c705a60b346358c6506560cec084814702e211b428f8c710c9e10ba0f4c0a318c602ac62d81c7000a31bc05085c108ea0f4c20a8c670b6e0ad419581e918d510561e9800518de028c63185c10156316c16086f118c90f4e0028c6f0146318c2e080ab18b603dc00e800f07a6032c1c181c3019231cc195847918d631dc6388dd50f490f4e0028c6f08ea028c63185c10156316c0e3806f00a6028438a87171dde1ddc66d42b5800a31bc23a80ab18b6071c050806f0146318c2e08ee68387001463780ab18b603dc00e800f01960e0c0648c7308f231dc3868c708147008c05181c30b6e319c11cc2c30489070e05181c30156316c0e3806f000a31bc050823918f631a41258c79182616e478d42398146008c56741c3800a31bc0118475159e31ea0a3c0ab18b601bc0e380f701421c62051c163000a31bc0558c5b003a003c05182d1028e118c2338c4d0191051e055800502c6028c16885c90b6a02ac62d81c700de001463780a118d2092c78d8c128147215c2e68693022100160558c5b00a602845c080a30b6a070c0028c630b9631ec63c814718ba01bc0e382390e2a1e347218c670cb618c211cc0a3000a318c121801d001e032c1c180c908f631ca0a3c10d021e0ad2002c0050156316c0a28025003a005c0558c5b000a0cac63580a1014616d40e181e9001e051c633836d22be1e8c63983831ad231946be8d0e828f028c11c85c50142070c2da80ab18b600141958c6b03d2009400b801d0046003c5c08146847316dc0e180ab18b600141958c6b18f618bc63c41e9858a0b2c6338c650b6e35a20ecc23918c5070e05180050156316c0128017003a008c0078b811d6a31ec3ef85c518c60cac63582d3028f42bc1b640a3814631cc1f78c1307da02ac6f940a398ee0e0c26780ab18b6073c23480a318260fc427d40a3899e00140558c5b0142003c6f9815307d231a462f8c6d0066042c631832b014631ac63d8f811b5a0b4c038836d02220d2c632410b81421c3c63280711f01028e62d823d03d2304a002c0ab18b6028407b800508c611fc23d8c7718e231cc0e7807307061c62002c0ab028e3a8c37d81c31826001463180a318ce37cc1f486b918d9028e007841505860f4c08540058386304c0a38ea30df61c7477780a10b8e001463380a30829070e0a3871f0f120f541f783eb07e2317c6398c6d18ea157c0e181d8800b028400280648b8f19b4002c0050469051e0558c5b028e125e0e78c76828f02ac62d80f7028d08f61ea83f1047a317a20ac0ab18b6014c05080f7082a0b141608c6b18ca07340388f091e3a0e0c63983ed07de37cc60944438e36394a20ac0ab18b6007400783d981923ef407787a685c7054c62f42059c86318a085c5c718f504263918f37041a0cac11a40ab814203dc0128b81020e04240858c5d00de02ac612820518f60b1c16982cd05a2319c6358c6518c616dc19d805518ee1ea46388ca708de3bea102c0ab040a319c16284be840b0b8c637820518c60f646098051020e317405582cf18d60b2463285b7017203dc0078eb5198e13dc0c78c7502be1052171c20518c60f646098051020e317405582cf18d60b2463285b7184a02e403780a101ee003c23a8715198e1d5c0c782e306de10560fc8c5e85c716dc1718c7887b3041c62e80ab040a318c1678c6b0592319419d8c6b07aa317c1b785b71b0e3182102cc25020e31740378c7708ee42042db906d18c107a68ff8c788157041c62e8c1d003a003c0f480c9082a317c6ee83d918f61d74633865d08d6032c2218c6b0156318c0838c5d00de125c102441587b231ec75a810718ba06fc24b841518e20f6463d801d001e07a406480cb0156318c02a806f014203dc01280230e261c54780878d1ad218cc63285e51bbd125e1ec8c7b01564204631441587b231ec238801d001e07a406480cb0156318c02a810718ba01bc0508c77039610521ecc01d001e07a406480cb0156318c02a810718ba01bc0858109014200945c0869918ee072c1ec8c7108de105629087910e250f662fc8cb883d3) (q (ReplayFast.packedGroup 6 0x6409b45b78db63eda2aac6510d95154e1dd90b6831714b40c5454f8032008c09c454d825e04a44b044f59236047c08e89f489cf038c04c44979fba1b3a24ac46f1bb112360db8047036911ee12f916c88eb041488744538202061a221c0471ac510560718411808e02520e6c6c5039a348c19143e58c0e0a9c240903a87b3182c30882f48507009c13e8283059a428a1ebc61104ea0a9a1eac4890cc10f4e30b8e24878f04bc00643c58dae0bac8e343b78fce22021c1c63b0c710cee56a832285c716bc16fc69506450b261e39094857b1634627428b8b2e1532130c6a504c20a2c52f42af8c3a0aa2145cf4f07c2145427f84f903ba133c0a542618d461a94531423d804a006c09b423b8476047c09188e68477247c08e89f8846b26cc4d28489130d084628491d0815f02bc65b8ca1051232c2106c1d3201508166238205199e0574613420582ae054460f41e99436176c51041d989860f120e6c3b70796139c56441c1861604a419141478c2209d4303410b883e4092084c60f0c3a007a076c61d152502c61698d8e800f11a406984350a4205b43948f010efe1c1c208800700f502be0578deb051a3682057c28f0516366a056c1db1b3d018e163848c802313d476d400f811a3672004c4190c1e15ea002c0ad18b603b460982e3000a00440778c67055a31941598c7b055e318c05880090e561bd2004cdf5002100160088753000a318c00480ad18b6004406580b901da304c028800f02a631a462f8ddd01de31841b68c671846003419b8fcf18f23f5c32f86f50e56018a006c307064500166308207015e1bd477f82350012004406580ed18260144002800d0f3102be63080ed182600c4057400d80e201bc6704009815a316c00880ed1826002463380ef05c500260768c130f2e02b462d8c6b039a03b460980510022032c00487990dea0422004cc61001202b462d8c6b001a318c19590b90e7e3a8c416400d8022042c62f8ddd01e203b4609807118ca003400082d5015a316c065870f0b6a055c63c865f00ca1bd437e876d0f1608ec2f086771cd220ba085c0ed182602b42de410981da304c057c10b002102ae2ae855280230044055849718b502ae0578c6f01da304c27b8108802307646328147015e31bc02f80ab0022318c15780ed182616dc028800f03823c740398c7108fe03241668c7b07c200446319081068507660a380ab0022318c15780ed182616dc02880711e3a07060768c13038231cc79a81c718da02bc63783e90211071e0198e8c8383051c0578c6f00be02ac0088c63055e03b460985b700a2003c23d81c101920b346328071038e3c7479a86b907ce31b20e3c1c1015e31bc02f847b001e03241698ccd18d5070663d81470156004463182af01da304c2db81c118d631e46668bce838302bc637847b028e03b4609800f0dee31e20a3c0ed182602b46f980af18de31dc23483ed18e502be0a380af03810016002800f028a47ea0a3c0ed182602ac2db801118c60abc0a341c18156004463182af01da304c2db81c10b6a3bcc37141c18156004463180ed182631e42df83431cde31da0a3d0630dc5004600882d118f602ac1648c65059e31ac15585b701da304c630807100a200c4144820900ca1bd437e8f3b0eae360c7b381c105be0d74312879880230174007801118e63c2c63881c7028e31ba0e3c01118e601740078fc4828f31dc0088c7300ba31e405580ed1826003c064847d18f616e415984951d25004602e80ab05aa003c63c80c9038e00446378c9f028e09120e3cc79038e0f9463741c78b6a118c0768c130156197c0078c9f18f6120463b8c711f1a3c643c28e331836155c1008c5e83830ab46c040ab98ce02ac63c40bf8e6e1bf2055c2050156003c2dd85bf18f631bc1638886815703b460980bf00b6017402f80ab18c631bc63082070062019437a876d1dfe3f4405883d6817f08140e08c7b01da304c00782bd038e3e9c63280bf1e463bfc37a81d918de11d437141d981da304c0328033015a31b41f48df2838f0af40768c13001e031c23181c70dc631bc3d18c730cb2153c1038c60838f03b405f41c181da304c007801d058e31cc064838309061204637897f18e103b672a81e918f601640e08c7301da003c0e3847b019231840ec8c790cb60aac2db83d518be16ec1038fd11c263cdc144875518ca1eac1658c6a83d301640e08c7301da003c0e3847b019216dc16a83d518be001416882cd05a6318c6328c6b06de318437c8d8704c20cac8fd41c7838231cc07683d518be01640078c6f038e07a463d847d01920b4416682d318c631946358f231e6e1d543968c6083d331bc0e08c7318f2196c1fa85de838f03b463c8059001e16fc2dc8c6318f60b447a241c183b231e432f83d518be070462d81c70eb21e2460d8c76838f0f5462f80050f563d0463541c1855e16dc63c83d518be070411e8c6f08ce375a0e1c46708a5051e63d848118e231dc1c0807300ae0e0c231821118ca0ab424a8efc8023319c32f85b7090611fc63d8c71048a0844630801118c9042e065806482130014007814b1be502fe60980ab015b0014007814a8157035462f838318e6003c7988df28147184415440a1838a389a00ec0f3017d00160028c6f1de631dc00e8c630156316c0e7800518de02847218c6718d216dc1258c1318c2) (ReplayFast.packedGroup 6 0xabc4058d66996b1d845e44cb18dee17844094ca78f6214d242dc4cb10b5328608e8f5290cf0e7443390b0993f0a147c282cb0d9932360488a3d037210148a24c7b82c6096c7a849d78c3a275a63cd1570cc5310643386ae8b6f15044ee41698c42185c2db416782ce05a477b4c379ff23e22336d1230f2a3a2c3364c2f83ba125a613c64722aa288260ac39d21c912b613a84ad028d264634b8990979f376c07282f495db14dc37c47a78dae1e9a4a9c6990ec300c43b046f980621be47be48a78c8e229a45ec60b179d227e32386ca90bf1844363485b82ea125a16ec2710a92024442d838707220b7242dc0311b3a00a41a58dee906700c486f8c5304e2134a414c5950c8e310430148039bd206ea3d9c1d3034207e231cc3b30c711c4620a81ab026e04ec0828edc83130d2c0c44265806e0a3410480791eba0992338c031025e2bb2337c6df213514661bd889e89df1854613435f89de0c8a0a2cd39003d02f634f853f065902d60998f1680bf14e468b405d8dbe1c5202dc6550d95016628f84268063016442d80311bce140c734882880b300c44018de6809f01cc0378d0c8063379c42d80310a3222f2018c0311bce19c40f7804e8063379c018804f8a2a19ba018cde70a06159405e80b50aae08043388de700be017402d8059009e14643d980311ae63444617846701b220cc0a2871106be0dca018cde70a3202f405a8557040219c402f805b00623454419832b06e500c66f385190f6602f405a85570402016423385bf106608cc42f8d6f186e00c460a485f9bce146441980bd016a080402d81451a3513be34b84ee90b7420c845485586b2365c73048518c4607a2424d10d04a50abe04882ae908b185c72b47f58a7e15ca338c7f50cde19c463d885b20aa215402f80591d9e217c35183ff197621441df8c788feb19c463d885b00b212bc4a946718a061454288866f108a31ec42d90eb10be19c442490691d4a0e5c3fa8c8d20aa21542ec88511937184c7434c8d98f6216c87586b310bd321e3118660990b0efc2e54c7b9b5e217c64285db18f62152642d0931bcd31ee02f805d0bba411c4284c7999f6211263bc53f19b931d613d835498e7012c83746918c2209d466883530d221a5436386c9179131c63008607059a4102619c2cb0ec5253e3118c330cc125364a78505129931be36086bb0ce531b67ad82a298d71aec361857298d301b40398c8c814315740504c678c2e325a632c53f09e1318e1ce844087bb0f7442b4c6189b200f41d44c5f8d32134e26984d1005131765438af106b22ad262dc359120d315e235865d09251be636c86f8989f051c2408bc8989b18442ce82730c05311e13a8fea9137120444d446580de3e3a050c46501ba02847e54c4583b60d248f54c33886617aa613c69f1b69309602c804322a5011602283cc9847132c27d4c1f935e26cc2eb89aa983b06cc0dd853d19a5304e03882ad1e3911b62368fa91f212f3e36b8ed69703186c2d98ea91fb5256e13a895a967f1a5c45d4acf8122187486a423d8ece10a411e8c8495270e5c8a34a5f8a36305c27884c9899204da40dc409103528ce2838eae944f01d41504a23880a2886323857a9437075c3674a158afe2832398c6e10e6208b2506c3971d71280e1dd85ca93ef120421349e9880a18124eec6cf1936075c24b49c586b239624bfc56b054125ce19b8cd492a7017c20049259d16356c27e48eb936a23ac0928a269237130c6af46f98d9e385437c8c9a91cb473408f811d13f5027e04f8f28910f0d6471f488185f63dd20c2d1eb1d7e0612437cb670a0e2cea416c4cb09420d961b284fa85770aec15b8db88fdf2d9c6e989468f97406429647ab86ca128204fc09f1d8d1ea60b1852e8f4f18dc36547638d221a5c84345338d2a1a5c71b8f5b1f0a173a0c5c18b0a6519b62ca866c8df303c437c47198bc21c621c9c3930ec51e9634f91648e7f008c39f446d88da41aa3d0c61d21d909862ab826080c703cc03147978a8a21ba3cac59521f91e468df9130819b00b4066478d88f234da3c5c1911ec11dfe3058ed48eef144468247718db215523b3c5390f9510560d58414889f01b464340e781ce113a3acc69f1b311d4e2a18c328e87015c6df47418716434222dd0a508b51cfe00b8cc48e7b07dc6dd425d8dae0972253c61b1bf9020e04184a68e5b04dc09d804b1a7507460e88f268e571b7c6224729803201a4317825283d336bc51181e90fde283238fc2d70c56198a38ec53921521ec43e5471b8c2e386a38ccc39003d1c5e309919a8e2b1a747bc470d9db6094a383c11321991bf61f0910483d31b640f446fb87c2130c27c46f78c3a1b1a28bc69d20bd07a637b81e90a2d1be623e80b08def417451181e993ba1b3c37b8357138a288435286af1bf617740f489531a7e285228bc51714451bde28a90eb0dbe12bc2b985371406150c472853f13ee40cc51146f58dbe15047f346f18c5e1c3c1a746e3824a066236dca33084605d406446b980ee0a5a336c6470af6182430883668c77114472b46398a8a13a2319c0ef040118c613d821a82a735c46908153187918be16782448bf3079476945e98b023e222f0c60f1cfd177e24486668b97183480645c98996315a2e3c46709210e9601c83a51e1e01ea2e2d1430b51170608586930ee116f611e859f1d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c66cc80b389620f847a78f7d0a2a02cc27f4d9998da36642ee877c9baf29ac52a89c1112a23d26ccc2cf18da1aac3358d991bae283c28289f89baf140c17c8d250b461a2c25c89369b3319042828a7098db31b4647c5dd0d621a945358a391b3223d2636c2cf0d621a9432089c714e22da644a88fa909b31b48e18e8d0bb219aa406c3bf209519ae6eb8b5a88f30be4517423d8a721d9c23c823c8c83296c2ee8a5489670f041d78ac8893f127c25984c316d118ee2888d008a670efc8cc43d38dae473a167c2cf07a6185c1778df287a7127c25984af07a62134167880d0c2e0bbc58a82a90e1e094c29986d7078a395c3b18c8e8a670fbc1fc863b1ac633821e9c2cf0a663cf440683d3162a19047ad8285004612f61f084bc8c7743143ea817304f20322299c84d059e3cf430b82ef05522c5435085bd1eb614cc1f785d3064619ac31d4f3d859e20344268b1507a61a84183800d04e215346ea41118d261a540888f3183ba1b3a6f9c6d70cf90e1e1c384f8909b0b3c17786170d5219ec4264c6d9e361764504850513e52ae635286a314e9213687f870f05450f4e04583d2901b0b3c33d86d7239e1c3617786170e1a2c5238bc56b04a51c36387880c8b7b31b4129417d86d6009400b8d171a1e09b40be80c8859f40bc79885bd059e12cc179806b0a8e1a7c28884c3207237cc1d7870d15710b3e79886a90986401479e8b69066e0bac16782508b7b3cc436b8d2b0b7a184c426871704ba0f143498b698a223cdc80245bda05e3cc462181fd0b7a12cc179806b01ea14445b445bd9e6216f479ec5110986401479b83690c8a0bac6f784c30a221a7c81c84db075e336427c8edb07d6094c80184fa8b7b1aa481785bd05e601ac19b82588b7b3cc433d8511098640142de86c5078a3cde81184fa8b7b1a7c28884c309b61d442de4f319e6e1b5c38b8f370c260edc12e83c5099e19ec36b80c9200a05241ab84fb0a02140c1f68d2d05aa3cc279dc4fb07d2140279bc4b50cf60844794867b04221b5c64182d5200a0d5c79844b5895e40bc7be85151e9e12d4058826a9e531ac434086a50d4645f47948a489e630dc48bf86b09e5b1a948974f299ef629d2793c50914a5084610885d90ef93c8e2848ac69e43142c5ab4f1ba25a27d2787ca6d0a0a295a785cc4503b605041904f0986420f041d78ad49dff389426589e5219d39be34b84f8916b0c7c192812f15a9215e1f088b50516215c33883229ac7077427f41d188ee07426aac3091ac523e625283b911f235547374b699f622da277ed13711b13bee77685ef04be28aa5c4c07717111f2e29b87ca9de739a453f4eef9cd229d2746cb331d1a2d7a775c3c504893b9e4b48a4d1ada23ea772cc451e9d3b5e73489c71dab478c47d4b89823e001220bc125082e2e22767d07b072e46226dfc6df1b7d26064b085ce88fb11f413547cb8d261f2c7be41bb9302392c0dd480d901a094a1dac3b51e593ae632684269d6b29bc09c4eb18422176c749471785e61c5a756d0190d9530b630c8c2c9d570efc7554c4998920762755c51b12cd3a8e0918f149d2714242858b249d1b225449f4e6f9d5a0fea736c1051bc9259e2d785b30d26259a733c5af05c616442c98cd89cb714541d84e5999b22b22485c1e5121530b62d983b51859395675e8a6e96d33f5472584029127224c7bd4b05960a2da2729c2ef1955390e1d78ab89c77058c7144e2f8a6e1b1a713c4c30a0116f62de90589c4b132c0ba4e139e7a18126feccdb0d3137d628884ec9bcf0f046f384029be70f04201804309e1379e02184ec9bc3127c25980c899b304d46f34c1d802e022c60e47519bc213aa25ac6df217e12d43a88cd89bdf1b1435f867498cf0bbc6334deb8d6237a608f90009bcf04b40144ddf8ca619440644ddd84e234526edcf95161126766fd899c9bb3044c26d4dd792722cb444a8a169bab11d434c49678d8a13a2266c4cd12cd374e08081389b7f18547ce491b8a1e246a5d8c547176136ee04891e69b6b185483a4dad8d7a180a662c5411989192e324864b019111fe324903d08fe15ea0a2c71b0d3e151c0a24da99d76067a6d0cd8121b9367e1cb811322953676285880e9b3714e4416409f8a7e1b6404f4d9983d634cc32f83769b2f0b9c17680c89b1f191c369447d817603140fc445988fa1162236c52108d9200e40181b89b0f2b4c2f986ca9b03334c367498d8192312c4c64d738c8e39ea6b7c6550da535a60ef89849ac7153c1914d5f8a863852410c0e5013100c6018882098bf00c462f44d38062134a5c0c03117011b6e01886da927b00c449e433b80620cea23ac03108e934e6018901292c300c44b049678062259a2a6c0310a99073601881cc870700c41c1400f8062003a69bc0311e150076018801c816300c4058482b806220aa691c031215d346e0189008897b00c425e4d17806245da62ac03118a90ede01883b69a2b00c46ce475980621d62579c03115e52ae60188ab895ab00c456a429580620a52564c03115913446018915e9a1f00c48b34c2d806230b2686c0311fb534160188ff699c300c46d44ca580623292178c03105e11e1e0188786989700c4625475380621d4a064c031019133760188e6c805300c40144cdb8062399a66ac1e51d6133362cd919c998b187472b4cb7901e2162405cf390226) (ReplayFast.packedGroup 6 0x1ed408387591506375c53c858310ae1f1c31085ed04b6275c541801f12d2097c51740b38a8602ca329c7710db23df43298d388f8f0b3c53c889314991ed616787b514b61d6635287588f6b1d341678e930f6a46948b547b588fa1ac419186811f591d66167874d1d261ac23a6c1070b5f150c16780b381661f8a23ec69506120c2c68685ae867b145437c41d98a2a11f2083c1d9008a0b3c2d1833d020d11f645780b308f9041e02281d90b460b3c74981072155168e1df8e66820f0b3c7498e69020e296a1c3cd551baa0c8a0ecc3871a56076227acae50bb22ba21c3c1d9059e0e1c24ed0b31bad0e1e16786a5070e3a042604387a166076616781d9067b033c19e83870a12335448f443b8a12296a19ec2cf19d22b2a0ecc2cf1d26076485582cf1cd2041e6f4810683b319047418b24820f3a045384045808a0b3c0ec810723663aac19e85db13862adc4fa433d808a0b3c0ec810723663aac09d86a913f208ec2848515066e33d20ecc1d9020e0cf4022843b0bba127485989f2893b2adc4e0443ba16601141678107019e33a44fc43a98752176c87a4045808a34ac083439b84e2086a022c0450736176c8d28a5709ea3ce21cdc2cf093a0b3c08380cf19d10116022810703b20cf619e9078808b10ec2ee87bd0b46041c0ec8503073601142a087e28b47228416784b19cd2190224eca5b04763ce221dc43b020e15040ec87e2887710ec08381d900890e1e1678858808b396c28a83e1070e011221dc107059e033c0ec86b10a060e6a083c43b020e176c258849d23ca10ec08385dd0e9a282221dc49d020e176c2d1875918860efc21d8b6911ed10ee1df904b087634ec28191e28eb3168c08385dd0bb629d47908e688b47168c8f2849c8b47168c28186fb0939168e08385dd23c639e224ec1070bb6168c24e89c30d4a3c6c358449d820e168c2ee849d1b0a1d6224ec1070b461ed424e911a8f6b168c3b5c50b0ed51d664f9911714111bae3528eb10d61168e2d18e690a1614247a689168b47168c335c50b1e4d168e8f18efd11e108f63be8e68820f041c40683bf16d208f41678a710a161f1a11ec10723ca203210ec56b1c11041e167823d020e0872260cb5b0bb22d7a10ec2cf1bae39a410e85d90763142c5af421d859e142c5ad4107843a310c10e84c10cd60b3c734850305f21a9479c8d250b461a2c083850b1261041e08984b909da0ebc0ec8de70d520f843ac83b109fa041c2b58e97066e3222335c2cf14e2142c1678ed489830b3c53c8f4d12710876167821d13f2283c28284c0843b0b3c3358b730439105e82784a0843b0b3c7348a5b11f6105c2d287cc83b30764695821c875324fc2ec893883b31bac0ec83a90bb612c65058e8313850ea6167823d938e3a0c50741d98dd60874258823d0a061aac0ec85db07520efc6248d3b08772da447b8a6d1492259453e87b514c50ea62ed85dd059e1aa453a8b57126a269c4aa8f391612044c88c8d1f1609076611e8503043a12c424282cf08760efc69d81d916d225a447d8a4d15060ea4533443b8dd608742428c43087508f6375821d096221342ed887918860efc5b488f714da29244b28a7d2232102411e8a6290f317742ed8eee909b1bac3e3c2cf10f23bca3dac40922311bae37585030df60872375c21d23ca323c2428d9889830b3c8b5421d843a128c35484c10dd62dcc2ed85dd0aa625ea375c4a31b0a2132260c21d09821bac2ed85dd1cd2154c53a46eb859e3bcc73485d90aa629e2260c21d09463614636421d859e02cc10e43a980ee414a10ec21d0bb612c41d481e909823c6c4a686eb11ba141446f46eb8dd61dae28489f08dd7140c28289e322323d7c20489ee89830ea488d83a9043a127673489bf1372079c7ca43a987521274260850b122d13067a6850b14a512761d4849d1cd223c224ec4851cd2294c6998a34875308742ed84850752140c282849d11e62444497892d05f23d7c18b892309b2461224ec505024a3ce479343a9843a1ed41d485db1cd23b3c47b43a994260876167821d0167127405988ae802b00543b583a8843b0b3c10e8b2b138d087616787c70962121464c8e4d13d61a9473482f91d1a252c8dd82f9171e472c57c8993166e220c03b821d1ada3f4c21e837d081213043754e4d890a41ec1cb8ee71c733a4c7344dd794f2176453f47c789620b3c24287c699333264878891e9933349420bca7114b6141420b4b699cd2140c4b34b2b93f2393450749eb94e22da452d49559cd2140c59547c799321f1c4aa89eb142e38e44fc47c785f234946eb82250b4a23543e38992993329e44b4864111f632645264b2b965641ca71ccc9911cd375e5968f6512712dce1678e9294271774509471d87c21c72509ce691bad20361678e93059e3b5a38ed04f1fd912c62588d2b0962310c258880d0962121471c843b0bb617745098b57126a29d45718f391d92044c1ab8e5709b510ee16786a91612366428184c30e3a3cf42ec899716e629fc5a78d250812169421d4f3d96b6285c572893914f23b2405483571caf1afc3674e398962395c71c8c8e8eb31d6401482412191395e25884851b3238e628186fa9b330b3c35886a5147e29c469988fa909b366442644b18962412c88383e707e638e2258c2cf096221346f9c49d115f3d3c4578f7c909b0b3c354884d18d9)) (q (ReplayFast.packedGroup 6 0x364e8ca869506412cb65968320933b2b6c4ce8b5a9b0f0fdc11c4d6d83be3b0269dcaad04be26aa699c59f1a3934366868a8e831b0c2c4018c7f231e025c05b818c9a1b2afc5278987210a2c42683d1910036009401390a30c16166c3008a47084a341c18f82ef04de0f7412282509a0f025c13e8da5018637bc58d4cffa00e2dd2504c697141131e62eb8c789637063458d4283916a166c1418b7299fb0b1c17a4cf5884a0e5265cc64114b932c65938b3b09122bea64cd1d70545323e8de8b3a965b0c2411cc259047209524edc5370ff524e65a58b2d206624e2222c52f0a6a1b1422289db197132361ed850083cf079c0f28ae099132a3c57f85f9157d31fe1838ad505063122636c0c3016e0bd2634c1df1eda0d4262bcad50d31312e3f48b5c98931a545b98ad493eb1a8428889f512463332619c4bb1f2d174e32585d28dbb1a5c36e4b838f1a0ff25b9c41d20492da65b48b668c13166c3044ab7956e2c425b4cb2716062d7460a8b6096832cd42838b60967f31fc3be4b378846121a595c941166a3abc5a84b0596262dc45bb85e916752b265898ac916e22be61ce8b3a95e717742ed8b291eaa2d1a572c94716762d545198b6695932cec8348b54956f2ce45ba8c1516dd2a0e34b8f5694fb0a841548611210d165e1c784fc8b170f8c2cb87a50612162a53bc6a1025204bc18e8a6790561a62532c7b10ecd05fe0bf802508591d0e24e8322899b42b42668028886f119c3a1435f886e33fc67e41cd839a0d7a3eac01f04f61f524facad513e929662a2845e82af372c0ab8d2094af295c2dd85bf1c3d295e6e285b91ba1293634a8602859b0b3413e4a478ec2180a521c04b1d6928ae6c88ca3051a36e2222c4450a5104e6012801b0271284e6768324812b025405c908694131a541ca45978d2a165c2cc89f599b20c824f7c2c70ca927ae82687dd8fba0c924f1c2af13ae0b048434179890e128420d817900511ab680086ac9387142c2848ac290b71ebc42d497b85a21b324b0cec907aa0d5c25f49558a061be243cc53b090d0ae66028eed176e0ae45a043cb9f0a21e4366435f9b2a0d7c1e58ac88f531ea45d1494d811e0ef4026494b88860aa249fc30d04e21bee1aa91f108a5045e19981170a1224fc37d8a3511e2335433546fb822e142c1998503008a34ac35786a30df629b249fc117066624fc090866a927f151c8ef81170666142c6958a6b216640fa406c1e5101924460f28910926b395409c492f8dae36d2422c6d7108924b6288892292571b5c83e49239cde0f6c56a4917a23a2bca0e0c1c1170102d659f80b48e371b5c38d480d901a23b2488c90d03de24c2479c61b1c1e3aa42d983cb1cb1209641281e5213a2b6a46fc6bd1b0d23762a48cb0919f037c62b40ab88d202aa0f9c0dd03e5138e2718e6c8313076c0c448a18a7a341a39fc0250e7d0ed62c883b4912701bc6344879868e30ca1f2c3e50c0521660288d9290af072c80b46db89961b6a055c1c50155001e0e58006909b18448ec41f3838a07ca412c90903de24aa406c1ef11e51f760258cec8487090c173824e8f6b18740448b82881f14ec2074797811e012c86a47598c3a0c9418f83090e9a33b404786fd85521bf4153474d93ae0abc37ec2e70509127634b831d09391bae34b8ee50fb91b867c285d28b5f3e4c1e6c04b0799168e62581b488fb11f418f458d92c237f224ec7970939162e66c832489630f8c737449d861233641648ad4882f0dac1b480c8881f0f8426584168737476c1fe4333808a3d62167cf590cd508f61f083ff07f601ac25b86510df9045e02286b2820f2abc2ec8aaa816709041cd4045808a127411e8045020e045c16785db1d56103c52b85091bd602cc47b4045820e176c11e83330962011452b8a6d1d46270a022c4b1008a045c11e83331b0a162c2d183e11dfe16345328a591d4a07a22d1ca431d4626e22c6c11720ca18841f08333047a12c4022866b1dfe1ac433f85eb08123b3c528458b8cd626fc89b8a52896308f4199866b020e176c08b840f14da154c52491811475103e15e81168667045c199916900890cce2d18117820e08f42ee85db14ea0b3c258811713820ccc89b86408667041c2ee823d0bb629d408b89c11a5629ac7518332822f041c2ee823d059e176c53a8117096242cc3208deb11ea04862a1833c822f08f408385dd14d6176c53a84b1059e0f8485986410b1a16bc47a88570c42045c77f8a60822f1524218823d020e177453b8a6b0bb629d42588825104e390425d90690226048408b8397191a258c00f8efb1456103c12f83a70bda1d942c586e08b5f047c75781e7033238ec530458d94d6291c7ca81ef147112c62848333a166295211ec4b1047a0ccc08385db0bba144473486fb1e4112c6695823d8666041c2ee823d0b5e0ccc73481070bba142448c8cd515890e1e84688ce86671bac73483870962163435291970462142474189f105f20ccc79c458d89620af623e8323057a163434e919704823752258c4b10dd70efc5b444b1859e1bac1c3c387093b16bc02243878b5e168c23e869d093a163415e8386893b0b3c0ec4107859e12c4083849d020e1d3425882cf21663a0c2604107820e45a4258c2cf0f6a1d34749875909611f1e0dc8a4b00611d663a682cf0eb238e45388ea3138d1d66167874d1d26) (q (ReplayFast.packedGroup 6 0x10c11c494b863e0c241928117084304d44fa421d8266045c10e8421060e003449cccd1034a0f5a210c133022e1084422863705de37ba210c21d0266045c3508421063a04bc0948ccd0ec219c434c827320861b6e12390148843087409986a1022e18448f083230d2a0c2c210824d05ce0bb436d80ad8c2202b414c83e50c0e3a2c5c140ad90061afc8108d97015a1b3a210c13306461a5434b86a1022e18448f082a9202a0214045826f0676104406483db0dba140472b8d68882310843268600843b04cc08b8611043a20a420886370dae0bbc4a586789053213402383d68823134c4148411105b2cfc26989c28823134c414821d022604cc08b86110d521a8436c8e2f1efa3d3c327836d016e286c20880a305aa1454135848515e6199c06786ae905308740cc81168c133d0472b87aa8b6f184464c86070c06006c75c421d896604cc191869709a6045c10e82e705da13fc59f8f2889ff1b647a7851520423cda259c4b306461a5c6fa421d8266045c30882a9043a4052099c13309a7431c08b442587b634ca1c3c4d319e904ce21d8133070e1c92099c1330db20e1c2128543157a28e465b84fe884b04cc6958117026626744e185030db216dc0998117133a270c2128609157224e435746098a061a02212c133022e26744e185030d020ec41d4810709ea17742ec8e0f1bad0ec67ac86af0cfe1a8c8be85a7073a2922099c387022e1aa409983b10baa109441486b11d621aba2eac6470b2a209445a85d5004e0e2c3048eb7184d20a608b86a9026610941c383b105063ca21d8c3b1022e191c2ca86a90266173c412c3671051203653c85db14e9170644385c11cc10ec608b86a902660ec2358c6a30d4a3c3a340c82d18461afc798849689eb13d42ee85db15c510961c38abd18861092083d0c1020d109608b86a90266109433683b193860ec451b850b19762b721d8c6810d620ec441283730a160d6453543b1997617741d846b18d5e3d64351850b14d91a0634089dd12dd1a063578f590d4628b2212c117070e1a0445a842515a51a0608b86a90266237a1c3c1170f4e0e1c69586a9070e1a0435881170266203428181170d42130c0cc8cd71a021b1435f9021206e0b7c638419989861a8418e812d033120362818bb11b351a061c385e7022e1aa434081330d620e1c46f880c93bb177408348df8a721444416480d822e19b44e146b198860e1a340cd2b070f0e1c21dc7a7022d0e1e08b86a9070e203436c843b09fe140c7be8f4f13ba125c0eb85431ac609ac1f783e71aaa1f7a27fc681022e1a8427f8f2923c2237c33646818db2045c307854120ea28e427fc6b10d4a1a0447a811f14a910ee65b85030db2045c3548a3b08763d3c576889f092e0d5c0ee84ff1eb20dcc0ad8af294771b6408b85dd0d5e1a8c3528f7d113e188451d8c9312c928e628189dc901b045c54486a9070e20343be81170d621a8c3528aab14e9203651c8a89022e1aa41c386b1101a2aae3238db4951328e456d496f95122aac54f858912dd2b6e08b913f1e5129fe2e4811694731df47498b8b0cd5270e35886a30d4a29d4406c6a30d4a203c53f46818d521a0465c438782660e1c2e1c6371ef90e1e09983870a86255400686a1026624441c38f29025e04a43b083070d42191c4068da4870f0e1c00644ff8a063c8c7be84ff0d4617642c08621079e170a4cec6471ef90e1e099838712a714dc19e49118c1e39ca1c3c3070df6153c09c811302661b643508f7d1e9e408444f863f06d62ef467086f1184a12e465c8503217e094a0ccc13512a504ce3d3819902660e1c45a480d871e1732099c00d060e1a846668199060e24440898133101a06940bd812f02521d840148da50c6209ec1238af3015e33244d14911833204bc09983070d4224444ce8a39138637ea51cce01101d26764888307025e1a844ce89c386ae1f546668d14933b3b2c4ce49118266044c4e1880f15b63c54562480d860e1a841aa827b199a19c21c3c6a1060e33320ccc307101a0d5c1a7827b14720e1c006830706ae0d441a7827b02c61a840898911033236747494199833242aa1c3c307101a0d5c1a8834f04f60e1c006830706ae0d3c13d86a11b3a1774167880e870f28e4412800d0226058c0cc8386947328e451f8e8315bd28e60068a3714720c1c3508d9d999a336251cc9c3101d28de56d8e831471203651b8d9d101a24441b9480d8bba0dcc7ac880c9b3b20941b94a379cb228fc51b8d9d1471396674186a5133a330456f4cb98d661ac426e86a5197139560f781e5126502d61dc80b48b83096c0b185c09c9b079c1e181ef1265390670284e1073a2bfa71dc6fb0432114e5ac827f08a50f0e0f3890e84ff030c13f91f0812b154c350861b0382412c8838ea907861a4c37e80951931387e4d78e1f128138e654b917314b9387e0f2908c86332bbc18c89789c1f221c0b28b4e965326ac6498ae695e72bcc6478f55169e17645a549399272176c6748b2896572d04595497f8d7a0aa2370cf5b0dc11666126897e816716640594dfd9672265454b8a5d210a2b326f4c7ef06e5379e0f288d69bab01dc14947df87fe100c3ef806304a536d62ca8da706ce173a6d2cda50ce112f63388241097936962ca82410c61192e183859519562f2413a82ed23e2192a6ccc93b204e2b9a6caccd90019) (ReplayFast.packedGroup 6 0xc1c04c8199015e431c089874311a239540dd886f039b2d042eb8aec837708d456440af810204847be90c70b5e3ad42a780430a2a1f7a04cc00d009902063498f7d1e9e17ec22d8f76809b1a8404c804d063a04bc094808109962b4c77f86990ec21ec2040c1cd05a602bc19a802b010205ae5738abf159a2b647b18ae08103020435087a70132013436b82d307660c740e6812f02260cd4015816b0d2606ec28184fa837725fc720901c82d71e9c36b86cd0b5e044c34c84b908ea410c125823f02d6140c20183ff1bc2064c365416b89ba25fa040c3350056073416980af05be12cc0f78b68809b0264057816b10b614f45698e251dfe1af436b8d6903761ec41ef838b18460fa4191869515aa01340408bcf01921ca432786d2836b133c75f416b82d61e9c16986d70766026419a802b039a0c8c34b8309061625ec6c081b51c96094c16a900509f60d5c281837115ce2afc5668f8315b106d636b8a59036505ae19a802b039a0b4c05782df096606340b58d0d03de2cac4d28855154d06360f78b6118962d9a0b5c02b066a02bc0e682d305be12cc0f0809906461a54184830b02d6392c0da86bd031a2f3c70441b592f6360412981b50d8a2f3a259c373129a317216fc43715e105ae35086970d2a0c2c53688030d8a1afc63890211b023a2c49290370366286c0b542d381320b4c16f84cb14ed0b7e04c82d3025204bc18e90c714ee245c23a86bd0d9a3604821823f0d9e0db405b8a1b1fe90b4e17183230d2a0c2c2d686bd0d8a216c6d041cd8bce0266057833500561a8404c81cd05be0b4c36b87a7076616442a584b30a9e24d4363897b0086094c33486ca8b23132c24b86cf0a02076c65344b3904239541b9897f1a1a2cac5798c5a85a70cd416f802b015e0b4a0a0c4cb094214b40a081db20321b4a222c9f515c90b7e0e684c305be1b5c3d383b323190b7e19a802b11be02bc25981130dba27d446841cd815e431c0e686d7232a466434985910a660b7c02591511ba611142a542df839a0b7c8ca41cd80560cd405781cd05a70b4c2fcc9f5128e31747648b6685a7243c566811f11a1073635084c3039a0c74096813514cd04460888496815f1a8436c8f4f14b23f7405b81db015e3fd48f040af896a026401583351e9e22bc69586d91fba076c76380b71efa0b4c1ab8cfd1706044c2a787c70dba17e413e8dfb015e175c5754b83904228b44a38af3167522be36c90c7096a22ba11ac23516d12cfe32c85ea83630bbc0d84b2b946229ec4b58a691e062a124bfca5d167226548428a9688230bbc30b8b15117a0f143b1418d86461a5400686bd0d7e180c208818c91e7186c88388f31d0e1a4c0258dd30a5e1afc7568534888716641fe84431c620a821e5c24d0b3215ac4bf83ca96531b6464f859912f6094c173805b8d9e0db4062805a92f70914317897a8e2f1c5c53e4af3823e00143e3807719112b6e1ac8970904325e44878abf17122b322fcc93b15ce2d342fc8aac813320847a180990136094c05c8c80908b2bb457941b1908a185c0d882a8929f2adc2c18adb23ea39044a78afa95e740745974aed965e141c5ae4ae3956e2b7656d88c70c4647d256dd0e519fd2a267068f6d018603146b74a758db23d3c6f9873d1ffd0c665788ae706322baa1d9c6a1076608ac1858ebe8d9b39ec77486cc94db35a47a08e5694b3286c24b4a498db222be4578f4f018a3f7251dca391caa067a51cc90722e623f251bc90f15162b641e18ed29467243c56c8acd14662b82468c8d112f108d62b2908d04691d0e5828a37165628e43a184369473261c4ca8c15135528de36c8a3715ce2bac55f85e9159928de51683570da2188470f8b2919263fc44c3839d132928b66fd8de706e527d672a894c8dbb251c55a86dd15e110de21b8ae6929b0dcc846897106b225aa468c90f157e0f0c80847c792f225c446b85f913351d0e72a908c8dbb17e45aa443795d62afc60a8acc8823006c00c864f0c9a09f421386068767133c115cf410d9d087635382ff1f2d00ae08b913f005504ce0998247014504ce3238c4d0b2a1a84099831d008e317a099c64723160c8c34b8d8f0d9635f435f852e805704cc015831f06121a54192821d022e1844350822b082208e40218c25189233b420e83b305322962208c9f50057087421d802b04571a8409981170c2239cc05fc7b501220abc4eb82e704e602fc338841d075a28f205fc5490f8e425a015c6a10266045c308821d1ce6134c14383130b9210dc6aa86dd05aa09341238411022604e43a1894b0056023c4688485017e3ac43338e92817f25346db8de318b2332c103822b017e03324a6c6a915e5252e014847501fe13ea3a1c5030266134c08b821d086e1b7412686a90b9210440898af30d6510464a684108dbb04cc6aa821d022e184435082a9202a023c3878253082211d474a8eb51d320fc4280443783321d0a208c32306761a5420e83ad2355087609981170c221a8410e8725129622d48f084110c6e341a208c133022e184410e831f0d2a252c45a8411064a04bc35091e1157a044c18486970e4a134c11c806b07b6248c25b8d8714120e1c4fa8d970dba140436981df1dea05c408b85e50d522bcc6ab8d7f1c56387470b8df101ba10da4fac133022e0944387901492970874192831f0612252c4e1ca1312df)))) (q (q (ReplayFast.packedGroup 6 0xc7c18489c3064902be5738aeb0fd22bc2034c04d015e0f4c02686a1028201a42e4853b0682132c250818503b6030c6b740698d4202bc026861d1ce600ac0d8809900d228e408f8e3883631a84057804d0c3a39cc015849d0646044c04cca37013228ec16a844a831b132c67240af809a1a840c686d70c2a3b14026818d036205ac0158a33005601340c686d70362320c16a80ae83633df47a7864506da075c37a418d828205ac026802b031a06642e485f906310666222890f15160f0c56c80691da5063602686a1122229220b5cc43009905062a9804c80d3243c08f8acc809b0134392814100d20134192831f025e1a5c18488b512460f6c6c38a091dfe05fa0a0c7a700d2013418f8325022604bc35b8069009a22d41848695157a050401590c712460f6c2818d87070e2da40b5884503de15947208cb0831706342594069809a1c940344081877e259a034c04d0d420c7c1928695061201a446f8139184a08e2034c0690102013405689eb03320c92056c325063e04d4496408180d2013418f86950b6e1c3c192808106121a8409c8c2504a90206184842080d3013404086d70f4e01a426586cf1e163fb43d88c2f0a0101a6034818b01021e9c056804d03331a8449a854f12dd01a604087a7205e10ac0268321165a1a54184830b00d200a44918d872355062e0c58135009a1444491831e831701340cc40ad809a364c64d8613232a012c1c487e71b0e252a040c04d0d6e00ac0c581b50362020418c897f1a1a0e740e0811309be138425d85030d0202b48728b548383013419241b5836201340da854f0472010c67641b586422cb4171869707ee0fac27c41b18056062c0a0804d11be11f418c8199022627d436e41998a22130c78484ec8317062c86383c9028200ac2fc82de8317013435084c30a220c94096813509f21d841ed8c5682833d3c36c804d1fba077428a9049063d02b6558894116a22714540409595f22c4a040cb6f16e22db48b68d3b16dd016e24086ca809b1a84026805b060e00346348081078e0254338847507190256255827106aa069415082a7048e365c35e90431d4d020602d804d060e003463480810d42025426588f30a021a64532838f1aaa167a04ac04d0e1a016c183800d18d2044c040833500561a8449f86fb0de2096c04a80ad027210b40a089350b5e167c42280430d32094c16a819909e60ff42b381b1031610da0d8cb1316ee2de45828b55081232520ccc88b1c62100a0c5cb6915c6175c89489408283186c8838e870d263cea056c04d00b60034183893f18d21a842618d950a22165a04ac04d0e1a02040ec405b8102016c04a8ad30f623bfa04ac05b01020134350809501460c2c0da40a3899618242c885010d7e1ec40c5405b80560cd4040804d0d4202b40e0814100b61a5c34a8309063a10440bf85e702d6028c1268199043606c40f382a101160cec49183f72355079e17b825b0ec6327c1a280c30d7e45720d8cab1151e2acc54b85d7034d06665858b5d16e21224576887c8147013404080ad0d42050402d831d061629b420883090d2e028c28083df07b627bc6cb833b0da6075c60e405b815a0cd401586a1009a02040a081c1064622ec09781b102d6044c5448845043606640f3869904b611d482182470496016a10dcb13167621bc7c18b54833321140cc85031d31079e4228ab703322d042eb8adc83332da44a781ef1bb5016e05185bd04a61af411f805a8283428453a40ad80560cd4040804d0e1a02b419181131492050416a80af146d0506026832301021a840a08699233a130c6aa8c25014505060a085990ad6086415486bd193d0506051821504a502b60158081066a013438686970d2a0c241e5817f220e2ca40fe80a305aa02bc5788ae715d62afc56c8aef0786175c2048d8c814716f412986bd12f502060268081060e003449c8828810301343508081099602b418e8ccd0d32028c0a086bf092e1b2c367901903b614d2056c081009a18443508323061602b429e91e114da389459b8d9703cd02b6185802b009a431c19a80810f4e132c46f86810dd6182428083f1015a0b5416f80af9caa0dda056ce092029020602686a1015a0c7466680a30e1a0202051c31d025e04a4338876104e61b6c10d40818056013486383350c2202b40cc831d02261a8436e808102d628ec04c807505aa028a040c54f199a1b647be808112f629643108c250a2a094c13582d51c7902b60268611066a00ac35083230d2a0c2c20880af23c229b40f3824d0159079e19186970146022c646833a815f1a5434b85b70e1e09bc38b82ed015e1a5c27f40afa18e18442db870f04de1c5c16a809915e22b9c5758abf15c212242eb8666813328e40f38376809b1a8402683070132132c3d780af15ee077c611850114ca1ec4243800d07d21b142a78e87084902be026830701321ebc35084cb0d321f2c19a802b0b3a1bc4006811318d22344611850107e239544244099809a0c1c3508099015e0b4c255801f046a1d4c7be42d39c7645940dd423594ea007a0ddc54f08a502be3d386a100560cd40268307013206640578ccd218e06ec255812f025219c43b087d504f618c41b48355048e092c0d281a105a608d416f42d3a04219346d64235819237b407a8621090a08d443790f31c0108d643e8b6883771a840158335009a) (ReplayFast.packedGroup 6 0x8e411e86a50d5244541218b8f03d6323c4c988a71c9e2a52121ccfb123d08f635285dd09a613044988b8f164a445411e89a283cf00342ee84d30472045c6eb8a7111f6225432081e712d2017c51782fb062e044c2888d1f0cd9079e0f39138847f00342ee84d30472045c27a8a3f15be24343528895159644544bb823d80be02a429c866c8473045c11ad13f132d08c67ac843b019e31041cb800d022e08c411a90fb1976047489f88f6846b00344e389bf11b207ac7ca8503047a06d2118c9b711da08ae08e90fa819f07fc06742279eb226e210dc231065d033e067899d022d033e00684d30d52086c2ee8dd723660ea40678b8f191e14fc054c2f9015212e48f48d24843734ac1d841ff8b86045a0f3d0b31d2507062c081c083b317747348dd683a344544d641c1844a16a20ddc7bd21f627cc28486ac836b3cb435741b18b3a18c20ccc59b16e50636263863882cf01bc0b3418b8a7e297a0c2c00d21fd05fe2a185a282f30afc0e8416b81ba1bba023c0470e21017e13a884d026a20a400b801b00be05ac34a81ff19a105ae0a38c4f084d0526188901a8287049487d412f825e3d620a0c165140904e613a83e4826b213402483d6826714246f5412fa18e0112094c60b0c6a19ba088c82b18bd02ce54784091539028e327864d0191026612f8069867e3f342f6402b80561aca026ce37193d00ae35886ae801b0f240348307009a1a8411380990056028c05986710019028e350804d00d20c1c1138099005622d4255800d078e36942a68671003e12a413b8f4f0ee21b648f0873d069634e472f82951a510266350804d00d20c1c113809906aa12847f68cbf0d7e1b2a04cc4cb01320132015c6a1009a01a418382270056028c6348111063e192c0598cd902521a4c7ab412d964e0e7458141299a7e1bec059825b0226089c6918a430d32309402384b907c20ffc2e88e210a06091c31082a90d7a1b3c1ab8d9909ba231c59c411180d20c1c350804d227e0b4a051c00d00d102660ef8f5680d30f24026809900d2132c05181110252103c09c847d07c21c741e685011d2a0ff48918528825301342c58d6d1c4d028e02688b507c63bfa034c099009a00ac088811300d20c7c34b8695061219ec0c280a3025222d40a084b107c61d3428185cd02fe18841ca839707ee096416a84e1167632c43324129822201a404c831f0146061402686950cf60c2434b86a10272284c3ee8c25008e090c1f085cd14fa448c1fe865105da1d6425b40a3809a3d3c7b68a8280d30444089802b01320134350818500d2175445a82270962140c6fe8e0514d22a7456c899b210a2d4a034c0690056061405140698222044c026802b0cf63df47a7899d0c420d5c0b5812102f201a2088c0990649028e026867b0331026602686a10132132c088831d0d3216542a6840f1eae028c0a48e0c82230264026840f0252044409983230616028a094c3e11dfd044604c804d081e132c35083e1015e140405181df0f560c2c85686bf02210266026802b0d42050c0c5831d044e04b409781291a7e044c33d854f01320f8435e861d0c221b842aa85af088504be015812d0d420134113867b033204a6094812f097904b602686a1098604b409a8c8b0b19062e0c5832306161a5c02683e122464324123824b0b7a1af411585008317050c015804d0cf606140cc8323061629b45414185a16601320a1c04d0d4219ec7be8f4f1a561b64310864706ae050c18e81211aaa3c440c28d3f198a16bc2cc8896830b00ac08986dd02d61f1c6fd806882f328b436e416b857a01320a1cf4f0db23f740ee804d15060c8a0a0c04d0c8e0f7418f4133809a1844323918b0cda15ec0999076815f20943ca406992f22b9c54591dd15dd01361e48069009a02bc36b9067205e02fe49e8c82815f01a4183804d0d4202bc2a484ab017e0f1c04882af13ae00341eb8caf1b2e09c416e8a89071a3a7a05fc04d015e152403480bf067a007a05fc3070d42183c4888ccd0bc200341e381290ce21f5413d86c9148d02be0a08069060e013435080af0c3a1ed400680bf1886355409c89350b3e023c025869905520a9c26582e70f2e1afc36786cb06d603248618458817f172413a86fa815f00ac0a08069009a1a840b580bf122217240578a32817f0c1c350800d1aaa04e40c681ba816b132c34c40af82d600ac350804d00d2244400680af060e172437d860f218a04040c38dd31dc21b3c02586d30d7e430c22f40af86ae28b46f44069809a01a42a486a1125e02fc057874d0f6a024415789d713c62924011802705ce132c5678b1b018a249c32a80ed0da60f9c1f98d62815f02d40a0804d00d224bc05f802b02f2044c5248549151202bc42d84a118461af40d281851dfd02be18c8143015e1a240d84179828202fc0268069125e292405a854900560c8c17b8309028605e442d8e2522c61af4041820082870c6425981ef14e62d845b291791fa502fe0268069125e02d401586a11222172405f8283218e02bc0c58113025e04a418e87610d3212e40d88ae102862b320d8c4b3108a06c426e84df1c0216944378e630abe1ee442a8a7283632a5c52e88551329062e0d88322815f062c05741b18c1e152435086970d2a0c2c63f8c71011a107c40140b5809a02d4034418587d20fb423040ada036117a034c069015a)) (q (ReplayFast.packedGroup 6 0x1761978ab115d609ac02e82af06ae0ef41d68ddd13ad01761c68b7500ba2c3c135839706210e3602e8b61070e2ddc587848904d60e5c0068a1f065e0e34558426b801a287c1c38b7700ba2d841978ab104d62c3c1c7848907622dd41c6c4410f3a01d4204838d16a22cd445081130f850ec6135838f00ba2c3c188c38716ee2d841978ab10762051c1378310876310143ce438f87122db48a690ba871301745b0838716ee0e245878489065e2ac4863801f071e096c5ba83b10f5e2d421d8c409230a28542f84389865e2ac402e90c707110e3e1978ab100ba431c00f89d707622bac4a1838e87630cbc558805d218e007c1cac61b1e090e3e02e8b0f070e0cbc55890c7003e2ddc5ba8b61069e0d4c34a817b16a21024506879c871b0cbc5588405081221d45a84389803e09ae1358aeb10162a021c3c32f156201745b086d7028a2cd40068e9b143d0d2640d906880bb09ac7b98aeb0a860cbc558834916a205ec02e8b771bf626bc1b981e1091a20ca02ec34916a2150c1978ab115d6319c02e89af16da08941b981e10ff2415a1a4caeb06260d241c38b6d06e607841c48b7718ce230c18a86870b5631dc85d438986922c3c1c38b6d0712478434f8b35217612ec7bd8b7f21c50e265758dfb135e18443f68b74870f2bac2a1869d00ba2ddc6fd89af06bf186c8f0434995d60d245bb8dfb135e0abe1b882d5055d0d26189854318ce1b7c38a918309de2db459a88c323260c6a19dc54306490cbe1978aeb15020cec362917286772bac0068a1f06762a0419fc359064b0c941b9433b92822bac540800d143e221c0b1816516a23b048858b34866b3dcc6fd432f935e003450f8aeb1e662154540432583c20502141c2831e722a02135c00d143d08163de814311c900c6006803082df23f40928a5c80631b7c2b985430e5602a429b86c50fea09ac09d816f064a325c63382f305d60fec20184e700623a2c126875f11ca25cc1af8cf3040a33da192c48307f508162908afe82df1b7c2b985430fea04ec39580a90d8a09ac64b82f303f207540eb820508020924126875f11ca33c46718ce719ee33e46778ccf08e6081c2df832b02dd081613586df0ae6150c3628c9705e607e40ea87f502760fac761833704090c8e2728de4864308f450c431f8c5a104a18ec659092104e613b8956826b1e7c74590bc8217186c2c789bb04ea172c09c810b0269027e2628d1f013e276c629872c863319ac52e850714e50c466688695028d0c2e3118c788613089400689c8838710e474781c2860f037c7718f87050e10c472542e78692368a171d01b084d0b766e284731b990b4e16982dc85bf1e1c15442dd8c36172c37e42d38c36164c2d842cf8d361b5461c42bd8c160e0c3394295928a049459c4283966a04944a04277932a049446b426f82ee1d8404583d68463047446b41318a2208c409883c11e2d08f651285d7143d08e671b8c98846b1a5c3a842319c86346a0e8cedd099241ca0a1c239028606ee09080ce828700340a185dd037607420ecc41d0051074608b800d03a2050e0678143022e1acc28182cf1dba41cc09889d704e6336a0a1cc430285074689f85a103b106ee6218e92836b428c6d3827b0051050e35986a91c023fec3b541419ea61c1c7a340cf801a050408b80a9011206d40a18117019e08f489f85d90bba07420dac117019e08f411a41b1844a0a420a0c141019e045c11e913f0bb217742d083a919422aba0a1c0cf0b4217740548117037608c20a0c0cf0bb2177408b80a9028606c40dd8140836315844e3414391ce19ec471414193be27442e08141110d033e7ac81b51ff6045c05480cf04de02240a181b08113183c13a83d7011e02240cc8d111a2e47c420b80a3083218120d8cffb03622572137c1171196229c70888f6819f09dc11e81b5019e09bc05481170c1e06c487d812511d629440b286af1ea2090c8be427794fe02a2137c0a921f63104407811309b20e5c2818cdf11e1033e05480cf11f63d940d88a5a836b08f408b80a9136e271c13789b504ee252445381b484ef23648468c9303d618847be89be84df236430785c9137a1abc0b286831e5a0d14121c25b22f508fe17b822a847b02a411cc1bb022d08c689f8dd6837718dc46d41b18a8a08c2067c2fb08f102a626980a9019e045c35487a7227e2c22067c0a9019d04ce18681b08153003408b8133047a08fc11c80a909a606ec02f86110f4e090c1378f5922e644fc083426f94d629e41378960848723d48b98900837708e405484d3048606ec13b89631eb21e9c4d485db227e269a0ddc2430152134c0f58a6b1eb21e9c5ad85db037509de03b811d033d09be89f880c848702a426988f51eb2134c3d3913f075108fe05484d313823d643d3913f236508f66958132837744fc5ab41338152134c3de823d037604cc4818f390d5633a452a4133826627ca0ddc4d3015206ea11ec8e1234a246211cc00d09a602a448489d9023a134c054912484631acc6208d9f21f508ae61d82279da232aa0f3c9d51ff625d2054c1170d5210ec05481e7227e2c320f3c0a9019f00341138f59045623ba054c0cf0876003408b84d3046217742ec8239047e079c11e8243222a09bc13b805f0d4a3b2405483590a7219b44ee4277a27e26b2137c5dd11aa184402f91731209090e08b84d30bba) (q (ReplayFast.packedGroup 6 0x343c03c405b994a32a436c805a80733a4c437401384aa328c00980431b22339c6e785a5087200e406e806100fa37143b483f1075613646e5407d8872034c06a8d710e0a1e14384848f031e06542ab820d1a8d018621c803906f602841d34013994610e401c80d31b9e36442d280131ba2196403e87851e321da43cd91f70756178c6e2850907e2372a009c0d51b9e094406e8ca31b2202ec6a385a500c210e401c8dcd01c21cd43b490a71e0e0de40098dc7045a32fc51540e18872034c38287850e12123c0ca855902c102ee06a8d71005a074c05d846308d6365c49e8cfd1ba102ee06a8d7103a6373c2d284390072034c07080bb0e12155c3828fa10e6a1da40d090a70756339c0098123045d038606a8d7103a600341cb802d031e07ec2ab818b091e39443c28ce70ed2047c1d540dd88d2373206ac0d5187a038469081551b960fdc1fc8dc31b920374651843901dd03760708d21029a339c06a8c3d008605546e583f71b860fe46e483f11b8a0dec00680dd01d2351c07e806f00a60054077c0e11a42035461e81551b960fdc6e183f91b920fc46e2837b1b9e364485380a181421d9200acdcf005a10c404b828704a2388c00a8d911b720e741cf82090e6100567118d911b7200fc2d28209002903a60808137027a063c0d284d5194610e41d240e183be035461e80e119ce056c6e583f71b86351c6738dcd07f20fc46e48dcf1b8a0b7402b855d01ba06440df806f1f821dbc3b98f190e421cbc3c28f1d0e8e07cc71988ac81c3035461e8043001a03fc4c1813701c203a41fb84e309f103a607f80d5187a010c0068137229a260a070c3eb229903560f0806102be054c6e584f700c207840af8dcb05ba37140ac8ce702a603fc06a800d0646370c01987390e8901e6036827d02e20a1c6e88079057e3c7a066c00d0279032e1bd8c1907a102ee21c83a30e1102ae77a8ce681431db47e0407d88d60c72016c02d055e37246e6855d1ae203a40778256805b37340668dc501c2328c03e8d7101d200b41978dc6805b03a461e802d01420abc6e484691a1203bc6de806d00ae0abc6e48469019602ec05b84310872070c6e18db9070a0ab421485e501563c947b78f6b2062072c0c440ab9b06364203ec06d00ae0abc6e4807d02d602ac61e80eb1b7a197c6e7407d81420abc6e48469015630f40758dbd055a36e418887850f063c64381807d1f22371a03ec2af1b9201f40e1c4310872226c1c28dc2815701840f080b70505028602b82af1b9211a40658dd1038e36f40778d710156371c1c08435091e02843c28783070e1dec18f40ab9ba2071c6de80ef1ae2015c1578dc90592070c60d87810f1e02aa0e1c1c71b7a03bc6b881c5055e372423480cb017618ac0e18dc3070e1e143c9848f0aa210c428f9036870f3c643e442c99ae2374403682af1b9205ac32c8dce838f01b402b82af1b9211a406580b70566233c3c0879908ca073c0c4cd471a323482070c0e501c2095a071cc3d1f723642066c2af1b92373423482c901c6371c1c580cd194603840728c3d1b7a0acc15683111ba236e43c2889b1e6a11240e340cd9b9a0abc6e48469019a1c2c3c48311031103366e682c901c6371c1c580cd187a03ac6de82b3055a37446dc889b086201f603e8d90819b0abc6e48469019a36f40778386819b0c443c28f3501990e1e6b880610719038e1578dc908d20e1c3c287831e6a1dec38180e3031336f407780eb071d038e1578dc905620ab46e08db901c6328c0c48dc3019a0eb61f58c3c831321ac384851f0a42063c0c48d4681c703840718c3d1ae205640a98f6d19cd071e0e38dc2870f0abc6e480cb091e10d465180e5070e36f2164c2c919460384071838f987a35c41c6c15f02a60e2627b8dca86230abc1c38dc885930abc6e48dcd08d2032c03683111a42014c0e782c886230abc6e48dcd08d2032c05d80b9062235c4074875d187a36f401680650dfe1e241c3ce331b9d0cbe61e802d055e372423491c4862337340e2806d055e372423480cb06220b263cc90890f02147c2478431086a0b22188c05100d630f2164ce8b1b8d0abe0798e02850735c461e815302b23834673426d974a1b1a135c69b0daa1c6211acc7b037106c60bd8690833f228c512409f813e36ec6b381011859027e4fe809e831b045c5778a8506b22aca04fc61b013e1a748f0409f9496027c1da842f13ca30b204fc3bb147901760068a1f013e0174141409f9a562bac02e8941031a2ddc5b0809f0a0640a46218b0e831b2d8402e894115d61b5c6148ec8813f027c5878b6100ba2504575832f15623b241ab818d02c62e8c0899072831b06342a28351046a343a04fc65715d601744a08b61013e0cbc558819f08623b241ab84c30da613e427d84831d162474256835304da195204fc00d15d601744a081b10a06347c04f811316c22e8c0b18ec0836306c4587819f0d3e14e44958b7700ba250457590291a562d820d8caeb033e0cbc5588539098a003402e89410c3a02f45b087a902261fec1648808833f2bac4d781b105b62ddc16a800d143e01744a0826b033e36fc4858da8833f26bc0068a1f15d609ac02e8941161e01dc0f2819e84d7017408e894083632bac02e894103ca0dda02ec32f15620174575838716ee26bc16d838916da003450f88c303620dc412d83572265) (ReplayFast.packedGroup 6 0x32c0668c85153d033606580cd01a7144c55340cd8a06032c00689cb1452033c79c85471df1032e0658aa70a064172065c0cb09a62a7a065c0bb154a00cc2ee8143186e2a3205dc0bb153e43ac553867b19762a8205dc4d321d62a9a05cc96b15b625e2055c95702462652050c8e5019e1ef204bc8511449024e0518cb480fb01f44b5408f944e2f42018c4af0c26145436f80310ce501f61848a7a80f30a2c6884065855223340478271005101864c8835480b7016c4fc850922d5016e62180a900b645a450b405b80b6283c28586b30b4242cc8d9405ba1663aac3548a1d0d46014435740578a92024411a89d680a346cc190403380661b5435a8033801a27c4028898b00ae016c4538b210066042c58f405b80ae17945938a53001a27c40288a9115863d641ac8f33025e0dcc1b88b1f01b639842ee82211e55015e593804505b101466d7800d13e22c9c08b8a53222a431c58f404b85b6097c2f280450cc60a4435786670c4a189c33f8683211a17c41498345006e30aa01acde105e234b2019c033164a00d42ec90eb164d00d62e28225131632ec729861705de2c9c59181691d9900ce5618a530bae17141148221044a43942c0887310ee0be435390991e720dfc07d86e70e9200cc548835906e6053419840338e3e262c19c8f6722da2c8c1158cab0d2a0b548958bc8805f14f40d8402d8a82150c054401581720b1c65e401381fe010c066400781aa35c400a8c3d000e372c0ab815d0155001e0098ca3002a30f40038dc907da0fcc6e282dd0196370a00ac0071b920fe40038dc907ea03546b880150ad200b401784f10086003401a402f805a001c6e480151b9a372c1fa8dc307de12bc3af8dcf1b8a0dec7e1876f0e66003409d8ce7047631842ee88e4805b372c0038dc907ea370c0178ce709b2005463280d51ae207d46e68557005a0fbc2578dcf1b8a0dec7e1876f0ee61ccc3ad8c610a1a011465d85dd0ba62cca017c18f000e372406a8d71002a37342b483f51b8606841f784a3001a351c6e281cb1f8645343b78983139a1c8407b90b51d0a00cc0b64015800e37241fa80d51ae20054673804307de00340178035229a260c08280ff09f900d609d8137020a13a2017c1ad03f900566e580d51ae205441b18d208027095400a80d51ae2004c0d181ab19ce06bc0038dc907f2372c0a889851a41005606a8d71002606ac67380071b922f142b68fb31d12372c0ae8c3d00820a7c1284013800e372406a8d71005a004c61e801503f615b46e5815d19ce128c20a4015802630f402880071b92039c6e180d51ae206f40e981d703aa351c6e68dc11a4201bc0a78ce7046e10546de8431088e035c1588dc706fa11bc7d784948027001c6e480d51ae201042b583f9001a128c6e581d102763a5c67381511a41001e00980d51ae200b400a81f90026001c017856b1e861d7c62187a1001a081409d8ce6805f03546b881d51a42004c0038c3d02ae053c2b78ce7082a3d24662850f0275005600980d503fa35c2009c00701aa35c401681ab19ce005461e814f1a420754100800701aa35c40d58ce7002a30f40ae8dcb01b2068c6a381af002637142338057005a2f142b78dcd0d8e072c0178dc30092115414f809701c636f414e8f35182636e2017c00701aa35c40d18d470356339c00a8c3d1b9a072c2ab814f1a420754017801301f201bc6e2837b01b2119c0328f811a12216437f82ab08661cec3c487871b8e124c240862b1ba1005600380d51ae206ac67381a31a8e03e40d7818f002637142338bc5008200d469081511b960fdc6e18dcf002a155c2b78dcd0d8e3f0442b8f190a421e146e38e33089a0a7c6de40158026371402b802d000e03546b881ab19ce00d469081511b960fdc6e1837b0082068c6a3806f01f2005401e8dcf031e08040eb8dc11f821dbc39087330dca36c46bc90a7074e1614182820e806b03546b883630a2a001c06a80351ae100ce2908dc68027001c06a8d71005a004c1f8800d1b96011c67381511a4200cc01ac1af06c6121470a403383aa0034020856b012607440f687a10409004e00380d51ae200d467386e9000e03546b8803519ce3d2414381ab187a004c6e1803301b201440168d211b9a373c23481cf03f2074c0eb8d471b8201bc0258dbd05622682025c29905760c9a01ac0351879004e00380d51ae200b40098ce7006b053c0ae83891a41004e0d581f903aa0fa40ab400784aa03546b8800703ae37046e681d31a8e031401a8d2100a6004c6e18ca301a601b41fb8dcb1b9e00346c883eb02a237140258ce709c6016c09d83b91d8240dc6e3843508d9016e01b80c501a6063c0ba874b04ca371c6dc83850569001e128848501aa35c4016800703f2357c319404b9ba2295c32c8178800f004c6e18251006a34840298ca301a603546b8802d178a0fdc61e814f19ce012c02d8dc103f218cc3d9818f035a15bc6a386c71b9a03f42348007198e371c6dc83850bee0b0414d8d0f0501016e162902b001a07e431987b306464784011810307b20d5414d9158806b03546b881d50026370c7068ce7006a13dc6e5815d075900d665180d51ae207547068ce7006a077c6a3819504a203740698dc500ae016c3a58dc680b703546b881d51c1a339c01a81df1a8e06540a580f7004a005c011805b1b8207246638db90582))))) (q (q (q (ReplayFast.packedGroup 6 0x13e0398be5013a01cc0278f38813b254c411807317ca2062039c0010f76254c3e2802f0daa416a027c953001a047406c402f90c200043e9806f00da002e0f2819a8003000401787f10016218403680711172232401888b71a62041a017c00100e6013c017809d1189013e000804e813b00040058c05116e1a741af404f809e2262039c001108200040ab404f800201bc0398b7d00422222005c001106a0004083800100161fc4000806f00e601c402788c5176e22dc04f8ceb11321cfc5c0404f8002230442082f9137600bc45b8899114e0d0c35387a711923e5c8728317097212ec1cb81131e2e2222005c00100de01c40818287003e000488a90c7116d00066c5809d00161b54000905b1119000636a800d00de01cc0528e1b009e00045be881c809f01bc0398b7d0ff9000602786d5001a000404e826b014a386c039806d00e222fc3f08863222a0a4c45c843d10f60b546488882813b0004027801f109e0274425889d108600340528d351842217204ec00d014a027445f8846813b1b5470d404f80021a6c0378071001a1b54027916f013a23fc7e78393014e35443a78149016234f4716844f00de01c42f986370f1a2f3c6a78d4b0aba213c3f282db1151029e2fe86cc813b23fc61f81db06d9013e36a800d0d36027405380cf00021b54006806f00e601c46a686cd0596013c0528e12809f01cc03780711a9a00040678eb70432085c01183671a921b5404e869b0bea35cc7ef8d4101a235840aa8f41009d03461a1869b00de01cc68e8d5d0b7e3592067c001013a1b54006869b00de01cc0388575019e35346ac86cd059a17d431f8fe91fbe2f3c6a28d411aa60dbc3ed87f7044a273c42940cf823e0272053c1a9014a1b1a04ec8ff00da01cc0388cad1afa224a000c69b00e601b40388001001602740538cad112623fc7e78c3f19a60384011810f177a0a12053d16f0016000434d80a7089e0b3c47f80e105c5029e04e800b01a23f3a04ec26b013a0004449807300da01c4656834b11fd02760058001013a03140af8275189e09bc227409d8856311c13a844f02e6365a005c69b001a1b5406740018d36003436a80cf00021b54006811f01221a6c037807300e2002c2a38e1b10be0a748b88d4c801701bc038800b117e20e47a887fe801701bc038812b106d000608f808501160244143809d00160004053806f00e601c40b4816d22e2353414c81611a8a34fc6a985a1068608b439a875505c245b44348c211149058608f816d011602140b4806f00e601c40b0889119d622c20b6c08b10650586045808502d21b54048806f00e601c48b88d4d053a386c0b0416999a209d4187835306d6024a0b0c06f00e601c45db87ac823f1b5408f415f8e8210b208fc1a90d36047c36341579182041a0a1c0a521ad04ae7a887fc823f00340524107801a2052081cf511081033e05290508057050c08b913f025600843d3802b0066033c1ce8a4511a62c02067ccbb16be1774620402b822e055c09587a70042168489f815f019e00ac65d85dd023e45cc57440cf801a045c3d38161019e040c2d08867065217642ee81070f5e2d3a081c1170f4e168435481030055058679689970d5d057e35485a1022e44fc0a1812b0f4e2c24010802a8257045c89f815f0256050c489415f822e44fc0af812b001a033c65d895102c2263c43385dd0f4e26b20b0c7b712c9057e0958cbb133d055e095815682b70e5c1ce914d1311055e08b913f0c22182c65d89ad17162592095c12b02ae08942858e6482af00343548157008a17743d380e282b312fc330408d8a92183c6818461011a07620abc6b30a1604ae00680d908763fec65d80450bba44fc5af4105973e2e5432e8ba6809b18844c04021a16634ac010871b1886008408283bf0c2e0f041d784c30d3e04ac35f81570f4e013464c41578c2e34443d3815b0d3104ae30b869f1b6500862888c430986055c0af80cf022e008406a812b02b238940a5851c82bf055c6d7800d020a0efc1cb805d02be43945438ff102223ce20afd0e501c5055e6d78105077e003428884c302ae286453d82f9062e044c08e80211275055e0ab8ab916b637dc5ab415795723a02082d0390d7e1ad48598c43229a055c48d81fd015239340778d6b20960bbc0fe80ef1c9a35ec6bf85a5020a003453d8f4d1431055e81c86c5229a310c31d8511055215ac0ab4159804e18442ce827302b105760148d11224d056e2cf80190471056630189f70c0d055e228840282a70fac1fb8fe282a32e5c363414d8462255a09dced901b104de65286ce826301d4884411f9bae17744064111801a01440918103023a044c088855b075104462ad8105a36a24ea081cc8f23824722080c5dd00b903f630b8b9881f730a41b8406182f6018207cc177033217843b0860f1a2e1b2430140ef801a0cda074c37105aa3fbc15140e78a86145a071c05b144903860ed82e68013192400440dd8d3a044206dc77d15d9036606c8daf1421036606c80db14161a8c35780db1416176c3d38a0e81b744fc06cc333137d035e77686610866169a06ac4c30261034e11282db052e0c6c0cb908c819b163c8ca40cb8fde0ddc57840bb801a272c51480bb1d3a00ca05dc0cd190a2a7c2898aa701762a94065880e819b045c06940cb8196140c066905d154d03361998a288197) (ReplayFast.packedGroup 6 0x1aec8d8857680c73ce403e40458d860cf434d812b00ba011434e86a100c601443c8869b05aa1aec05085d7150e1a9c17c8b8f128e216c6198b5481431a6c34e86bb01f62b9a031c69b008a04ac35d806316ce416c578406385aa1aec8658662808b018c02282eb127a04d4848404580c604a407580a10d1a1aec34d86c105d609340978bed17c6001c2df805d008a0e0c15e8d370c01018e34f802d014204a412680c50d36017417786570d3a1a6c5dd800717da01542df85bb17c62fbc0318be700fa08cc09e8ba906562f7c6528beb01c22eca09ec69f002613dc7cd4129814204a209ac7a3090631ba097c4f70f463da2095c69f005904a62b882548143091c12482c30d861a7435d869b0d3e1b043508b7b048a0064011813d02a20284094814f175104a6361814b03be35a4062817e81af160c06b40f985f60c5c61a811302c611ec02e907920f61b1430c90dc805b045c89f802c815b15240439175036d024e1868c748117021c30781d9048a117403191ee80531524307817701f209ec1a680ad0051021613a8611054e0214045816902ee05cc049402d89a600b421d882c8243150c42f410f955a08944e940dd8d5e42cc55c40ad9f2602b203bc70f0309019e0338daf1599019e03b8ac51b5e2b340338acb0bba3d6451a4077825e28d2033d0eb159a019c269802b1589019e633803100ce362c5664067801a2b1433d8ac70bb2079a027c7a7022e00c429985a100ba019c5428587022e29045398a85001a25ac41889c914ba1b5c0528a31211e007c310816f11fa17ac03b804e80cf03740338613072e16ca06ec5330f4e045c083899480cf184c087825d0f9a1e9c27081170dae019c42d80dd20d2266a06ec7a7022e00c408784e10f9a184c12e8067003e1b5c42d80dd2279019e299800d0f4e045c36b829504ee161c0529069120e019c494410f801a1e9c08b86d703d2255c4f09069140e1b2c842864313a6019e060806681bb0be42c38fd3014a12ec54e40678dae132c367885b0d963fb432281db188a0db48a7818301ba032449e8067232a164c73e41078242043c566800d13f60a1c083801f152e3ccc42a8a5c82432484566810f006607ac89083731676047e1ab9004821f3d3c1ab8acd1bf612d459d4107801a27ec52e9115218e2cba000c001060d040e0008eb281c300040b540d180023bda067c0011f0d03360008712816300047b540a780021bb204ec0010dcd01ce35e90788097012c039809d16aa362c5a186d520b62b5a04ec7a7009601cc04e80a721d62d340068a070c2e266c112861515fe2d4c058800d140e185c4cd822516a61b143e790388163350c58e40a7809601cc04e86d721d62d34053851118a223e457f80b10cfa19d4322849e81632d4c0068a070dae0b54177899b044a344c35c8a9d028a24a2053c4b5163a00345038e9b16890276875809d15b1029617d809880ef01dc874409d80622d1436b905a806b184c052825d0dae2e0401a80a7218e0272053c0b702f9029636b864505d219d204ec613094e0f1455d407389a601cc01581170f4e2d2a039c4d304c2045c4ce87a7169e3d2c5a5404b80e6134c0258073013a00b6052802d09461f8a052c121015102760158021167a2c5c282836080e7012c6d780a514d2008474e8b1c809736bc025809d15b201cc86380a7066a266a053c99b168a007c890892880e736bc4cd807301490276052809d0162029c7fe811714c2191c7ac85db168d029e08b8647014d02c67fe8117016229847ac85db227e2d1a058c1170b1e1e7c40f8e8b2246029e09780a6813b02742698998813b177435786a512bd012e6d780a5009602c44cd8073a2762d32025cdaf014a02c40668ffd15a2223c54c809d00e638445a38aab00962d2204ec0450bb602bc5a3407385b63ff4039809c819b26644b685dd019a0bec62083170d6613646218988819b25f4054815b188102c6269899b153a2b6416d916114d1029e8818a62814b00346d78a07014e003402285dd0bb602944ff8a011b0a04d2053cdaf001a281c05386a51379029e0068daf0d5e281a052c00d008a176c3238a00813b2cf42ef8afc80e70984357407180e211dc2348e4680e339142358e4880df00e410881cc80db254c5ae405b872e438a027c0010f860c6c7b2837d007e082c17e919e805f08fc7b2400b86de12fc3324001805e000402d800b0d4a1abc2ed913f0685002e02d804f005e002c03688270216342c3eb406d805e00040158cbb133a0d0a02dc02f0002016c417806d104e00ac65d8129068501b602d882f019a00ba02dc02f0f4e000402d83431976134c459405b8002013c017867b001a229c02d87eb222a04bc459404f8002002c02788170d4a1abc017806d06e20d5c037883f1dbe431c1a18cbb107501be000804f102e1a94357802f0bba176c41d83431a7e02ba036c02f0016000416a88bd107e0b6c2ee87d913fa20ea027c0710016398400688c10fe5002e40c8001001604bc429400b80022064352800b19822172005c00103fe000401790c7001500be08b8000801700ac4294001805e144c006804f000201bc036807300161f043ff819d10e101ce000806f00da1eec04e87f680170004037806d001622fc3df404f809e000400689530935013e017806f00da0c4c03986d5009e050c04ec19d108d)) (q (ReplayFast.packedGroup 6 0x43645498b38822b150c36c86cf06d60da44c6402b800a2acc5bc8dfb06e626c40f080e90d8a0502002c02b000903764f2804a805b1314025402b80560034269802d087604542a386a909b642cc08980dd2226014208ac02d022e029e26180d5008604ca03dc737014d005600a807a822334947998958811b31cc0464063807a313c0a38d5b028e09d403141058a5a012a079c2d7115900ae0dd802a81e3075c65282de80d30bfc034406d801a286403680f3127501b60368aad01e20414088801e820b003450c8021020901b60908115001a2864036804b16ba3a9409441039d76439a079c11d226901b6573800d143214f43d7806d155a0c941ab900516e203cc01081028253008459741219ee6003450c833b15cd04564d58ae714f6003450c88551e6504460068d2b143204165978e9d14f503fe714804a81e72cbc0068e9b143103c604289ab01e21e9c5b840f1801a2b9c50c80f114f637ec79c8357022642341a981e104b62c640d940f195ce00340788a1902c603cc585848901fe2ab408282750205041604289ab1bf643cc1ab8c290c420d3c35e8a4c81ff12242f28f331ea23d4c7a3803b056e30a435e8d2704b60a34879843d0c4227a2079c0f315ce03c407f81038b1226aa07fc00d1432202c53d40f395ce03c449d9121135624ec0068a1900422cbc092913481e3003450c8b5d1a563d3c36c8b2f06ae37ec4d580e512763d9488582f704562ab2014c95300950006000802881cb000409040df8002217a05ac0010169036e000901a819f000426640c780024782062c001213d02c600088dc8153000473940a180021782047c0010ded0046000801080e300048f6406f80020cb2031c0010a5501560008c3880a700045374047800246a2022c0011cfd010e0008eda80830004363403d80021a6201cc0630635005638180b080270d4c0b1808e800f000473a40058152310c01640018d1e1b0434f869b0d761b0c07280050002140c00983ef1f7e001a009c0050d1a388400280150d761b0433c801300021a7434d803917ba2fe46068c110cbe47545b885a5178500e634f8005002a1aec360867900021a7434d8041007201bc01e40418d860cf201ecbdb0cba302a009c0e5000a0fac7df80010a061b0c35d869b0d3e1b04347800789fa2dfc0098ba7173a09b48ea80068003001400a86bb0d8219d4000800501ca1a74346869b0d3e00f4607801317d22e8412585cf022100f601e800501ca0fc47df86c30d3a1aec34d869f0d822fb4088801302a100f607283f107ee0014020803d1821010600280e507e23efc1fb83f9002a1a7434d869f0222092c00980c7020a2e445b58b9a807b03946008bf71782092c28c8bcc800f16e402e400181ca00041fc91b68003001c8db8005002a03941fb83f117e630045eb8c03175a2ffc5fd80710cb60acc02981cf01be033c21c8001170d001e1e79090800b039402080150d761b041fc867d07ee0fc4003800502561b0c34e868d0d361a7c350839b02222f6c5e0803d015603c4861828f08ae392c5c6403d81ca010400a86bb0d820fe433e80050d3a1a6c003868d07ee0fc41cd811104962f346008bf706f600f40958c0b17821a7c35088e50546219486180550866301a020c00516fe303c095800701ca0104022824b008501165bf80048083001409580e507de0fac5bf80150d761b0433e869d0d362f640228bbe800b04ac00380e5002a1a7435d869b0d820014125804117b22efc607804307de0fac33e804598122fd432f85a516e1010e5e58c0f0d1a1a6c5fe85d10189010600280e507e2010434f8013212101060728007049604ac361868d0d761a6c360826d17420fe41f883f70736011402e4005800a0394350869f1306008c4e680430a06252a002c6c1002a0104154812b000e0394361869d0d1a1aec34d869f04da0014700824b192e3dc460f40418d36140c361869d0d3e0284079804700822e442d286f901b5010607280410a061a7c35089cd1306008c4a5404781ca140c36186bb0d3e1b04350826d008e004c5dc8155175d028607286c30d761a7c36086a1014209b44c1801302a503ce07285030d3e1a845cd804700262ed40aa8baa81430394003824b0a0604ac00a86c30d3a1a3435d869b0d3e1b0435083f507d619f42e8806f00ba15f40238044800b00545c88b95051e0012003c0e5002a2f540038bed01420fe41f883f717ce2f8c5f080df0cbe119c7e087751e321d5c3c285c7092610c421c8b851c960a1c17082e505623b2a050cbe917da039400a869d0d361a7c350868f1f36260c07f84fd1fb20fbc8dc806e800f2fb400a8bd5000e2f9c07980e50d3a1a6c32f80a107ee2f845dd85a502562dc2050cc6b000f0394346869b07f20fbc5f68be917c6028400385d10b7e475402e40a181ca0fe416880a119b903ce25780152371015610380550d3a1a6c34f86a101e6279c080c02d1f3d03ce0918115020503c600a8bdb17820a245e940eb8bae0402072c0150d3603bc12c40e181e23412063cbc723e503162df805c808b2e742df8b92802b011433d80c518da01142da868d018e005417a80eb01ca0f847b8824717ce2dec5c28bbb17c600dc65940158d1a0052063cc6d0d1a03cc00e8b6305e9031602286bb155203140ee83e1212103162aa8d96802b031c00a40a18d86) (q (ReplayFast.packedGroup 6 0x2a406c8161009602442a4861d10fa121486d8460806f00dc008804900da026406c80b3004205fc015804b01c612240809184816702cc0b08011013203640bf80e30f5e045c8889028817b07ac2b140b38022038c0bf803700560124036805d00a202ca04cc17f006e00ac4a9804b08120124030c2a500d901260d8861b02fe004407180370056188c0108157017a03642448f1300963f948b6840504b6018464c82a7009201d404c40bd8022038c01b802b0113188c4a98f13009500de04480370c42229c308810b017305fc02e801101c601b402890e507aa040405e80d8806f229c02e895b179201b434980890022038c87286cb072e040435f90d2802b00dc00a80b90b92012a05cc05d002a02e4501806c8173310c0ab84bb02be08740ad4037802a0a1c55540158172038c01586270c4a0a1c0d7815f01b210c40cc816105b60a4414980371bf64484846835d03e2005205fce6102b502e614381af0056231c036863d1b0a017205ac48902fd01ce0b490f30c4601740b482db022a4454036837100e630a2059c62301ad029609d800501b1026e07585df01b1004e189819b03d63b241bb835705aa004c12d8275005645b402e8d3f18fa01b204ccc63209601b2035cf39031101a60bf81c10305010e88a81448023004402186d7014a03f2021c6d7014a01ac661867b0d2e010c05a867700d23152035c7a700d619ec25a801f001a026c05986c516b209fc04c80c1090d02ce05286d7016a19f204dc0a50dae02d4696406b803212d405287a7003e1b5c05a867d0c2a026c059806b03fa03d205ac2f301671b5c36586cf06d63152052d0670932378204cc1871cd6043475e803c802343ac0084043808625ea008c0110f4e00aa034c06b04a5013e0a880ab1c021382008c0110166013c036806905f6026443f812e813302cc03480110cf6017425a86d7013205240a581ef1c9d026617d8587013101a60068011004d013e05980110cf601742c385e5001a1b5c027815b023a06bc034404f8a6619ec02e85870dae003417d80b90d4e029405a804e814b19ec02e85870dae029205cc0a5025d02d60a881bf09ae1a2a059c011001a19ec02e815f026a050417c80b300da14cc0278b070265004617780110309011e17d82f90269004600680110c16185c01580270022070c036804701660bec0e1887f00d902ce88a8134808f185c0a082fb023e19ec02e812f0d4e086a008c00d038601b433d870f078a091410a877f00562c5400882d5004e011c0a480b906e1011e11291151a2604d2013c15b02be04748428160802319ec38783c5008e2c5400881c3048a08543bf802b004e006402e86d70cea19f440386211a5202d462a8137027e01b4059807d044a02fc0c140b38222327488f814301660e743b38132826f070c33d83c50022091436b86750e1e08540238b15016a3154310806d0efe00ac02e81371c1604fe36b86750c4200ac006867b00ba06bc31e413780da003408e8183025e02fe86c8f13097205d402540b58dae466a023c011096a1b5c02380b50a96010205ac67b078a091410a82130169011e33d83c5048a085410987a4802319ec1e28245042a084c3d2867b0e1e0f14122804704ba423c01180190dae003409f84a5190602fc1248247026e064c61880110801070e33d86130fce3baa0dfc11d1e7204ba054c61d015106f60bf8225030506ee01980671d92040a0dbc18b02fe3a6c0bb41b39e72054a0c0cf53026501960c0861d1b2e01920d8cd3f00b9001600291ac80db00140364039800a00e2087c005021d041e002810681f3001407c414d800a053209dc005027501f6002807c8173001405c4097800a025a055c0050155032e00280ca8273001409c419f800a067a02ec00500b906be0028af4835b001411e41ab800a1de20d4c00504ed069600288a281670014059412d800a04b204ac0050129068e0028c5c83430014472419b800a40d20ccc0051021065e00287d0832b00144554191800a2a2a0c7c00515c106360028af08317001457d4189800a293a0c1c005130d05fe00289ec82fb001455f4179800a2c4a0bbc005160505c6002886c82df001448a416d800a24ca0b5c005128d05a600288d682c300144f0415f800a274a0adc0051391055e00289fa82ab00145204153800a29720a8c0051329053e00289b2829700144d24149800a25e20a3c00516cd05160028a72828700145474141800a25c209ec005156904d60028a308267001454b412f800a25aa095c005150d04a6002890e82430014483411d800a255a08bc00511d1045600288fc8207001449040c5800a2cea018c005110900ae0028aef000a00340f4802b128a2a140188b8f167100c60028a851a562d940108005001a07a44d880c5000a00c44d840c5800a0be443f806c80630014015894503d600340f4810322420a542998b788057001401586d7018a2bbc82d8b6480570014577800d03d200c40c6802a818b00142a1800d03d200c45598aef1ee60c92018c7af022e1b642a18031018a039c08a4031800a2bbc08b87af136204741ab803110020452018c005006237fa08ecf4f022f00143d78116822b0454002811780962d9400f800d03d200847528b38822b001400681e916f22a1403686d90a86031c0588b110c3e3ce408981150ee203ac02e85e921ca) (ReplayFast.packedGroup 6 0x12e004801d003e012c2ca804f1582033a027c01d0012007c025864700f1012e008800100960c34027404b803a002400f80010096013c2ce87a4809f0074006805d001200e4007806d0d8a012c66d803d011a013c3f480410379013e38080e28097003400e806d00ba160401c804b035602542d5404b80ba002401c806d001e03ac0e0816102fe0b6c04d404581c60254705404185b603ac2ef4039801200e201fc0b501c500e60848000804b02dc0fa81731fe900260068001002e00a42a1806d1a5600240ab810112aa41a2004c00f00da0894692800902a5006e1ce8d771e5e10fa007c01d025e0074006811d001e34ac74e8150802f00743078812801f007400081090306007c306806d001a003c0a8839d009d003e00e8001001a1b146ec81be8013002405886bd000100261128d2503120e746974003a18e01b2000c04b003a021400b8009018e007c001840500021a5c34a830d0c02181c038862104b60d3401280410036152468a800f18e6117a012c001061e0eda000c01d018e007c012825b000610140428017001200041a88357007e18843648045007100fe02e8011001a1e7c300806d0afe023401e80a9014e1fa403e90d9007e047201ec149031a43bc0b04001818e007400f802504f612ac6ba86d30d9e028c35f803d010e020c000403d803a02140638009002e009412d801f04f635d436986210073431c02040258006101400e8085002e002402e80c7001a007c008807f0c0e18141a7835500da15fc31086c906ae058c04680b1017200e42924003804a007404280170012031c006801f0bca0044291852702c6024c1a9835506ae18bc34a80030c06188432686c9008a016401e90c7017100f602e910100da16040468039a1b2029c0aa4025803a021400b80c7003e149c0b1803d007200942cd8601076e006e310801b004a0074063801f04f609e412d8085002e002402e801100da010404580a309560bdc7cb86a700fa1fa40954039810a007400b80c70a4e058c004870f04f2004401c83471a221b3c35f805280730034042801d002e031c291852702c600f4004805d003e00441a8835700720114364879f0c0201b42bf808d014e05541348160814f01b402e80a90fd2029c03e8269023902a609580e303563492053c0eb06ea1574731408d828e052c87780d88073031c042801d002e149c0b18351007a007c13c825b001200e435f86cb0c4217ec2d6804180ba0044006806d01724364097807d025639740aa4039818e005c006852702c61c3c00880410d921e7c01c8053891a1bcc74880ef049d00e68c7811302763c3401c8156807b002400e80c7003e09ec13c8011001a430c2ff86d30d960dac1a386bf007a036c0298419019202b404384e30371014e063805902ea3a7c029918e8013031c00e801f22f628840048d8f068e036a004c01d010a012c00b80c7003e2884202917b014e1524293816304f6191c2ca80091a2206d4255805322b5005e25d80348013005c004852702c6363c24680e10119029e23f8058810b031c00e80a7003d00fe02e86a70022003407182db033201b40288f9721ca1fa4291837719260c0c180837d007e11c40f881e30c56034201ac10702a1007600e8035010a0d2c4eb4085803a00d405483691b76292c6dd861d01e1012e0608099026d00d6010800d006e00d436c8029003a0dac04286cb0c42012c0fb8ddf00ba3c4c0c48e9d0315012e00e80350db2150c1b5836919ba15e201ac01d06ae02142f2800d002200d4010814f01820264025813501ba02cc0ae842902eb292c246414f80da06dc076c40901da06340c78067027f0e743ce40ed88123bb47658147025a0dc432d9006803b1b4c01a806d010a160c8d3801d119a1b3a00ed1a100220b541a980c102e600d403680851b2e0bb43698ddf0902007402e80ed029e0c2c0bc4085810a00aa03bd07900b900d601a813f1376003401580370c3605d41518d3f00ed05d604f82d51a7e01740a7818905f23f4c25d8021031505966d580c4827f0264060813501ba012c3498391027d053e78986210c4643840c6413f8c36057463985b0826b030404c80f4823f060c83f817e822f053c83f80e2821b1fa402e40ff9e720452065c0e31e7204aa048c2d505de032a016c02d012213aa04bc049023a00440718dfb1ee6025a061c6d90c4238d436840978092047408b80d903d6004484680e28093045c01b815f0022038c07f817f02c2025c08f80d92052140c09a8065021a058c02580d70d7e030c36780490e9e3cda086c161006e04340af411f823e00a204bc11702c2025c09f8037023e057a09fc037022e0044071816101fe05fc01480d92052140c69f806d00ca04fc202879d072e040404884e8827f140c1b280d6812f07a400880e301fe05fc02e916d012e096c789802901b212241ea8665072a0142088c9fd00d903fe088813501fd04de032804a826b058401b815f022e047e0b2810c822300dc0af816302c20436443815a81fb147c2a5404b8a5e012a07ac5310095035e29a804a8187108c02540c182f6012a059c4d10095026629e804a812314e4025408f8a6e012a032c4cb009501260618496806f00dc024853b011e21e41a084a10ff6106c0324049806e02a406c802102ae141c025802102ae12ec02481a109b901260108157006e)))) (q (q (ReplayFast.packedGroup 6 0x5b200fc00f003e008c7a98021001a02aa011c01f00521b64015800f04be3d445988357234639dc2f7817102fa10341ad88b9211a088c750401f801a05840078339035e02fa00ec0d9223e052a009c013003a007c02e89fd00da03ac0108038803f003c0c786110c8e461c12d8e610289007636c801301ca003402486d900260a1c0088021007a037a009c013001e000e006801102c2009c00140138026052c863804300d9004e0098045218e003c006806d133a017407590ef00d243947a98c15072e044c0a8851b09e1004e007800d218e01b47a98f33044a0532007c00f008200340af801d0176004c7528076803b003c0a08011027a006619a81908027050c0078141001a057c0088029027a02ec2448047062a043c863802b0026017483c907b0d7a0e5c220828f21961992009c62322da0a24332400f803e003c0a180110056004c05d813d0912006402e916d0c46321c12d866501d60b54036904b02620a8200cc0110056064400980bb027a122469f806d1d9630a435e8019073a01da00cc44100ea0aa437e82d50032008c120804d0cc9004e008813d005210247f2805d1a7e0182007c021003a003401b802b001e00a4008802f00be013c20287b1002603fc79c812b02aa40a403290608027007400680370022067c009879d1fca040c1cb839d00a3017483d806c809f0074014805f001a013c0cd8065020a035c36286bf01f61b3c16a834b0545013e00e800d006e06cc027812900ca041406b86bf0d9e1b140b1834b04060672027cf39022a2e8c0328050801f003401b801d0056003c0278409005d013e00e800d006e03f4027806d0a2e00bc02986210d9217ac73b868504b64522029c01d00be014c36983570376016c2f5857f220d017e00680a480b7016c1cb834880b7186c00e800d006e00447f9805b0c460172029c011001a059481680a500ce02f4081404f802200342d08eed0c422a8c0a7400f803a003401b802b001e186c03687ed005f0164035400f805601bc00784091efa18847768f1300c5003e0088179001e062200fc28700220034308804f006e008400f8557007a01ba00fc6110002229c085806d005e03ac00f402f8c2200040068037002205ac0c6802f0189013e0108143001a057c02f8133097601cc05d86d901ca014c0278d7700d901ce0998011028604f4308811100e30e7460a879d1446017202fc9fd00da017c0a1807300e201742f48077804204ca039c61100da017c0a180290176004409e8a21080a008409f813280e3004409e913f01d5017e03680290c220004453801f01d60244655401f801a00dc655805f05aa024400f8f390312177c0a2401f800a177c02c40098012007400f4063836201b202dc12b033e3ce2028c16301ad010602080091025010600880410256008402581a51e710106025805b008204bc08a814522420552020c04b00420144025804105f221fc2a9806c8083012c02d82f900c605b4094816f091221fc039804100d9018e0108f65020d016e7a7835700b604bc6fd815480b73d3c1ab802100b637ec028405b80423a74033400f8a82003a02cc18b024a05ba028c1a91e71012e006804a802b004411280148083431c0154021802200846d7804112363aac02840418a22130c49b851101021444261800d008213a435f8daf004201b402e80590226310c046805b01d6047c86583d480b7045c0364041872e36bc02e806d0b0216ac01083971b5e01b4006804080b336bc01085110eee3404028c06d072e0034859805d0b0216ac020d0e50355009e02c817f0b42038c08e819905b6009c02e8051008217a487287e91926199c38f80d902ae0e5c1cc83a10866087c314848b0052305c0b3883c804f0ce40578027005501660b0811d0672005436c80e301864774649802b113e06b2018c097008a00c40ad40258c22031c06c81570862004401f91ae803700ac2048157097601142188e7102c63f9402e802502be39840d78d3f003601b2012c01d0002007c0128f4f0ca60da466e4031826e058c060888702bd0026004860d0001003e00680450096023c018800f00d900c617c8045006201647b2816e80b300c41ce808f0aae3494112803d005610240d391850cb23bb2018c2f9011e155c00680450d8a040c03380310316034c6928317007a04e41148119005645cc2c184091de20ae412d83991b11003e02c86c5218e00ac007818b08123f9403b400f85f212ec0074059801a01140cf800d019500f601e90c700da011402c81a5018a02543e14059808a01640b7818b0306442c0178142806701140198005025a1f0a02cc04500c6016402d810c80c705a46fc815080b7088411480450bca1afc02c805d01d643942f4871f073204b40818031011e472c04e874904ce2a6c09982270d9d016635f889e807b05f40228129001a431c03686c500b20524112803d1f76090c02e405982fa011409490c700da00846fc806680a704840928132809f163c18b82f700c6172c02d81328097025c0b0403f807e0362022c6bf0a8e1b3c1ab800d002202642a4804500963b2c033404b802200347528161007e46ba022c5430d8a00040c780bb01b2051c6fd80e9029500e60968ff0801f3f4c03b40098002003400e8009003e182c0258019007201b400780d5020e011489f805c808b011460a81bd0fd1) (q (ReplayFast.packedGroup 4 0x82416a81a90e461c9c78082a1013a3dbc066807504ce102c5f8402386e6007e005816318521afc09b400b801e000c002801b002612247a3888700161b8c08a400b86ae002c009401b808a00140098489001e000c17d801b062e044c00f816301ea10148a08bf0803f003c00180131e8e3d441ab8c2904b61b4c31090f30cca054416a88cc8037000c74d8004800700340b08031001a000c080806d072e012c0b0817f0026056c2e5801a8007003c0028557001a012c0b08011007e05fc00f918500560094001401f801a00c40b0401da2e6054a009c0050022003c19c818d03463b2a002c00f0022003400280e3004222040624005803a004c01580050052007c03687ed02fa008c022800f001a05fc011833f0311008e006817f0046003a00fc6d9001e0034073801f02fe008e7a9802100b1007e015808903610016006800f003a0a1c009802b01b205dc0ca8f531e6600ec00f8023001a03640078f331ea6063c0bb80130056160c2d28027005a0014019832506b20512016c1130a2200b2013c409167e4612011c00d01b2003c7998f5300760074009802b0046401c010812c804706540bb8287003f01b430d907900ba45b47f28263080e2e0411680f700f50076009802b001e003400f80d902ee063c0a5801d05b6097c0368dd501f2) (ReplayFast.packedGroup 3 0xe01080050aae00340db801f001e0ce4002855700063ccc0058013091200440838151003600ac8c28409072e2fc403a82d300da03b42d2835702b1006e00f810702a2006c00786110039007e00d800f000a000c17d83170016004c244801f0056431c036887f00e21af4362861118520c940d4401b800a002c009848900ce006c015801fa30a10241cb839d1fca014200dc067001e00140018f330026431c0368071044a18440a4400b801e000c005888100cd002e00780050036002c08190f902a5002e00d800f00060bec00280130016007c703825b004607ac0f881e3032e0c5c79980f306e237ec093811b0f16))) (q (ReplayFast.packedGroup 2 0x37ec08e400580121b640018005000e0102002c00d000a068400481811102048466a8190800b002436c800300aa00d400186d900aa00140088881027a00640a040098012048c70c8e9d06310026006810702a200240d081b28013000c04f806d0006003400481331ea63ccc089801500ae0542002c0a11025) (q (ReplayFast.packedGroup 1 0x60028003000200340af40018006000400b800e800700340b0815b06b238fc0b18e6104b6001c0018dbb1fc20784402400782c2056c00880e306b2) (ReplayFast.packedGroup 0 0x30daa0002001c6b50003008400080050095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34946 : (runProg 6 (evenMask 217) (s34946,get4 s34946 0) p34946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h96 h100 h107 h111 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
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
  have u145 := (R Z3477 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5392,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6646 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2766 u125 125),Z7677,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z284,Z4575,Z284,Z284⟩,⟨(R Z1073 u69 69),(R Z5501 u91 91),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),Z6906,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z418 65),Z4973,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),Z5733,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z7152,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3372⟩,⟨⟨Z641,Z5262,Z641,Z641⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7455,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4342 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z5412,Z873,Z873⟩,⟨Z1909,Z6742,Z1909,Z1909⟩,⟨Z2825,(R Z7754 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4655,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5567,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2064,(R (R Z6957 u82 82) u116 116),Z2064,Z2064⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u12 Z455 12),Z5019,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1337 u94 94),Z5769,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2310,(R Z7217 u28 28),Z2310,Z2310⟩,Z3443⟩,⟨⟨Z679,Z5294,Z679,Z679⟩,⟨Z1731,Z6154,Z1731,Z1731⟩,⟨Z2560,(R (R Z7520 u82 82) u116 116),Z2560,Z2560⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4415,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R Z5441 u91 91) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6823,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2858,(R Z7820 u111 111),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z329 71),Z4711,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5609 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2105 u43 43),Z7022,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z492 u76 76),Z5049,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5819,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2388 126),Z7301,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨(R u7 Z710 7),(R Z5321 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1753 100),(R (R Z6394 u82 82) u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2632,(R Z7588 u28 28),Z2632,Z2632⟩,Z4091⟩⟩,⟨⟨⟨Z141,(R Z4463 u96 96),Z141,Z141⟩,⟨Z1038,(R Z5482 u91 91),Z1038,Z1038⟩,⟨Z1976,(R Z6887 u82 82),Z1976,Z1976⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5636 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7084 u82 82),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z5215 u91 91),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨Z1559,Z5845,Z1559,Z1559⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7384,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3611⟩,⟨⟨Z758,(R Z5350 u96 96),Z758,Z758⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6538 u28 28),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7622,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4295,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6674,Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7712,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,Z4583,Z289,Z289⟩,⟨Z1077,(R Z5515 u96 96),Z1077,Z1077⟩,⟨Z2044,(R Z6922 u28 28),Z2044,Z2044⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),(R Z4985 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5740,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2258 12),(R Z7161 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3378⟩,⟨⟨(R Z649 u69 69),Z5269,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1695 65),Z6082,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),Z7475,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4350 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,(R Z5424 u91 91),Z884,Z884⟩,⟨(R Z1920 u69 69),Z6758,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2831,(R Z7758 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),Z4663,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5572,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2070,Z6974,Z2070,Z2070⟩,Z3071⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨Z1353,Z5774,Z1353,Z1353⟩,⟨Z2326,(R Z7251 u28 28),Z2326,Z2326⟩,Z3449⟩,⟨⟨Z687,Z5300,Z687,Z687⟩,⟨(R Z1736 u36 36),(R Z6194 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7540 u82 82),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4438 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z5459 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,Z6850,Z1957,Z1957⟩,⟨Z2863,(R Z7831 u111 111),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4723,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),(R Z5613 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u107 Z532 107),(R Z5193 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1485,Z5824,Z1485,Z1485⟩,⟨(R u126 Z2394 126),Z7326,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z5325 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6426,Z1757,Z1757⟩,⟨Z2655,(R Z7592 u28 28),Z2655,Z2655⟩,Z4099⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4539,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1047,(R Z5486 u91 91),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z6891 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2908⟩,⟨⟨(R u71 Z365 71),Z4950,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5644 u96 96),Z1212,Z1212⟩,⟨Z2183,Z7101,Z2183,Z2183⟩,Z3322⟩,⟨⟨Z618,(R Z5219 u91 91),Z618,Z618⟩,⟨(R u127 Z1594 127),Z5853,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2495,(R Z7393 u116 116),Z2495,Z2495⟩,Z3635⟩,⟨⟨Z773,Z5369,Z773,Z773⟩,⟨(R u100 Z1846 100),(R Z6554 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2735,Z7639,Z2735,Z2735⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4305,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5401,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z6710 u116 116),Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R Z7721 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z293,Z4627,Z293,Z293⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5544,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2053 u36 36),Z6928,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨Z436,Z5005,Z436,Z436⟩,⟨(R Z1282 u91 91),Z5748,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7189,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3385⟩,⟨⟨Z653,Z5273,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z6114 u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R Z7491 u28 28) u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4361 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5429 u91 91),Z917,Z917⟩,⟨Z1924,(R Z6783 u28 28),Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z7782,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4679,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5579,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z6980 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z484,Z5039,Z484,Z484⟩,⟨(R (R Z1364 u28 28) u155 155),Z5779,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7272,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3488⟩,⟨⟨Z696,Z5308,Z696,Z696⟩,⟨(R u100 Z1741 100),Z6270,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2611 u82 82),(R (R Z7554 u82 82) u111 111),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z5465 u91 91),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1965,Z6870,Z1965,Z1965⟩,⟨(R u127 Z2868 127),Z7836,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4932,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5626 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z7047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u12 Z550 12),Z5203,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5830,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2425 u63 63),(R Z7340 u111 111),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3545⟩,⟨⟨(R u7 Z725 7),Z5337,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6470,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7596 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4113⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4559,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5491 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2924⟩,⟨⟨(R u71 Z369 71),(R Z4956 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R Z5650 u96 96),Z1224,Z1224⟩,⟨Z2188,(R Z7130 u28 28),Z2188,Z2188⟩,Z3327⟩,⟨⟨Z625,Z5233,Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5860,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2500,(R Z7413 u28 28),Z2500,Z2500⟩,Z3645⟩,⟨⟨Z778,Z5375,Z778,Z778⟩,⟨(R u100 Z1853 100),Z6578,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7650 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4319 u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5406,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z6720,Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R Z7742 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4643,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,Z5560,Z1105,Z1105⟩,⟨Z2058,Z6942,Z2058,Z2058⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z446,Z5015,Z446,Z446⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5763,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7198,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3425⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5286,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1718,Z6134,Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R Z7508 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R Z5437 u91 91) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,(R Z6795 u82 82),Z1937,Z1937⟩,⟨Z2854,Z7786,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),Z4695,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5603 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6995 u28 28),Z2083,Z2083⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z488 u76 76),Z5044,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z7281 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨(R Z703 u94 94),(R Z5316 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1749 100),(R Z6342 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2619,(R Z7568 u28 28),Z2619,Z2619⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4454 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5469 u91 91),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1972,(R Z6879 u116 116),Z1972,Z1972⟩,⟨Z2884,(R Z7841 u111 111),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),(R Z4937 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5630 u96 96),Z1196,Z1196⟩,⟨Z2151,Z7064,Z2151,Z2151⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u12 Z557 12),(R Z5208 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1554,Z5839,Z1554,Z1554⟩,⟨Z2459,Z7364,Z2459,Z2459⟩,Z3551⟩,⟨⟨(R u71 Z742 71),(R Z5346 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),Z6518,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,Z7618,Z2668,Z2668⟩,Z4199⟩⟩,⟨⟨⟨Z268,Z4566,Z268,Z268⟩,⟨Z1064,(R Z5496 u91 91),Z1064,Z1064⟩,⟨(R u71 Z2007 71),(R Z6899 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2928⟩,⟨⟨(R u1 Z392 1),(R Z4962 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5714,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R Z7135 u28 28) u116 116),(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,Z3353⟩,⟨⟨Z632,(R Z5245 u96 96),Z632,Z632⟩,⟨Z1659,Z5869,Z1659,Z1659⟩,⟨(R Z2504 u111 111),Z7438,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3661⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5379,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1862 100),Z6626,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2757,Z7673,Z2757,Z2757⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4287,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5393,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6650,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2767 u125 125),(R Z7693 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z286,Z4579,Z286,Z286⟩,⟨(R Z1074 u69 69),(R Z5503 u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2022 71),Z6911,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z421 65),Z4975,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z5736,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z7158,Z2242,Z2242⟩,Z3373⟩,⟨⟨Z644,Z5263,Z644,Z644⟩,⟨(R u1 Z1677 1),Z6042,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z7462,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4343 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z5413,Z881,Z881⟩,⟨Z1911,Z6744,Z1911,Z1911⟩,⟨Z2826,(R Z7755 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),Z4658,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5568,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u100 Z2067 100),(R Z6961 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z456 12),Z5029,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5770,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7221,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3445⟩,⟨⟨Z680,Z5295,Z680,Z680⟩,⟨Z1732,(R Z6158 u111 111),Z1732,Z1732⟩,⟨Z2564,(R (R Z7525 u28 28) u82 82),Z2564,Z2564⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4427 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z5454 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1951,Z6833,Z1951,Z1951⟩,⟨(R u127 Z2859 127),Z7822,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4714,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5610 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7023,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z493,Z5051,Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5820,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),Z7303,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨(R u7 Z713 7),(R Z5322 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1754 100),(R Z6398 u82 82),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2634 u179 179),(R Z7589 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4094⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4515,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1041,(R Z5483 u91 91),Z1041,Z1041⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4947,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5638 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R (R Z7085 u28 28) u82 82),Z2171,Z2171⟩,Z3318⟩,⟨⟨Z599,(R Z5216 u91 91),Z599,Z599⟩,⟨Z1574,Z5847,Z1574,Z1574⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7385 u111 111),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3613⟩,⟨⟨Z768,Z5363,Z768,Z768⟩,⟨(R u107 Z1805 107),(R Z6542 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7628 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4298,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5398,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1883,(R Z6682 u116 116),Z1883,Z1883⟩,⟨(R u126 Z2800 126),Z7718,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z290,Z4622,Z290,Z290⟩,⟨Z1079,(R Z5519 u96 96),Z1079,Z1079⟩,⟨Z2046,Z6925,Z2046,Z2046⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z428 65),(R Z4986 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5741,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2261 12),Z7162,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3380⟩,⟨⟨(R Z650 u69 69),Z5270,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1698 65),(R Z6090 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),(R Z7476 u111 111),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3703⟩⟩,⟨⟨⟨Z35,(R Z4351 u91 91),Z35,Z35⟩,⟨(R Z885 u20 20),(R Z5425 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1921 u69 69),Z6760,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2832,(R (R Z7761 u28 28) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z312 7),Z4665,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z5574,Z1129,Z1129⟩,⟨Z2071,Z6975,Z2071,Z2071⟩,Z3079⟩,⟨⟨Z473,Z5036,Z473,Z473⟩,⟨Z1358,Z5775,Z1358,Z1358⟩,⟨Z2339,(R Z7253 u28 28),Z2339,Z2339⟩,Z3469⟩,⟨⟨Z689,Z5301,Z689,Z689⟩,⟨(R Z1738 u36 36),Z6202,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7546 u82 82),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4439 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5460 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1959,Z6857,Z1959,Z1959⟩,⟨Z2864,Z7833,Z2864,Z2864⟩⟩,⟨⟨Z334,(R Z4922 u91 91),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5614 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7032 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5197,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1487,Z5825,Z1487,Z1487⟩,⟨Z2396,Z7332,Z2396,Z2396⟩,Z3522⟩,⟨⟨(R u7 Z720 7),Z5333,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6434,Z1758,Z1758⟩,⟨Z2658,(R Z7593 u28 28),Z2658,Z2658⟩,Z4103⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4543,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1049,(R Z5488 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2912⟩,⟨⟨(R u71 Z366 71),(R Z4952 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R Z5645 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2185,Z7112,Z2185,Z2185⟩,Z3323⟩,⟨⟨Z620,(R Z5220 u91 91),Z620,Z620⟩,⟨(R u127 Z1595 127),Z5854,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2497,(R (R Z7401 u28 28) u82 82),Z2497,Z2497⟩,Z3641⟩,⟨⟨Z774,Z5370,Z774,Z774⟩,⟨(R u100 Z1848 100),(R (R Z6558 u28 28) u111 111),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7641 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5403,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z6713,Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z7722,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4631,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5547,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u36 36),Z6931,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,Z5008,Z440,Z440⟩,⟨Z1288,Z5750,Z1288,Z1288⟩,⟨(R u107 Z2271 107),(R Z7192 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3386⟩,⟨⟨Z654,Z5274,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6118,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z7495 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4362 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5432 u91 91) u96 96),Z935,Z935⟩,⟨Z1925,Z6787,Z1925,Z1925⟩,⟨(R Z2851 u63 63),Z7783,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4683,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5582,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2075 100),Z6986,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z485,Z5040,Z485,Z485⟩,⟨(R (R Z1365 u28 28) u155 155),Z5780,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2346 u125 125),Z7278,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨(R Z699 u94 94),Z5310,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R Z6310 u28 28),Z1743,Z1743⟩,⟨(R (R Z2612 u82 82) u116 116),(R (R Z7555 u82 82) u116 116),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z5466 u91 91),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1966,(R Z6871 u111 111),Z1966,Z1966⟩,⟨(R u127 Z2869 127),(R Z7837 u111 111),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4933,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5627 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z7049,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u12 Z551 12),Z5204,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5833,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7347,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3546⟩,⟨⟨(R u71 Z733 71),Z5338,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u36 36),(R Z6486 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7599,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4561,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5492 u91 91),Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z370 71),(R Z4959 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5709,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2217 107),(R Z7131 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3328⟩,⟨⟨Z628,(R Z5236 u96 96),Z628,Z628⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5863,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2501 u111 111),Z7416,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3647⟩,⟨⟨Z782,Z5376,Z782,Z782⟩,⟨(R u100 Z1855 100),Z6602,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2748,Z7654,Z2748,Z2748⟩,(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4330 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u82 82),Z5408,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z7748 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4650,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1106,Z5562,Z1106,Z1106⟩,⟨Z2059,(R Z6947 u82 82),Z2059,Z2059⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z450,Z5016,Z450,Z450⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5764,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u100 Z2279 100),(R Z7200 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3427⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5290,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1720,Z6138,Z1720,Z1720⟩,⟨(R u121 Z2550 121),(R (R Z7510 u82 82) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4399,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R (R Z5438 u91 91) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6800 u82 82),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2855,(R Z7813 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4699,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5604 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z7003,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z489 u76 76),Z5045,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,Z5786,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z7282,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3500⟩,⟨⟨(R Z704 u94 94),(R Z5317 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1750 100),(R (R Z6362 u28 28) u82 82),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2620,Z7572,Z2620,Z2620⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4458 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5470 u91 91),Z1023,Z1023⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,⟨Z2885,(R (R Z7849 u111 111) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),Z4941,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5632 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u12 Z559 12),(R Z5211 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1555,Z5840,Z1555,Z1555⟩,⟨Z2461,Z7371,Z2461,Z2461⟩,Z3608⟩,⟨⟨(R u71 Z745 71),(R Z5347 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6526 u116 116),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2671,Z7619,Z2671,Z2671⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨Z269,Z4567,Z269,Z269⟩,⟨Z1067,(R Z5497 u91 91),Z1067,Z1067⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u1 Z396 1),(R Z4963 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z5715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2238 107) u111 111) u123 123),Z7139,(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R (R u107 Z2238 107) u111 111) u123 123)⟩,Z3355⟩,⟨⟨Z635,Z5258,Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u111 111),(R Z7445 u28 28),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3663⟩,⟨⟨(R Z806 u76 76),Z5380,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6634,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2758,Z7674,Z2758,Z2758⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5394,Z811,Z811⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨(R Z2769 u125 125),Z7699,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z287,Z4581,Z287,Z287⟩,⟨(R Z1075 u69 69),(R Z5504 u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,Z6919,Z2030,Z2030⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z422 65),Z4976,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z5738,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,Z7159,Z2254,Z2254⟩,Z3375⟩,⟨⟨(R Z646 u69 69),Z5265,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2516 57),Z7468,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4345 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5415,Z882,Z882⟩,⟨Z1914,Z6752,Z1914,Z1914⟩,⟨Z2828,(R (R Z7756 u28 28) u111 111),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z308 7),Z4659,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),Z5569,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2068 100),Z6965,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨(R (R Z1340 u82 82) u94 94),Z5771,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7232,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3446⟩,⟨⟨Z683,Z5296,Z683,Z683⟩,⟨(R Z1734 u36 36),(R Z6162 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2576,(R (R Z7527 u28 28) u82 82),Z2576,Z2576⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u91 91),(R Z5457 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,(R Z6842 u28 28),Z1952,Z1952⟩,⟨(R u127 Z2860 127),(R Z7824 u111 111),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4715,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5611 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z7024 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u12 Z499 12),Z5052,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5821,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R Z7314 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R Z5323 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z6410 u28 28),Z1755,Z1755⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩,Z4095⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4531,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,(R Z5484 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),Z4948,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),(R Z5640 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2177,(R Z7089 u82 82),Z2177,Z2177⟩,Z3319⟩,⟨⟨Z609,(R Z5217 u91 91),Z609,Z609⟩,⟨(R Z1577 u63 63),Z5848,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7386 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3632⟩,⟨⟨(R u12 Z770 12),Z5366,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u107 Z1808 107),(R Z6546 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,(R Z7633 u28 28),Z2719,Z2719⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4299,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5399,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6686,Z1885,Z1885⟩,⟨(R u126 Z2803 126),Z7719,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z291,Z4623,Z291,Z291⟩,⟨Z1082,Z5535,Z1082,Z1082⟩,⟨(R Z2051 u36 36),Z6926,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z430 65),(R Z4988 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5744,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2263 u36 36) u43 43),Z7182,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3382⟩,⟨⟨(R Z651 u69 69),Z5271,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1700 65),(R Z6094 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z7477 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4358 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5426 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u69 69),Z6773,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2838,Z7770,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5575,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z6976,Z2072,Z2072⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z476,Z5037,Z476,Z476⟩,⟨Z1360,Z5776,Z1360,Z1360⟩,⟨(R (R Z2342 u111 111) u125 125),Z7259,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3470⟩,⟨⟨Z691,Z5304,Z691,Z691⟩,⟨(R u100 Z1739 100),Z6206,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2608 u82 82) u116 116),(R Z7552 u82 82),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3951⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4442 u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z1013 84),(R Z5461 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1960,Z6863,Z1960,Z1960⟩,⟨(R u127 Z2865 127),(R Z7834 u111 111),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5615 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7038,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u12 Z547 12),Z5198,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1490,Z5826,Z1490,Z1490⟩,⟨Z2403,Z7337,Z2403,Z2403⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z5334,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z6442 u116 116),Z1763,Z1763⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7594 u28 28) u111 111),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4106⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4545,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5489 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2913⟩,⟨⟨(R u71 Z367 71),(R (R Z4953 u91 91) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),(R Z5647 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2186,Z7122,Z2186,Z2186⟩,Z3325⟩,⟨⟨Z621,Z5227,Z621,Z621⟩,⟨(R (R Z1600 u91 91) u96 96),Z5855,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2498,(R Z7405 u82 82),Z2498,Z2498⟩,Z3642⟩,⟨⟨(R u12 Z775 12),Z5371,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u100 Z1849 100),(R (R Z6562 u28 28) u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7646 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5404,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z6717 u82 82),Z1897,Z1897⟩,⟨(R u126 Z2812 126),(R Z7735 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4635,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5548,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2056 u36 36),(R Z6936 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u12 Z443 12),Z5010,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7195,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3388⟩,⟨⟨Z657,Z5275,Z657,Z657⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u121 Z2544 121),(R (R Z7502 u28 28) u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4363 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5433 u91 91) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z6789,Z1928,Z1928⟩,⟨Z2852,(R Z7784 u111 111),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4685,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5584,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6988,Z2076,Z2076⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨(R u84 Z1435 84),Z5781,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7279,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3491⟩,⟨⟨(R Z701 u94 94),(R Z5313 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,Z6318,Z1744,Z1744⟩,⟨Z2613,(R Z7556 u82 82),Z2613,Z2613⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5467 u91 91),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1969,(R Z6872 u116 116),Z1969,Z1969⟩,⟨Z2874,(R Z7838 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),Z4934,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5628 u96 96),Z1182,Z1182⟩,⟨Z2136,(R Z7058 u28 28),Z2136,Z2136⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u12 Z553 12),Z5205,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5835,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7356 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3547⟩,⟨⟨(R u71 Z736 71),(R Z5342 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6494 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R Z2665 u123 123),Z7606,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4191⟩⟩,⟨⟨⟨Z247,Z4562,Z247,Z247⟩,⟨Z1058,(R Z5494 u91 91),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z6897,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2926 u116 116)⟩,⟨⟨Z386,(R Z4960 u91 91),Z386,Z386⟩,⟨(R Z1232 u96 96),Z5710,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u107 Z2219 107),(R Z7133 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3351⟩,⟨⟨Z629,(R Z5237 u96 96),Z629,Z629⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5864,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2502 u111 111),Z7417,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3649⟩,⟨⟨Z788,Z5377,Z788,Z788⟩,⟨(R u100 Z1857 100),Z6614,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2749,Z7661,Z2749,Z2749⟩,(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4331 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z5409,Z869,Z869⟩,⟨Z1903,Z6736,Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,Z5564,Z1112,Z1112⟩,⟨(R u100 Z2061 100),(R Z6953 u82 82),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u12 Z452 12),Z5017,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1317,Z5766,Z1317,Z1317⟩,⟨(R u100 Z2285 100),(R Z7204 u82 82),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3428⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5292,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1729,Z6142,Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z7516 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4403,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5439 u91 91) u96 96),Z943,Z943⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2856 127),Z7818,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5605 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z7010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z490 u76 76),Z5047,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1464,Z5817,Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z7295,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨Z705,(R Z5319 u91 91),Z705,Z705⟩,⟨(R u100 Z1751 100),(R Z6378 u82 82),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2622,(R Z7578 u28 28),Z2622,Z2622⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4459 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z5471 u91 91),Z1030,Z1030⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,Z2888⟩,⟨⟨(R u7 Z343 7),Z4942,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5633 u96 96),Z1198,Z1198⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7076,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u12 Z561 12),(R Z5212 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1556,Z5841,Z1556,Z1556⟩,⟨Z2463,Z7377,Z2463,Z2463⟩,Z3609⟩,⟨⟨(R u71 Z748 71),(R Z5348 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),Z6530,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2677,(R Z7620 u111 111),Z2677,Z2677⟩,Z4210⟩⟩,⟨⟨⟨Z270,Z4571,Z270,Z270⟩,⟨(R Z1070 u69 69),(R Z5499 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2013 71),Z6902,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u1 Z398 1),(R Z4964 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5726,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7146,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3357⟩,⟨⟨Z637,Z5260,Z637,Z637⟩,⟨(R u1 Z1666 1),Z6006,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2506,(R Z7447 u28 28),Z2506,Z2506⟩,Z3665⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5390,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6638,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2761,(R Z7675 u111 111),Z2761,Z2761⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1877,(R Z6666 u116 116),Z1877,Z1877⟩,⟨(R Z2770 u125 125),Z7706,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z288,Z4582,Z288,Z288⟩,⟨Z1076,(R Z5506 u91 91),Z1076,Z1076⟩,⟨Z2033,Z6920,Z2033,Z2033⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5739,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2255 12),(R Z7160 u111 111),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3376⟩,⟨⟨(R Z647 u69 69),Z5266,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1694 65),Z6074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z7474,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4347 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z5421 u91 91),Z883,Z883⟩,⟨(R Z1919 u69 69),(R Z6754 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2829,(R (R Z7757 u28 28) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),Z4662,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5570,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u100 Z2069 100),(R Z6972 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z460,Z5032,Z460,Z460⟩,⟨Z1352,Z5772,Z1352,Z1352⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7242,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3447⟩,⟨⟨Z685,Z5298,Z685,Z685⟩,⟨(R Z1735 u36 36),Z6166,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7533 u82 82),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R Z5458 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,(R Z6844 u28 28),Z1954,Z1954⟩,⟨(R u127 Z2862 127),Z7826,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4722,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5612 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z7025 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z519 u43 43),Z5054,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,Z5823,Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z7322 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5324 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6422,Z1756,Z1756⟩,⟨Z2652,(R Z7591 u28 28),Z2652,Z2652⟩,Z4098⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4535,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,(R Z5485 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),Z4949,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R Z5641 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2180,(R Z7097 u28 28),Z2180,Z2180⟩,Z3321⟩,⟨⟨Z615,(R Z5218 u91 91),Z615,Z615⟩,⟨(R Z1579 u63 63),Z5850,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2493,Z7387,Z2493,Z2493⟩,Z3633⟩,⟨⟨(R u12 Z771 12),Z5367,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1845 100),(R Z6550 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2731,Z7637,Z2731,Z2731⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z833 u145 145),Z5400,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1888,(R Z6694 u116 116),Z1888,Z1888⟩,⟨(R u126 Z2806 126),(R Z7720 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z292,Z4625,Z292,Z292⟩,⟨Z1088,Z5540,Z1088,Z1088⟩,⟨(R Z2052 u36 36),Z6927,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z431 65),(R Z4989 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2269 107),(R Z7188 u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3384⟩,⟨⟨Z652,Z5272,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6110,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z7478,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4359 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z5428 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1923 u69 69),Z6780,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2848,Z7776,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),Z4675,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5578,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2073 100),Z6978,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z483,Z5038,Z483,Z483⟩,⟨(R (R Z1363 u28 28) u155 155),Z5777,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7266,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3472⟩,⟨⟨Z693,Z5305,Z693,Z693⟩,⟨(R u100 Z1740 100),(R Z6226 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z7553 u82 82),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3955⟩⟩,⟨⟨⟨Z88,(R Z4443 u96 96),Z88,Z88⟩,⟨(R u84 (R Z1017 u82 82) 84),(R Z5462 u91 91),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1963,Z6869,Z1963,Z1963⟩,⟨(R u127 Z2866 127),(R Z7835 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4931,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5625 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u12 Z548 12),Z5201,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5829,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z7338,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3525⟩,⟨⟨(R u7 Z723 7),Z5336,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6446,Z1765,Z1765⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7595 u28 28) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4558,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5490 u91 91),Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914⟩,⟨⟨(R u71 Z368 71),(R Z4955 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),(R Z5648 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2187,(R Z7128 u28 28),Z2187,Z2187⟩,Z3326⟩,⟨⟨Z623,Z5229,Z623,Z623⟩,⟨Z1614,Z5858,Z1614,Z1614⟩,⟨Z2499,(R (R Z7409 u82 82) u116 116),Z2499,Z2499⟩,Z3644⟩,⟨⟨(R u12 Z777 12),Z5374,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1851 100),(R Z6566 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7648 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4315 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5405,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6719,Z1899,Z1899⟩,⟨(R u126 Z2813 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4642,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5549,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u100 Z2057 100),Z6940,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u12 Z444 12),Z5014,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2274 107),Z7196,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3390⟩,⟨⟨Z663,Z5285,Z663,Z663⟩,⟨Z1712,(R Z6130 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z7506 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4383,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5436 u91 91) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z6791 u116 116),Z1931,Z1931⟩,⟨(R u127 Z2853 127),(R Z7785 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4687,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5598 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R Z6990 u116 116),Z2080,Z2080⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R Z487 u76 76),Z5043,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5783,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u126 Z2377 126),(R Z7280 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3495⟩,⟨⟨(R Z702 u94 94),(R (R Z5314 u91 91) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,Z6326,Z1746,Z1746⟩,⟨Z2617,(R (R Z7562 u82 82) u116 116),Z2617,Z2617⟩,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5468 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1971,Z6873,Z1971,Z1971⟩,⟨Z2878,(R (R Z7840 u111 111) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z5629 u96 96),Z1191,Z1191⟩,⟨Z2140,Z7062,Z2140,Z2140⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u12 Z555 12),Z5206,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨Z2454,(R (R Z7360 u28 28) u116 116),Z2454,Z2454⟩,Z3550⟩,⟨⟨(R u71 Z739 71),(R Z5345 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6506,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2667,Z7612,Z2667,Z2667⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨Z267,Z4563,Z267,Z267⟩,⟨Z1060,(R Z5495 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z6898 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2927 u116 116)⟩,⟨⟨Z387,(R Z4961 u91 91),Z387,Z387⟩,⟨Z1235,Z5713,Z1235,Z1235⟩,⟨(R u107 Z2224 107),(R (R Z7134 u28 28) u111 111),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3352⟩,⟨⟨Z631,(R Z5244 u96 96),Z631,Z631⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5866,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2503 u111 111),Z7428,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3651⟩,⟨⟨Z799,Z5378,Z799,Z799⟩,⟨(R u100 Z1859 100),(R Z6622 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2755,Z7667,Z2755,Z2755⟩,(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4338 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z5410,Z871,Z871⟩,⟨Z1905,(R Z6738 u28 28),Z1905,Z1905⟩,⟨Z2821,(R Z7753 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5566,Z1118,Z1118⟩,⟨(R u100 Z2062 100),(R Z6955 u82 82),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u12 Z453 12),Z5018,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5768,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2295,(R Z7209 u82 82),Z2295,Z2295⟩,Z3430⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5293,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1730,Z6150,Z1730,Z1730⟩,⟨Z2556,(R Z7518 u82 82),Z2556,Z2556⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4411,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R (R Z5440 u91 91) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6812,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2857,Z7819,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5606 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z7016,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z491,Z5048,Z491,Z491⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5818,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2386 126),(R Z7297 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R Z5320 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1752 100),(R Z6386 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2623,Z7582,Z2623,Z2623⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5481 u91 91),Z1032,Z1032⟩,⟨Z1975,Z6886,Z1975,Z1975⟩,Z2897⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5635 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7078,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u12 Z564 12),(R Z5214 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1558,Z5844,Z1558,Z1558⟩,⟨Z2472,Z7383,Z2472,Z2472⟩,Z3610⟩,⟨⟨(R Z754 u111 111),(R Z5349 u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6534 u28 28),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7621 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4211⟩⟩,⟨⟨⟨Z271,Z4574,Z271,Z271⟩,⟨(R Z1072 u69 69),(R Z5500 u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2016 71),(R Z6903 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z415 65),Z4972,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2240 107) u111 111) u123 123),Z7147,(R (R (R u107 Z2240 107) u111 111) u123 123),(R (R (R u107 Z2240 107) u111 111) u123 123)⟩,Z3359⟩,⟨⟨Z638,Z5261,Z638,Z638⟩,⟨(R u1 Z1668 1),(R Z6022 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,(R (R Z7451 u28 28) u116 116),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R Z808 u96 96),Z5391,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6642 u111 111),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2764,(R Z7676 u116 116),Z2764,Z2764⟩,Z4283⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34946 ok34946)
