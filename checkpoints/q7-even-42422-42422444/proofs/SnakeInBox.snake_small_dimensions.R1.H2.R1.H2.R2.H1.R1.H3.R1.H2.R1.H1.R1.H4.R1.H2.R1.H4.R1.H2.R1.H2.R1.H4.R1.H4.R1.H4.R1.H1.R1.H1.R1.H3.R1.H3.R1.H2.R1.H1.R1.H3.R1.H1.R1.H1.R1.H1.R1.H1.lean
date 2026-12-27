import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131951596986480) (lf 693629114103578632) (lf 90117)) (node (lf 10773348923200854310916) (lf 900825488791502912) (lf 107758045675588) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 8855301945472603127860) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 7114276940) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 1026919680415924276) (lf 7453277316283856453644) (lf 614411)) (node (lf 26941055131685) (lf 774704901707366428) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 9150485880549023481910) (lf 62127843434569) (lf 62127843434569)) (node (lf 3383707) (lf 9150612004428334268512) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 109960223506504) (lf 8191291199919214952470) (lf 12013707411)) (node (lf 12282388643) (lf 963856087936237596) (lf 12282388643) (lf 12282388643)) (node (lf 6107521051) (lf 7114162234) (lf 6107521051) (lf 6107521051)) (node (lf 3424565) (lf 1130525562193559572) (lf 3424565) (lf 3424565))) (node (node (lf 85772310036618) (lf 8456585227) (lf 936849888703545382) (lf 85772310036618)) (node (lf 1414164371814629402) (lf 8486367059599694495788) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65427854647335) (lf 1008911878103760960) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424615) (lf 138000118366250) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1138823) (lf 900805696709787676) (lf 792708305905909768) (lf 1138823)) (node (lf 125906229502117) (lf 1080973871933161544) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1116991671688069172) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 1117019159478976588) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 100064887128118) (lf 6272586620770541846548) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 8264952078723155656732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080978823360086160) (lf 1008906378532306998) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 1080990362862747750) (lf 3293455) (lf 3293455))) (node (node (lf 86321931657349) (lf 136348770959436) (lf 130854232997914) (lf 86321931657349)) (node (lf 828761849185206420) (lf 1026906483659063324) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364418639) (lf 1080987063388209210) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375425) (lf 1130493676758532122) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 1035913686403563548) (lf 855785095679164458) (lf 846763051944411276)) (node (lf 11732417495893935570974) (lf 1116987273641558060) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892553) (lf 1008916274136842312) (lf 1892553) (lf 1892553)) (node (lf 3252619) (lf 138002266783818) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1116978478555529244) (lf 1071964472581062664) (lf 1409392645)) (node (lf 11208532105) (lf 117657945587798) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 1008905281033994292) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105595) (lf 1008923971389489238) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 131950724382778) (lf 7674728321559367811092) (lf 1695879)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 1605780) (lf 8855473083357955145782) (lf 1605780) (lf 1605780)) (node (lf 3178785) (lf 1130507969201946632) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965458) (lf 126453166162010) (lf 12348604448) (lf 10256777044239291965458)) (node (lf 105015642841239) (lf 9150666010240467468316) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018337) (lf 8265042170506912530496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 138000520839200) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 900818891721736244) (lf 936853188446388286) (lf 12819095703)) (node (lf 106115691421881) (lf 8855464070661142249516) (lf 106115691421881) (lf 106115691421881)) (node (lf 16175177901) (lf 1026930672914874440) (lf 16175177901) (lf 16175177901)) (node (lf 3539327) (lf 138002668585030) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122439) (lf 1080958476085461003) (lf 7010456379322219577356) (lf 1122439)) (node (lf 1450121) (lf 1035953268822163556) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 864791189114060854) (lf 1695823) (lf 1695823)) (node (lf 1157561459784024256) (lf 125351439925338) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 9731940489) (lf 105561572507659) (lf 855785094336987158) (lf 9731940489)) (node (lf 132504104607917) (lf 8265006121918684200988) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060220809366) (lf 105560230330426) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195179) (lf 1130507969470382092) (lf 3195179) (lf 3195179))) (node (node (lf 84122707067016) (lf 123154631475296) (lf 765702102512386084) (lf 84122707067016)) (node (lf 136902151184567) (lf 819749697295401004) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 8265105220901695832128) (lf 7181459523) (lf 7181459523)) (node (lf 3227993) (lf 1130517866685792292) (lf 3227993) (lf 3227993))) (node (node (lf 11208532131) (lf 1026920780799967286) (lf 114361558040656) (lf 11208532131)) (node (lf 6644392003) (lf 819754095341912116) (lf 6644392003) (lf 6644392003)) (node (lf 16175177937) (lf 1035937873914544200) (lf 16175177937) (lf 16175177937)) (node (lf 105563317338123) (lf 5534689829625983565832) (lf 105563317338123) (lf 105563317338123))))) (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 6272631650169745866760) (lf 155659)) (node (lf 12148056227) (lf 1035933477612863552) (lf 130855843004486) (lf 12148056227)) (node (lf 12027736546106405347394) (lf 8265042163909842763828) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1859795) (lf 1026943867054456908) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 98964502642699) (lf 909828289194442764) (lf 1663115)) (node (lf 1351106279510458380) (lf 774704903854850076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843418129) (lf 1008906378532192310) (lf 62127843418129) (lf 62127843418129)) (node (lf 3260681) (lf 1080987063388291168) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 123154362794060) (lf 765696601867157530) (lf 14161207443)) (node (lf 29140480991253) (lf 1035913683047907356) (lf 29140480991253) (lf 29140480991253)) (node (lf 745549) (lf 117653784674362) (lf 745549) (lf 745549)) (node (lf 3359031) (lf 1130493676490096662) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 136348502573176) (lf 1071961176059396134) (lf 18143888236557)) (node (lf 12953559213) (lf 900814488574951468) (lf 12953559213) (lf 12953559213)) (node (lf 1612353544697462822) (lf 1026926276613275712) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3441003) (lf 1130525563669954602) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 85770967400476) (lf 855785093397463048) (lf 1204363)) (node (lf 1368103) (lf 10201284684) (lf 1368103) (lf 1368103)) (node (lf 12101424440460528091144) (lf 8412679166894570913844) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781975) (lf 8456585292) (lf 16577781975) (lf 16577781975))) (node (node (lf 647199) (lf 100064887291958) (lf 8191048004439824875540) (lf 647199)) (node (lf 8707709976289488437388) (lf 810733703289798684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1116992771199811638) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 136347898544234) (lf 3227925) (lf 3227925))) (node (node (lf 10268876933) (lf 1008923970718318603) (lf 84668301492250) (lf 10268876933)) (node (lf 34638307680279) (lf 1116978477548650524) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025162911) (lf 125352782102586) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522881) (lf 138001058578458) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 810742501127651372) (lf 101166881488944) (lf 2214846487)) (node (lf 105565935550638) (lf 8412679162496524402732) (lf 105565935550638) (lf 105565935550638)) (node (lf 2040037) (lf 1080973869248512072) (lf 2040037) (lf 2040037)) (node (lf 3449251) (lf 16846274744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 810742494416699403) (lf 936823495189987336) (lf 4630683653)) (node (lf 1450151) (lf 123155503644762) (lf 1450151) (lf 1450151)) (node (lf 13826089098) (lf 864791188308705334) (lf 13826089098) (lf 13826089098)) (node (lf 2105533) (lf 8855464093750886432854) (lf 2105533) (lf 2105533))) (node (node (lf 7600842271574581133446) (lf 9329164346) (lf 909808494495481876) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 85767007715356) (lf 62126769446929) (lf 62126769446929)) (node (lf 65427317923927) (lf 1116992771199942710) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293473) (lf 137997836812296) (lf 3293473) (lf 3293473))) (node (node (lf 118209782161559) (lf 136348502523994) (lf 122058139484192) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 7379508371979579588652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738332016672) (lf 9150485886046581620800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 138002265882656) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 1008905282778824756) (lf 107764488126532) (lf 53330676293661)) (node (lf 869299194305118384) (lf 9150620983040286703660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957436235950) (lf 1117002666804461640) (lf 131957436235950) (lf 131957436235950)) (node (lf 123154362793995) (lf 138002265997386) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 145136608681988) (lf 94567329153068) (lf 765688905285763084) (lf 145136608681988)) (node (lf 32438613270563) (lf 125354527146084) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 8412580088802280210486) (lf 5302214727) (lf 5302214727)) (node (lf 3219847) (lf 126450951569498) (lf 3219847) (lf 3219847))) (node (node (lf 14026940553) (lf 963880280480464968) (lf 999900282413105174) (lf 14026940553)) (node (lf 132504104607889) (lf 8855301932278463594524) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951382) (lf 963880277192015930) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391789) (lf 1130525561656688652) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 936849888569327652) (lf 1269787)) (node (lf 12953526453) (lf 900814488306401324) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 963875881829974080) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 1130500274633703462) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 1116992773347541046) (lf 130856783380574) (lf 11476983971)) (node (lf 14161633475) (lf 900818886352912436) (lf 14161633475) (lf 14161633475)) (node (lf 16174948529) (lf 1117002667207360584) (lf 16174948529) (lf 16174948529)) (node (lf 10201686092) (lf 666607517547266056) (lf 10201686092) (lf 10201686092))))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 1071946880394756104) (lf 548883)) (node (lf 125906229436579) (lf 105563317846080) (lf 999913472794493008) (lf 125906229436579)) (node (lf 1646665) (lf 900818889976905780) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 1117015860944044108) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 900819990092513334) (lf 7453340366678639755276) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 8855211860285916020764) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298454544) (lf 100064014467126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 9150621013826612281444) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 125353654517836) (lf 84668301180954) (lf 1220629)) (node (lf 169328347742228) (lf 85770363306012) (lf 169328347742228) (lf 169328347742228)) (node (lf 630813) (lf 125351037190202) (lf 630813) (lf 630813)) (node (lf 3391803) (lf 138001058545686) (lf 3391803) (lf 3391803))) (node (node (lf 2214830101) (lf 85772107989020) (lf 91265371258918) (lf 2214830101)) (node (lf 12684992669) (lf 8412616112101741101100) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 1035933475868033088) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408241) (lf 138000521019440) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 101164197281800) (lf 1597587)) (node (lf 161635054829607) (lf 10201415756) (lf 161635054829607) (lf 161635054829607)) (node (lf 13490495625) (lf 1026919677798596660) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 1008923970718351446) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 109960491499578) (lf 7674584206371291693076) (lf 1302673)) (node (lf 16040468655) (lf 819740899189112860) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 1008906379203444790) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 1130485978969063432) (lf 3227927) (lf 3227927))) (node (node (lf 12147925125) (lf 1117010364392734806) (lf 101166210138144) (lf 12147925125)) (node (lf 65424633159703) (lf 1008892085552283676) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269275294) (lf 126452293746746) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293509) (lf 1130514567479771162) (lf 3293509) (lf 3293509))) (node (node (lf 4228112411) (lf 1008900884732313644) (lf 882802289893998640) (lf 4228112411)) (node (lf 105015575691422) (lf 1026915279752085548) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974473) (lf 8265105225299742343240) (lf 1974473) (lf 1974473)) (node (lf 3187075) (lf 1130517868430622782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 900814488306286603) (lf 130851011231752) (lf 11074084997)) (node (lf 12416589989) (lf 136349643374682) (lf 12416589989) (lf 12416589989)) (node (lf 5436448843) (lf 100061598400566) (lf 5436448843) (lf 5436448843)) (node (lf 210015244697662) (lf 117656200757334) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3288473613) (lf 105562445135936) (lf 82468069965846) (lf 3288473613)) (node (lf 1369155863667154960) (lf 1035913683047759900) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 65427317907527) (lf 1116992771602710582) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260709) (lf 1130485979237498892) (lf 3260709) (lf 3260709))) (node (node (lf 7895918115861830975622) (lf 8456454155) (lf 107756837699616) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8486313016404165951532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181712606) (lf 1008911876090331200) (lf 17181712606) (lf 17181712606)) (node (lf 3244369) (lf 1130494776941264932) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972919820304) (lf 1080962876816883764) (lf 111063023042630) (lf 87046201075363972919820304)) (node (lf 1153027620231119024) (lf 1080958477025542188) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407076245678) (lf 1008916274808094792) (lf 131407076245678) (lf 131407076245678)) (node (lf 85772108652572) (lf 1130525566220091472) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 9731907717) (lf 900818886352863243) (lf 909804095509102604) (lf 9731907717)) (node (lf 10994736881380184383498) (lf 126454038773862) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14966989007) (lf 9150449851752004452406) (lf 14966989007) (lf 14966989007)) (node (lf 3285391) (lf 131948912394330) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 1008916276754251848) (lf 8191210135125922136086) (lf 1812111379)) (node (lf 3959857203) (lf 900805693421453340) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1080973869248479290) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 1130493676355878932) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 125353654730852) (lf 90165859631140) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 94565114003500) (lf 16711622837) (lf 16711622837)) (node (lf 195719848542244) (lf 105560230543424) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375461) (lf 1130514568285077542) (lf 3375461) (lf 3375461))) (node (node (lf 8338730055520019054755) (lf 10201169978) (lf 104459510792254) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1116991671687921716) (lf 55530505183301) (lf 55530505183301)) (node (lf 974899) (lf 1035945568885194828) (lf 974899) (lf 974899)) (node (lf 10201686106) (lf 6493929528659879837704) (lf 10201686106) (lf 10201686106))))) (node (node (node (node (lf 1138821) (lf 85771235573788) (lf 747672310840082440) (lf 1138821)) (node (lf 12148056197) (lf 1008916277895102536) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 1026919677798481972) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147447) (lf 1117018059967332428) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 999876089399001100) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7084360458003596869660) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 8486466144289054965814) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162383) (lf 1117018060370149476) (lf 3162383) (lf 3162383))) (node (node (lf 10268876947) (lf 131950455947340) (lf 855785094605422618) (lf 10268876947)) (node (lf 101716973625493) (lf 963856089278496796) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 136347495645242) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 1130517865746268182) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 963856092365504540) (lf 999890383050309670) (lf 103914386137229)) (node (lf 69823350956087) (lf 94564040409132) (lf 69823350956087) (lf 69823350956087)) (node (lf 16712081639) (lf 1080969472141819968) (lf 16712081639) (lf 16712081639)) (node (lf 3539313) (lf 1130525564072607792) (lf 3539313) (lf 3539313)))) (node (node (node (lf 872488965) (lf 1035913685531148316) (lf 855758700689211400) (lf 872488965)) (node (lf 15503646887) (lf 117657945456726) (lf 15503646887) (lf 15503646887)) (node (lf 50033081294923) (lf 1116991671688183860) (lf 50033081294923) (lf 50033081294923)) (node (lf 25233924184) (lf 1117010363385856086) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433739) (lf 125353654517818) (lf 7674638249566820237332) (lf 1433739)) (node (lf 12819226791) (lf 8412535038512355262492) (lf 12819226791) (lf 12819226791)) (node (lf 14161584277) (lf 1026920777712959542) (lf 14161584277) (lf 14161584277)) (node (lf 3162395) (lf 1130494775062216712) (lf 3162395) (lf 3162395))) (node (node (lf 47832447049751) (lf 123151745499147) (lf 96761721258016) (lf 47832447049751)) (node (lf 105015777091751) (lf 1026906485403975708) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338137) (lf 136347898544186) (lf 6510338137) (lf 6510338137)) (node (lf 3227975) (lf 138004682457114) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 1116987275789402156) (lf 936845485422542896) (lf 6375858207)) (node (lf 175926223028272) (lf 8412724198492798189612) (lf 175926223028272) (lf 175926223028272)) (node (lf 199018786078762) (lf 8855401035659521736776) (lf 199018786078762) (lf 199018786078762)) (node (lf 3383707) (lf 138001863196740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 94567328858156) (lf 7674512144379207122956) (lf 13221601413)) (node (lf 1515685) (lf 123155503726688) (lf 1515685) (lf 1515685)) (node (lf 5167996941) (lf 100062672142390) (lf 5167996941) (lf 5167996941)) (node (lf 17249018049) (lf 123152416637018) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 1080969472745799744) (lf 747680007421476886) (lf 5435957257)) (node (lf 12953460909) (lf 7379562406379015110684) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038389123694614) (lf 105559156588602) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227943) (lf 1130494775330652172) (lf 3227943) (lf 3227943))) (node (node (lf 84122774184073) (lf 1080987064931844192) (lf 15972630560) (lf 84122774184073)) (node (lf 101717107974297) (lf 7379517379178834346028) (lf 101717107974297) (lf 101717107974297)) (node (lf 6913040483) (lf 1080969471202000960) (lf 6913040483) (lf 6913040483)) (node (lf 3277139) (lf 1130507971080994852) (lf 3277139) (lf 3277139))) (node (node (lf 2617548835) (lf 100065759297590) (lf 15973417030) (lf 2617548835)) (node (lf 5033730115) (lf 7896026217641687826484) (lf 5033730115) (lf 5033730115)) (node (lf 202317723467824) (lf 1026930673317609544) (lf 202317723467824) (lf 202317723467824)) (node (lf 10201653306) (lf 5534653800828964536328) (lf 10201653306) (lf 10201653306)))) (node (node (node (lf 1138699) (lf 98965375369268) (lf 747674508655378444) (lf 1138699)) (node (lf 95669055742090) (lf 1117024659184746608) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 8412616117599299239990) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 131949851967578) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 109960223342664) (lf 82469278236694) (lf 3422773267)) (node (lf 3959840787) (lf 900805694495195164) (lf 3959840787) (lf 3959840787)) (node (lf 6376087627) (lf 6040420410) (lf 6376087627) (lf 6376087627)) (node (lf 3309873) (lf 1130507970007253012) (lf 3309873) (lf 3309873))) (node (node (lf 87421711769747) (lf 131950724382826) (lf 855785095410728998) (lf 87421711769747)) (node (lf 16711622809) (lf 7379562415175108132908) (lf 16711622809) (lf 16711622809)) (node (lf 15906676933) (lf 8412724209487914467392) (lf 15906676933) (lf 15906676933)) (node (lf 3506533) (lf 138004682555430) (lf 3506533) (lf 3506533))) (node (node (lf 55528357404677) (lf 125354526933050) (lf 1071971073274806334) (lf 55528357404677)) (node (lf 15369576645) (lf 864790090541957172) (lf 15369576645) (lf 15369576645)) (node (lf 1666396739890462770) (lf 117656200593484) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125354526933003) (lf 7674521149379438624776) (lf 125354526933003) (lf 125354526933003)))))) (node (node (node (node (node (lf 155653) (lf 131951596797963) (lf 74771488571400) (lf 155653)) (node (lf 10773348927598900822020) (lf 105563317436480) (lf 936856480538820676) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 900818886621462580) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056419) (lf 131948912263244) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 1035926879402246196) (lf 792710506137124876) (lf 1155211)) (node (lf 26941055131661) (lf 7379472334386467536924) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 900819989488533558) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 1026943868799320160) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 117656804573260) (lf 1071971070590451734) (lf 14161191059)) (node (lf 12282388627) (lf 85767947386908) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 131948912148538) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 138004682407956) (lf 3473717) (lf 3473717))) (node (node (lf 86871821664394) (lf 9329164394) (lf 101166210547750) (lf 86871821664394)) (node (lf 1414164371814563866) (lf 864785693569187884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1612353544697692230) (lf 1026926275271098432) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3457383) (lf 1130514568553513002) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 85771235721244) (lf 7453277314084833198088) (lf 1204359)) (node (lf 125905692565637) (lf 1117002668952191048) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 98964502839348) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 126452293746764) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 1080963973643681803) (lf 7010456383720266088468) (lf 139275)) (node (lf 8707655931444491223180) (lf 8412526031313100505116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898670224) (lf 1026920777310224438) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326223) (lf 1117019159881777254) (lf 3326223) (lf 3326223))) (node (node (lf 99516339658901) (lf 9060728908) (lf 855768597501820954) (lf 99516339658901)) (node (lf 846776247694688404) (lf 1035913683048022044) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825364418591) (lf 123153758814266) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408193) (lf 1130494776270176282) (lf 3408193) (lf 3408193))) (node (node (lf 103364630315148) (lf 85772108382236) (lf 101166478983210) (lf 103364630315148)) (node (lf 106115691372719) (lf 94566456328236) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712081637) (lf 1026930672914759752) (lf 16712081637) (lf 16712081637)) (node (lf 3375481) (lf 138002669437008) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 936823494653034504) (lf 2483134469)) (node (lf 1368229) (lf 1080981568514555990) (lf 1368229) (lf 1368229)) (node (lf 99739700883462732043010058) (lf 1026919679543509044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 8855446079352376918102) (lf 2056429) (lf 2056429))) (node (node (lf 1433759) (lf 136348502523962) (lf 909808493555925012) (lf 1433759)) (node (lf 35737416605713) (lf 819740902544556060) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 9150620988537844842550) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 137997836664840) (lf 3211553) (lf 3211553))) (node (node (lf 100615582834835) (lf 7114276875) (lf 111063023042592) (lf 100615582834835)) (node (lf 100617327796375) (lf 1080949680932519964) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 8412616123096857378880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457353) (lf 16845832224) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 98966247669812) (lf 104465953390654) (lf 14966579351)) (node (lf 106115691421873) (lf 9150611975841031946284) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676909) (lf 1035937872303833160) (lf 15906676909) (lf 15906676909)) (node (lf 10201653259) (lf 138003608223814) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 1237127) (lf 1080958477897957420) (lf 693631313126834188) (lf 1237127)) (node (lf 1515657) (lf 125354526982244) (lf 1515657) (lf 1515657)) (node (lf 5436465227) (lf 7896071254737473241142) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 1080989262411497562) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 105562445430848) (lf 101165136658454) (lf 11879456909)) (node (lf 132503030833297) (lf 8412580074508629049372) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 1116998268757737530) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244331) (lf 137998105100300) (lf 3244331) (lf 3244331))) (node (node (lf 101165338640532) (lf 1035953267681312868) (lf 792723699068698660) (lf 101165338640532)) (node (lf 12416639129) (lf 8855256905078282829868) (lf 12416639129) (lf 12416639129)) (node (lf 15369789635) (lf 8412679173491640680512) (lf 15369789635) (lf 15369789635)) (node (lf 3277145) (lf 1130525563267301412) (lf 3277145) (lf 3277145))) (node (node (lf 11476967587) (lf 1035927980054724662) (lf 130855843856464) (lf 11476967587)) (node (lf 13624713411) (lf 8855256909476329340980) (lf 13624713411) (lf 13624713411)) (node (lf 16175177905) (lf 1117002666804592712) (lf 16175177905) (lf 16175177905)) (node (lf 109961364430920) (lf 5682263782215928414216) (lf 109961364430920) (lf 109961364430920))))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 6493992579054663139336) (lf 286731)) (node (lf 15369281699) (lf 105563317682240) (lf 122052099637318) (lf 15369281699)) (node (lf 12027736550504451858498) (lf 8412616116499787612212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1859763) (lf 1035951066443415628) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 98965375664180) (lf 936849886958714892) (lf 1155085)) (node (lf 1351104630041640972) (lf 8264916049926136627228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192777) (lf 1026920777310109750) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 9150666047623862812768) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 123151745384459) (lf 101165404782618) (lf 12013756563)) (node (lf 169328347856932) (lf 85769021128732) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 1080981565829988410) (lf 745501) (lf 745501)) (node (lf 3424567) (lf 1130494776001740822) (lf 3424567) (lf 3424567))) (node (node (lf 2214830107) (lf 136347898544139) (lf 882796791127900198) (lf 2214830107)) (node (lf 12953559197) (lf 7896107278036934131756) (lf 12953559197) (lf 12953559197)) (node (lf 16040911075) (lf 1035933474525855808) (lf 16040911075) (lf 16040911075)) (node (lf 3457387) (lf 138004682588202) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 85767946993675) (lf 882806691161735176) (lf 1335435)) (node (lf 56628540137507) (lf 123155503644748) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095304) (lf 8855401024664405458996) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781943) (lf 1117024657037197388) (lf 16577781943) (lf 16577781943))) (node (node (lf 1216014782356914186) (lf 105557411708939) (lf 765693303332274196) (lf 1216014782356914186)) (node (lf 11879702699) (lf 819740897981153308) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 100064014581814) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 1117024657439916144) (lf 3277077) (lf 3277077))) (node (node (lf 12147957909) (lf 1026938371845161046) (lf 1071971070858887194) (lf 12147957909)) (node (lf 30239992635415) (lf 85770363420700) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269340878) (lf 126450951569466) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 1130507970409906202) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 900814493675225132) (lf 936849889374634032) (lf 4228128799)) (node (lf 105565935550622) (lf 963864885371519020) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876169) (lf 1117002666804346952) (lf 1876169) (lf 1876169)) (node (lf 3473785) (lf 1130511271360757822) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 819749693805658123) (lf 8191291192222633558024) (lf 4630814725)) (node (lf 12416508041) (lf 125354526933082) (lf 12416508041) (lf 12416508041)) (node (lf 13624688778) (lf 900819985864540214) (lf 13624688778) (lf 13624688778)) (node (lf 1941693) (lf 1026938371241181270) (lf 1941693) (lf 1941693))) (node (node (lf 1187857) (lf 105562176585792) (lf 8191264177221939052564) (lf 1187857)) (node (lf 1369129474381414416) (lf 85767947239452) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232775720983) (lf 100064014712886) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178789) (lf 1130525561388253192) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 136347495645195) (lf 15973416992) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 810742496027377708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490641) (lf 900825487046672448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244363) (lf 138002668584992) (lf 3244363) (lf 3244363))) (node (node (lf 10625612834976808796176) (lf 1026919681288339508) (lf 936856486981271620) (lf 10625612834976808796176)) (node (lf 9445602264933595545776) (lf 1035922480751755308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080995317645164718) (lf 109959619231816) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 136348502523915) (lf 1130525565817438282) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1188989885118226436) (lf 819754091852234763) (lf 101164465258508) (lf 1188989885118226436)) (node (lf 58827831877675) (lf 126454038610022) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8486367065097252634678) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 1080990361923141722) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 963880277192015883) (lf 130854232965142) (lf 14027202705)) (node (lf 8855301943827497320592) (lf 864776898818342940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 109957203165242) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440941) (lf 138004682342412) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 101166076330020) (lf 50031738724379)) (node (lf 106115288703129) (lf 94563100737580) (lf 106115288703129) (lf 106115288703129)) (node (lf 1035953273856082082) (lf 1008911876090445888) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 138001058676774) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 100065759707190) (lf 882809985267433534) (lf 15235080355)) (node (lf 1017928978064244931) (lf 98961147248692) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141303419117745) (lf 117653784674380) (lf 141303419117745) (lf 141303419117745)) (node (lf 117657945825366) (lf 5682272789415183171592) (lf 117657945825366) (lf 117657945825366))))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 6494001586253917896712) (lf 548899)) (node (lf 12148121765) (lf 109961363947592) (lf 130855843070032) (lf 12148121765)) (node (lf 44535120453701) (lf 963869282075770932) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523817079) (lf 123153758814284) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 900819985864507403) (lf 855760900920426508) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 774704906270769180) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 963870381855916086) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244301) (lf 1080989262411546724) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 126450682920971) (lf 828753601236353050) (lf 29139004465171)) (node (lf 101716973740181) (lf 963856088204754972) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567305452923486236) (lf 126450683035706) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440955) (lf 1130507970141470742) (lf 3440955) (lf 3440955))) (node (node (lf 2214830093) (lf 864776900563173404) (lf 999890383050162214) (lf 2214830093)) (node (lf 1564735) (lf 900814490588217388) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 1080969471202246720) (lf 16711999717) (lf 16711999717)) (node (lf 3441009) (lf 1130514568956166192) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 1026906486007955484) (lf 999900281473581064) (lf 1597603)) (node (lf 1324114369164140578) (lf 131951596798028) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027399305) (lf 1035926877187555380) (lf 14027399305) (lf 14027399305)) (node (lf 206716307161176) (lf 1026938369496268886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 9328869434) (lf 828753600833699860) (lf 1433745)) (node (lf 11745452199) (lf 7896026204447548293148) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8855446061760190873654) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 1130488177992351752) (lf 3277079) (lf 3277079))) (node (node (lf 6641530511650192507012) (lf 117656804900950) (lf 91265370996768) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 8855446047466539712540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926440472734) (lf 136347495776314) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 1130517866014703642) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 1026915283241828396) (lf 936845484885590064) (lf 6375596059)) (node (lf 1581121) (lf 1080958476085837868) (lf 1581121) (lf 1581121)) (node (lf 2040009) (lf 8412679177889687191624) (lf 2040009) (lf 2040009)) (node (lf 3219847) (lf 138001460691006) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 900814492802809900) (lf 6272559594774731063308) (lf 13221568645)) (node (lf 11879620745) (lf 10201579610) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 1008906378532044854) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563509310) (lf 1080981566769725526) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957261) (lf 1008911878976176192) (lf 82469277925398) (lf 5435957261)) (node (lf 11879702701) (lf 85769020981276) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 900825483422728250) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 1130488178260787212) (lf 3309861) (lf 3309861))) (node (node (lf 7896026202252887867526) (lf 9329164378) (lf 107758045659168) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 810742499382820908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668560) (lf 1026926274868248640) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260753) (lf 1130496975964553252) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516225552) (lf 100065759150134) (lf 114361557975110) (lf 10625756967207516225552)) (node (lf 1153027620096901296) (lf 1116987274044571692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1974385) (lf 9150593976835685220424) (lf 1974385) (lf 1974385)) (node (lf 94568201642028) (lf 138004682899536) (lf 94568201642028) (lf 94568201642028)))) (node (node (node (lf 10268844169) (lf 98965106819124) (lf 76971719786508) (lf 10268844169)) (node (lf 10994736881380117200906) (lf 131951596798058) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040730831) (lf 900819986133090358) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 136347495776346) (lf 3293443) (lf 3293443))) (node (node (lf 5570207763) (lf 1026930675263766600) (lf 882787995034877974) (lf 5570207763)) (node (lf 3557187619) (lf 8265042150715703230492) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987498056) (lf 1117002666804314170) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211569) (lf 1130494775867523092) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 126452897759334) (lf 936838888352776228) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 1080958476085575724) (lf 12953526425) (lf 12953526425)) (node (lf 195719848296484) (lf 1080969471202115648) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 1130517866820010022) (lf 3391845) (lf 3391845))) (node (node (lf 1351717) (lf 117657945423930) (lf 999903577189695550) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7379562419573154644020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811091) (lf 117654858416204) (lf 811091) (lf 811091)) (node (lf 123155503964256) (lf 828744803935240200) (lf 123155503964256) (lf 123155503964256))))) (node (node (node (node (lf 1204357) (lf 864776899422322716) (lf 6494019600652427411464) (lf 1204357)) (node (lf 15369412773) (lf 1026930676404617288) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1035926877187440692) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800679) (lf 125352782102604) (lf 8523800679) (lf 8523800679))) (node (node (lf 702640716170477700) (lf 1008906381418037302) (lf 999876089399148556) (lf 702640716170477700)) (node (lf 130304007577741) (lf 7379508363183486566428) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 963870382929657910) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211535) (lf 1080990361923174502) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 131950724382796) (lf 909828290133966874) (lf 99516339626131)) (node (lf 103915996881045) (lf 8855401011470265925660) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 8456454202) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 1130525562327777302) (lf 3244351) (lf 3244351))) (node (node (lf 86321998758028) (lf 85772108251164) (lf 130853024497702) (lf 86321998758028)) (node (lf 69823350956063) (lf 1008900880974053420) (lf 69823350956063) (lf 69823350956063)) (node (lf 16175128777) (lf 1116998269160849472) (lf 16175128777) (lf 16175128777)) (node (lf 3359091) (lf 138004682637360) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 7674701293364533772296) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1008923974476496982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 98964502954036) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130745) (lf 117656200626262) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695883) (lf 126452897726522) (lf 101165002588180) (lf 1695883)) (node (lf 16040452263) (lf 8486322014807327686684) (lf 16040452263) (lf 16040452263)) (node (lf 1720516) (lf 8855464076158700388406) (lf 1720516) (lf 1720516)) (node (lf 3195163) (lf 1130496974085505032) (lf 3195163) (lf 3195163))) (node (node (lf 1252030385236402194) (lf 123154631229530) (lf 936845484885409824) (lf 1252030385236402194)) (node (lf 105015777091735) (lf 8855473069064303984668) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338129) (lf 900825483691229248) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 137999715434528) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 94568201568300) (lf 999895880608448560) (lf 10671579287)) (node (lf 175926223028256) (lf 8855446056262632734764) (lf 175926223028256) (lf 175926223028256)) (node (lf 199018785882154) (lf 9150548940839411433544) (lf 199018785882154) (lf 199018785882154)) (node (lf 3408255) (lf 1130525565414785092) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 675616914617319436) (lf 11074183301)) (node (lf 1351817) (lf 1080987066072694880) (lf 1351817) (lf 1351817)) (node (lf 5436448837) (lf 1116992771199549494) (lf 5436448837) (lf 5436448837)) (node (lf 17248952545) (lf 1080987063388209242) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288604689) (lf 1080969473014235200) (lf 828759098526138390) (lf 3288604689)) (node (lf 11879686289) (lf 864776895462899740) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 1008911876090232890) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260711) (lf 1130496974353940492) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462613) (lf 1080987063388209163) (lf 828753601907441700) (lf 101715094462613)) (node (lf 136901614297269) (lf 819749695282135084) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 1116998268757835840) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 1130511269615927332) (lf 3359063) (lf 3359063))) (node (node (lf 2885984291) (lf 963870386016665654) (lf 936859785516154954) (lf 2885984291)) (node (lf 5570601027) (lf 819754094268170292) (lf 5570601027) (lf 5570601027)) (node (lf 16175194321) (lf 8855464086054305038408) (lf 16175194321) (lf 16175194321)) (node (lf 10201022475) (lf 630578716770140168) (lf 10201022475) (lf 10201022475)))) (node (node (node (lf 106507) (lf 1008905281637974068) (lf 828755799320117260) (lf 106507)) (node (lf 94569476931722) (lf 131951596912752) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978771065200842) (lf 8486403093894271664182) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3449251) (lf 136347898544218) (lf 3449251) (lf 3449251))) (node (node (lf 5570256915) (lf 109960491778120) (lf 999881586957139990) (lf 5570256915)) (node (lf 12282405043) (lf 8855337961075482624028) (lf 12282405043) (lf 12282405043)) (node (lf 6376087579) (lf 123151745384506) (lf 6376087579) (lf 6376087579)) (node (lf 3326257) (lf 137998641971220) (lf 3326257) (lf 3326257))) (node (node (lf 711654513434574986) (lf 136348502524010) (lf 882806693175001126) (lf 711654513434574986)) (node (lf 9150449853405433594008) (lf 864785691555921964) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369543845) (lf 8486511185782886891584) (lf 15369543845) (lf 15369543845)) (node (lf 3539301) (lf 1130500274902138922) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275589) (lf 10201415738) (lf 999903577189843006) (lf 55528894275589)) (node (lf 13490495621) (lf 8412580087702768582708) (lf 13490495621) (lf 13490495621)) (node (lf 2056439) (lf 123151745499212) (lf 2056439) (lf 2056439)) (node (lf 125354527252580) (lf 675614716802023432) (lf 125354527252580) (lf 125354527252580)))))) (node (node (node (node (node (lf 286725) (lf 136349643497592) (lf 936823494652723208) (lf 286725)) (node (lf 10773348927599370608644) (lf 963875883574804544) (lf 114355115524166) (lf 10773348927599370608644)) (node (lf 56630687899719) (lf 7896107282434980642868) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 136347495645260) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 1080962874132037643) (lf 855785093665898508) (lf 1269899)) (node (lf 24741897609229) (lf 774704902915325980) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 963870381587398710) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 1035951066711900256) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 6040420363) (lf 999881586957287446) (lf 10403111059)) (node (lf 819754100241744018) (lf 1008892084881031196) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12765570287405265141786) (lf 136347495530554) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3506485) (lf 1130488178931875862) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 1117024658043895920) (lf 999900283486847014) (lf 1286173)) (node (lf 1414162721943142426) (lf 9150449846254446313516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1612353544697692198) (lf 8855464081656258527296) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359083) (lf 1130517867088445482) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335431) (lf 963856087935844363) (lf 7674638242969750470664) (lf 1335431)) (node (lf 125906229436549) (lf 109961364357192) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 963869282344288308) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130775) (lf 131948912394316) (lf 16712130775) (lf 16712130775))) (node (node (lf 253969) (lf 1080963975456096310) (lf 693635711173345300) (lf 253969)) (node (lf 8707709976289488486540) (lf 8855247889082935050268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855446076609906933904) (lf 1035927976699183158) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178773) (lf 1117024657037197418) (lf 3178773) (lf 3178773))) (node (node (lf 10537345173) (lf 117656804606038) (lf 8191210137324945391642) (lf 10537345173)) (node (lf 846777897163456660) (lf 85769021243420) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 105784551419033653416149022) (lf 1080989262411497530) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 1130496975293464602) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 1116978479696379932) (lf 1071961176327831594) (lf 1302559)) (node (lf 106115691372703) (lf 963864884297777196) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974501) (lf 1035937872303718472) (lf 1974501) (lf 1974501)) (node (lf 3408249) (lf 16845832280) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 85770362912779) (lf 74772696842248) (lf 4630618117)) (node (lf 12416589991) (lf 1117010365533585494) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 8855473082258443518004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 1008923972731666518) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 136348770959418) (lf 936830091722801172) (lf 1695903)) (node (lf 62126769446957) (lf 864776894657544220) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721043) (lf 1035927978309894198) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244321) (lf 1130514566271811592) (lf 3244321) (lf 3244321))) (node (node (lf 118207768879251) (lf 131950455947354) (lf 114361557975072) (lf 118207768879251)) (node (lf 105015642742935) (lf 1116978477951549468) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 8486403099391829803072) (lf 6510223393) (lf 6510223393)) (node (lf 3490121) (lf 138001460477984) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 963869286505037876) (lf 999903583229689918) (lf 14966841503)) (node (lf 106115691389105) (lf 1026915281496997932) (lf 106115691389105) (lf 106115691389105)) (node (lf 131957302001836) (lf 109958277054536) (lf 131957302001836) (lf 131957302001836)) (node (lf 105562176487435) (lf 16846274630) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 7453178237092054122508) (lf 1368199)) (node (lf 828759099600830600) (lf 1080989265095950436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 864791190053584950) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 1117018059967332442) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 109960223096904) (lf 936849887629803542) (lf 14026940557)) (node (lf 12953460881) (lf 8486367050803601473564) (lf 12953460881) (lf 12953460881)) (node (lf 135254360342678) (lf 105561572507706) (lf 135254360342678) (lf 135254360342678)) (node (lf 3309867) (lf 1130514566540247052) (lf 3309867) (lf 3309867))) (node (node (lf 101165338640520) (lf 125351439925259) (lf 792723700276658212) (lf 101165338640520)) (node (lf 16711622839) (lf 819749698637578284) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 963875880487796800) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 138004682539044) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 100065759543350) (lf 122058139484248) (lf 12013838499)) (node (lf 14161584323) (lf 819754096684089396) (lf 14161584323) (lf 14161584323)) (node (lf 132507057660081) (lf 109959619362888) (lf 132507057660081) (lf 132507057660081)) (node (lf 109961364463688) (lf 666607516339306504) (lf 109961364463688) (lf 109961364463688))))) (node (node (node (node (lf 548875) (lf 810733703893778460) (lf 738665110377365512) (lf 548875)) (node (lf 99517413499043) (lf 1080969473886650432) (lf 15972630598) (lf 99517413499043)) (node (lf 12027736550504854519879) (lf 8486403092794760036404) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1728691) (lf 123152416637004) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 101164465717260) (lf 42334217805837)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1035927976699068470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 1080987064327864416) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 123154631229516) (lf 855768595756744730) (lf 14161240211)) (node (lf 169328347856916) (lf 1080949679992700956) (lf 169328347856916) (lf 169328347856916)) (node (lf 794701) (lf 117656200593466) (lf 794701) (lf 794701)) (node (lf 3522871) (lf 1130496975025029142) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 774704908015599644) (lf 882796792335859750) (lf 15944730714125)) (node (lf 12685058221) (lf 900814489514475564) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 8855473088855513284672) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 138001058758704) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 85771235835932) (lf 101164197134344) (lf 1597579)) (node (lf 161631833481250) (lf 125354526933068) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027399365) (lf 963869284760207412) (lf 14027399365) (lf 14027399365)) (node (lf 16577650871) (lf 131949851967564) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 105562444922938) (lf 855765297221861396) (lf 1187979)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078690807826) (lf 8412724203990356328502) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293461) (lf 1130480481410842632) (lf 3293461) (lf 3293461))) (node (node (lf 10537312389) (lf 1035945571099918422) (lf 999883785980543002) (lf 10537312389)) (node (lf 34638307581975) (lf 8412724189696705167388) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1080990361923141690) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178821) (lf 1130511268944838682) (lf 3178821) (lf 3178821))) (node (node (lf 6375612447) (lf 963864888458526764) (lf 101166881636400) (lf 6375612447)) (node (lf 105565935485086) (lf 963864886713696300) (lf 105565935485086) (lf 105565935485086)) (node (lf 16712081609) (lf 109959619117128) (lf 16712081609) (lf 16712081609)) (node (lf 3506553) (lf 138001460543550) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 94561892663307) (lf 1071971069650927624) (lf 9463472261)) (node (lf 1515687) (lf 10201415770) (lf 1515687) (lf 1515687)) (node (lf 113263322349706) (lf 100060658876470) (lf 113263322349706) (lf 113263322349706)) (node (lf 140754267504828) (lf 1035945570495938646) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1140957193) (lf 105558217064459) (lf 999880487445659668) (lf 1140957193)) (node (lf 1369155862660481040) (lf 1008892084880883740) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 48934106488855) (lf 9150666024534118629430) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195173) (lf 138004682309640) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 136348770959450) (lf 999903577189629984) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668560) (lf 963875879145537600) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178833) (lf 138003608223776) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 1035926880543096884) (lf 107764488273988) (lf 10625756950164884652048)) (node (lf 1153027620231151800) (lf 1080958476085968940) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957436039342) (lf 8412724213885960978504) (lf 131957436039342) (lf 131957436039342)) (node (lf 9060728843) (lf 138004682850378) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 1188989885118226436) (lf 819754097556504628) (lf 855760899175350284) (lf 1188989885118226436)) (node (lf 10994520700901422022666) (lf 1080990364607578214) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989319) (lf 864791191127326774) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 1117019159478976602) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 109960223211592) (lf 855766397270605846) (lf 1204243)) (node (lf 1466419) (lf 900805692481929244) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1008916274136809530) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457325) (lf 1130485979774369812) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 125353386295396) (lf 1071961175925178404) (lf 50031738740763)) (node (lf 136902151184565) (lf 94564040261676) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 1026926274868363328) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 1130507971215212582) (lf 3490145) (lf 3490145))) (node (node (lf 12013887651) (lf 105563317338170) (lf 882809986475393086) (lf 12013887651)) (node (lf 1613893) (lf 98962086772788) (lf 1613893) (lf 1613893)) (node (lf 9445818464107209818288) (lf 1008923970718318668) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 117657945858134) (lf 675614713043927048) (lf 117657945858134) (lf 117657945858134))))) (node (node (node (node (lf 9518817198302440800260) (lf 819740903416971292) (lf 828753600028393480) (lf 9518817198302440800260)) (node (lf 11611185285) (lf 963880281621315656) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 98962086920244) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 125351439925324) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 100064618446902) (lf 882782497476739084) (lf 95118293082253)) (node (lf 130303739125925) (lf 6715425576528734748700) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353743) (lf 8265105215404137693238) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260685) (lf 125352782151780) (lf 3260685) (lf 3260685))) (node (node (lf 10182836931262867980292) (lf 7114162187) (lf 828755800259641370) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 8412679153700431380508) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7114276922) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 137998776188950) (lf 3473723) (lf 3473723))) (node (node (lf 1946329101) (lf 900805697582202908) (lf 936839987864404006) (lf 1946329101)) (node (lf 35738356244535) (lf 900814491930394668) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023753) (lf 1116998268758081600) (lf 15504023753) (lf 15504023753)) (node (lf 3457393) (lf 1130517867491098672) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658555403) (lf 130854232850440) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 136349643374668) (lf 12282290339) (lf 12282290339)) (node (lf 114362699776136) (lf 98963160776756) (lf 114362699776136) (lf 114362699776136)) (node (lf 25233924214) (lf 1035945568885227606) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695889) (lf 123154362794042) (lf 7674593213570546450452) (lf 1695889)) (node (lf 12819226795) (lf 819740900128636956) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1008906380545622070) (lf 14430134467) (lf 14430134467)) (node (lf 3293463) (lf 137997836353544) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 117656200593419) (lf 909820588183601184) (lf 1237015)) (node (lf 11437512784544503578646) (lf 9150593952646429409308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609909481630) (lf 8456585274) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 137999044771866) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 1035922482496585772) (lf 96762929397808) (lf 4228112407)) (node (lf 35738356162593) (lf 1116987273641672748) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117024664420122824) (lf 8486466154184659615816) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3416479) (lf 1130525565012131902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 94567060308012) (lf 7010429357724455305228) (lf 10000375941)) (node (lf 1450149) (lf 1026943870544150624) (lf 1450149) (lf 1450149)) (node (lf 5167996997) (lf 1026920777309962294) (lf 5167996997) (lf 5167996997)) (node (lf 17249018097) (lf 1026943867054456922) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214731785) (lf 105560230330379) (lf 738672808166719510) (lf 2214731785)) (node (lf 12953460911) (lf 1080949679992553500) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 105558217064506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162407) (lf 137998104789004) (lf 3162407) (lf 3162407))) (node (node (lf 7896026205551489900678) (lf 1026943869403299936) (lf 5906153504) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 819749694074175532) (lf 106115288719541) (lf 106115288719541)) (node (lf 17181712592) (lf 1035933474257207360) (lf 17181712592) (lf 17181712592)) (node (lf 3342673) (lf 1130500274499485732) (lf 3342673) (lf 3342673))) (node (node (lf 10625756967207516209168) (lf 864791194214334518) (lf 12348751942) (lf 10625756967207516209168)) (node (lf 1597507) (lf 7379517383576880857140) (lf 1597507) (lf 1597507)) (node (lf 24696987728) (lf 1008916276150272072) (lf 24696987728) (lf 24696987728)) (node (lf 94568200896523) (lf 16846274648) (lf 94568200896523) (lf 94568200896523)))) (node (node (node (lf 13490135177) (lf 98961147199499) (lf 738667310608580620) (lf 13490135177)) (node (lf 783720904639398026) (lf 136349643374698) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 7896107283534492270646) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 8456585306) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 1026930675532202056) (lf 882787996242837526) (lf 1812127763)) (node (lf 3557187603) (lf 8412616103305648078876) (lf 3557187603) (lf 3557187603)) (node (lf 1549291054346977352) (lf 109959619084346) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244337) (lf 1130496974890811412) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 1117019160485757030) (lf 828755801064947750) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 1116987273641410604) (lf 16711688377) (lf 16711688377)) (node (lf 15369789637) (lf 1116998268757950528) (lf 15369789637) (lf 15369789637)) (node (lf 3424613) (lf 137999850078246) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275619) (lf 10201284666) (lf 936853182003937342) (lf 55528894275619)) (node (lf 13490495683) (lf 864790089602433076) (lf 13490495683) (lf 13490495683)) (node (lf 811059) (lf 1080981565829988428) (lf 811059) (lf 811059)) (node (lf 123155503997024) (lf 7231799291609604079624) (lf 123155503997024) (lf 123155503997024))))) (node (node (node (node (lf 1335429) (lf 864776894657298443) (lf 7453250292487068925960) (lf 1335429)) (node (lf 15369281669) (lf 1035937875659374664) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 98963160662068) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800663) (lf 126450951569484) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 1026920779659116598) (lf 5682272796012252938260) (lf 774698310208405636)) (node (lf 130303739076749) (lf 810733699934355484) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670280) (lf 8855401025763917086774) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3244303) (lf 126452293779558) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 136348502523980) (lf 101165405241370) (lf 10537312403)) (node (lf 846777897163571364) (lf 963856090620674076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364451415) (lf 1026943867054456890) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 138004682424342) (lf 3277119) (lf 3277119))) (node (node (lf 103364630364308) (lf 1008892088639291420) (lf 828759099868315690) (lf 103364630364308)) (node (lf 69823216705591) (lf 1026915279751970860) (lf 69823216705591) (lf 69823216705591)) (node (lf 1974503) (lf 963880277192048712) (lf 1974503) (lf 1974503)) (node (lf 3391859) (lf 138001461477438) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 1080949679992307723) (lf 855758701897170952) (lf 2483101701)) (node (lf 11879637157) (lf 1026938372986011734) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 8412724202890844700724) (lf 58829979623499) (lf 58829979623499)) (node (lf 17249018041) (lf 8412724221582542372950) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302663) (lf 7114014731) (lf 999900282278887444) (lf 1302663)) (node (lf 16040583343) (lf 819740901202378780) (lf 16040583343) (lf 16040583343)) (node (lf 1720468) (lf 1026920779055136822) (lf 1720468) (lf 1720468)) (node (lf 3244315) (lf 1130500272620437512) (lf 3244315) (lf 3244315))) (node (node (lf 1252047977422446610) (lf 125353654517850) (lf 96762929217568) (lf 1252047977422446610)) (node (lf 135802505339063) (lf 1035913684658733084) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338081) (lf 7896107289032050409536) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 137999849668640) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 98966247522356) (lf 104465953243198) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1008900882987483180) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630361895557480490) (lf 963880279876485192) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 138004682801220) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 675616915825278988) (lf 13221666949)) (node (lf 12416589961) (lf 1117015863091724384) (lf 12416589961) (lf 12416589961)) (node (lf 44535388872717) (lf 100064014319670) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952513) (lf 1117015860944044122) (lf 17248952513) (lf 17248952513))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 792716002487304214) (lf 5436088337)) (node (lf 16174686381) (lf 7896071240443822080028) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 1026926274868150330) (lf 135804653068439) (lf 135804653068439)) (node (lf 3309863) (lf 1130500272888872972) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 1117015861950873696) (lf 828755800930730020) (lf 101715094446217)) (node (lf 12953526455) (lf 7896026213243641315372) (lf 12953526455) (lf 12953526455)) (node (lf 6778806339) (lf 105561572606016) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 137999715713060) (lf 3424599) (lf 3424599))) (node (node (lf 3422855203) (lf 100065759412278) (lf 111063023157322) (lf 3422855203)) (node (lf 5033746499) (lf 8264961099116549947444) (lf 5033746499) (lf 5033746499)) (node (lf 16175194289) (lf 9150611991234194735176) (lf 16175194289) (lf 16175194289)) (node (lf 10201686074) (lf 7231754255613330292744) (lf 10201686074) (lf 10201686074)))) (node (node (node (lf 221195) (lf 1026919680147488820) (lf 7453250294686092181516) (lf 221195)) (node (lf 95668988559498) (lf 136349643423864) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 900819988146356278) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 8486529217773582450784) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 1080973870792310856) (lf 130851950608406) (lf 10134659219)) (node (lf 12148170915) (lf 9150485866255372320796) (lf 12148170915) (lf 12148170915)) (node (lf 6107586635) (lf 125351037075514) (lf 6107586635) (lf 6107586635)) (node (lf 3375413) (lf 1130514567077117972) (lf 3375413) (lf 3375413))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 101166210400294) (lf 711654513434574986)) (node (lf 34638576050203) (lf 7896071249239915102252) (lf 34638576050203) (lf 34638576050203)) (node (lf 1062975421309026468) (lf 1008911876761583680) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359079) (lf 138001058709546) (lf 3359079) (lf 3359079))) (node (node (lf 10773132750418740527108) (lf 136349643374650) (lf 130854635110462) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 8486367063997741006900) (lf 15369543813) (lf 15369543813)) (node (lf 2023651) (lf 125351037190220) (lf 2023651) (lf 2023651)) (node (lf 126454038847590) (lf 8191029983444245594120) (lf 126454038847590) (lf 126454038847590)))))) (node (node (node (node (node (lf 548869) (lf 10201653374) (lf 74772696530952) (lf 548869)) (node (lf 11611185315) (lf 1026926278358106176) (lf 999913472794427462) (lf 11611185315)) (node (lf 12027664488512367419458) (lf 900818887560986676) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2056371) (lf 8456454220) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 1116991672695062580) (lf 101164465569804) (lf 1400971)) (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 100061598548022) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 1035951068054077536) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 9328869452) (lf 130851950755862) (lf 12013723795)) (node (lf 1482805) (lf 1026906483658948636) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 8456339514) (lf 794715) (lf 794715)) (node (lf 3522869) (lf 137998775877654) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 131950456062064) (lf 130854233096230) (lf 18143888236565)) (node (lf 12953559221) (lf 864785694911365164) (lf 12953559221) (lf 12953559221)) (node (lf 13208400238163494748198) (lf 9150611986836148224064) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 138000118513706) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597575) (lf 963856091493089308) (lf 792708307113869320) (lf 1597575)) (node (lf 8412526040113556504708) (lf 117657945423948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 8265105214304626065460) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16712130743) (lf 136347495776332) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 1116992772206690358) (lf 693635712381304852) (lf 253963)) (node (lf 8707709974640019669132) (lf 9150395794262824747036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898621072) (lf 1080963973643976758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195157) (lf 131949851967594) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190661) (lf 1008923973335646294) (lf 1071961175254089754) (lf 99516071190661)) (node (lf 1499191) (lf 1080949679992815644) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 1117018059967332410) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473729) (lf 1130500273828397082) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 85772108546076) (lf 7453367404769078444074) (lf 2214846491)) (node (lf 864796144030826654) (lf 8265105209906579554348) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711983305) (lf 109958276939848) (lf 16711983305) (lf 16711983305)) (node (lf 3424633) (lf 138003608961118) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 85771236130844) (lf 999873890375745544) (lf 2483200005)) (node (lf 11879637129) (lf 117657945751638) (lf 11879637129) (lf 11879637129)) (node (lf 113263322349706) (lf 1035926878798266420) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105581) (lf 1026938369899003990) (lf 2105581) (lf 2105581))) (node (node (lf 1695919) (lf 8456192011) (lf 81369766608916) (lf 1695919)) (node (lf 62125695672337) (lf 900805692213379100) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 1080963973644107830) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277089) (lf 1130517864806744072) (lf 3277089) (lf 3277089))) (node (node (lf 100615985504407) (lf 131950724382810) (lf 12348751904) (lf 100615985504407)) (node (lf 135802505322647) (lf 810742494819418156) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 900825485704495168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 16844898336) (lf 3162443) (lf 3162443))) (node (node (lf 999903581552459926) (lf 98966247784500) (lf 130854635896894) (lf 999903581552459926)) (node (lf 141300197744817) (lf 1035922479409578028) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957436235982) (lf 1080973869248626760) (lf 131957436235982) (lf 131957436235982)) (node (lf 117656804573195) (lf 1130517869235929162) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1122313) (lf 94566456066059) (lf 693631314334793740) (lf 1122313)) (node (lf 1400875) (lf 1117018062114979940) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8265006136212335362102) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 125352782102618) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 109960491532360) (lf 101165136805910) (lf 11879456905)) (node (lf 16174817457) (lf 864776897476165660) (lf 16174817457) (lf 16174817457)) (node (lf 135254830145686) (lf 109956263641146) (lf 135254830145686) (lf 135254830145686)) (node (lf 3375405) (lf 1130517865075179532) (lf 3375405) (lf 3375405))) (node (node (lf 101165338624136) (lf 1080989262411497483) (lf 101166076182564) (lf 101165338624136)) (node (lf 136901614297241) (lf 864785690750566444) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007363) (lf 8855401031261475225664) (lf 15504007363) (lf 15504007363)) (node (lf 3178845) (lf 1130496976098770982) (lf 3178845) (lf 3178845))) (node (node (lf 15235063971) (lf 1080963976328511542) (lf 15973417048) (lf 15235063971)) (node (lf 15235326147) (lf 864790088797077556) (lf 15235326147) (lf 15235326147)) (node (lf 17248952529) (lf 9150666034429723279432) (lf 17248952529) (lf 17248952529)) (node (lf 10201653324) (lf 7674512142180183867400) (lf 10201653324) (lf 10201653324))))) (node (node (node (node (lf 286739) (lf 810733698323546123) (lf 738665111585325064) (lf 286739)) (node (lf 125905692565667) (lf 1116998270905679936) (lf 1071971074080112714) (lf 125905692565667)) (node (lf 12027736550504854511682) (lf 8855337974269622157364) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126035161941164210) (lf 1080987063388209228) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 80999653353768227677749252) (lf 864791193341919286) (lf 855760899712466956) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8486276978811053899804) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 100062672289846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 1035953265735155812) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 125353386082380) (lf 84667093221402) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1116978477548535836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794653) (lf 123151745499194) (lf 794653) (lf 794653)) (node (lf 3359035) (lf 1130500273559961622) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 810733705034629148) (lf 936839987327451174) (lf 18143888187405)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 9150620994035402981440) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 1130507971886301232) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 1008892084880637963) (lf 936849886690279432) (lf 1335443)) (node (lf 161635054706722) (lf 126454038577228) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912455598217) (lf 1008905279020679220) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117028512710705334) (lf 136347898544204) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187975) (lf 109960223064122) (lf 81368558338068) (lf 1187975)) (node (lf 12819243183) (lf 7379517370382741323804) (lf 12819243183) (lf 12819243183)) (node (lf 1761491) (lf 8486511180285328752694) (lf 1761491) (lf 1761491)) (node (lf 3162391) (lf 1130484879457419272) (lf 3162391) (lf 3162391))) (node (node (lf 12147990677) (lf 1080981567373705302) (lf 90165859352608) (lf 12147990677)) (node (lf 65425170161687) (lf 8486511165991677591580) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269340830) (lf 1117019159478976570) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227973) (lf 137999044624410) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 94568201273388) (lf 1071961176730484784) (lf 2080595991)) (node (lf 864796144030826654) (lf 1008900880974168108) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040049) (lf 963880277460566088) (lf 2040049) (lf 2040049)) (node (lf 3539321) (lf 1130514569895690302) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 864785695783780396) (lf 999873890375893000) (lf 10000343173)) (node (lf 1368201) (lf 131951596798042) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 963870381587251254) (lf 44535388921925) (lf 44535388921925)) (node (lf 210015244697694) (lf 1080981565830152278) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 2214731789) (lf 105562445021248) (lf 828747003898052630) (lf 2214731789)) (node (lf 11216124835161333661712) (lf 1026906483658801180) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 47834326425623) (lf 1080963974583681078) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227941) (lf 1130484879725854732) (lf 3227941) (lf 3227941))) (node (node (lf 6715326495144419672198) (lf 9060728922) (lf 130854634897440) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 810742496966901804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313232) (lf 105559156686912) (lf 15101313232) (lf 15101313232)) (node (lf 3211601) (lf 16846274592) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516225564) (lf 98966247915572) (lf 130855038550084) (lf 10625756967207516225564)) (node (lf 1153027620231151792) (lf 94566456573996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1080995317645164718) (lf 8486511190180933402696) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85772108619804) (lf 138002668650576) (lf 85772108619804) (lf 85772108619804)))) (node (node (node (lf 145140366835721) (lf 864790088797028363) (lf 76970511826956) (lf 145140366835721)) (node (lf 10994736873683535806474) (lf 1117019161626607718) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448523) (lf 8855301946572114755638) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 126452293746778) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 109960491647048) (lf 855766398478565398) (lf 1543675923)) (node (lf 3691421747) (lf 7896107269240841109532) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 1026930672914726970) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 137998641659924) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 125352782102539) (lf 936838887815823396) (lf 50031738707987)) (node (lf 12416622745) (lf 1035922479140782124) (lf 12416622745) (lf 12416622745)) (node (lf 195719848542276) (lf 1035933474257322048) (lf 195719848542276) (lf 195719848542276)) (node (lf 3514795) (lf 137999849930790) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 109961363914810) (lf 936853181466984510) (lf 15235113123)) (node (lf 55530505150531) (lf 1008905279020417076) (lf 55530505150531) (lf 55530505150531)) (node (lf 974947) (lf 1026938369496236108) (lf 974947) (lf 974947)) (node (lf 10201653338) (lf 6051207670890045292552) (lf 10201653338) (lf 10201653338))))) (node (node (node (node (lf 1106053) (lf 85765799510027) (lf 747672309632122888) (lf 1106053)) (node (lf 15369347237) (lf 109961364062280) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1008905279020564532) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 1080989262411497548) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 100064886997046) (lf 76971720097804) (lf 95118293049477)) (node (lf 130303739125901) (lf 810733698726395932) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 8412679167994082541622) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326221) (lf 1080989263351119972) (lf 3326221) (lf 3326221))) (node (node (lf 1243008891726479364) (lf 9329000524) (lf 7453250302382673575962) (lf 1243008891726479364)) (node (lf 103916265447573) (lf 8486466129995403804700) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690034775) (lf 131948912263226) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 1130514567211335702) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 85772108136476) (lf 1071971071664193574) (lf 86322065875085)) (node (lf 69823350956091) (lf 963864884029259820) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 105561572851776) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 138000521166896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 1026906486276390940) (lf 7231979435594699227144) (lf 1089541)) (node (lf 12282355879) (lf 10201579596) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 1080962874132348980) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 1080981565830021206) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302667) (lf 125351036928011) (lf 7453250299084138692628) (lf 1302667)) (node (lf 16040452267) (lf 8264961085922410414108) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8486529194683838267446) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 1130493675550572552) (lf 3326231) (lf 3326231))) (node (node (lf 47832446984211) (lf 117657073336406) (lf 101166881308704) (lf 47832446984211)) (node (lf 101717107957911) (lf 1008892086894460956) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1117024657037197370) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 1130525562596212762) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 94568201404460) (lf 999895880608301104) (lf 6375596055)) (node (lf 1441187619047604256) (lf 94566456442924) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 199018786078794) (lf 963880278534307912) (lf 199018786078794) (lf 199018786078794)) (node (lf 3359103) (lf 138004682752062) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 94567328743468) (lf 666609715362562060) (lf 11074117765)) (node (lf 12416491657) (lf 1035951069798908000) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 1035927976698921014) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018081) (lf 1035951066443415642) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 105562445267008) (lf 828753600967917590) (lf 3288473609)) (node (lf 132504104607919) (lf 85770363158556) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 963875879145439290) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 1130493675819008012) (lf 3211559) (lf 3211559))) (node (node (lf 7896026205551422750854) (lf 1035951068658057312) (lf 114355115524128) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 7084369473998944649260) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 105560230428736) (lf 1859683) (lf 1859683)) (node (lf 3162451) (lf 138001058660388) (lf 3162451) (lf 3162451))) (node (node (lf 1335331) (lf 900819991233364022) (lf 122058139484230) (lf 1335331)) (node (lf 4765294659) (lf 819754093328646196) (lf 4765294659) (lf 4765294659)) (node (lf 24696987696) (lf 8486529204579442917448) (lf 24696987696) (lf 24696987696)) (node (lf 100065759780918) (lf 138004683014238) (lf 100065759780918) (lf 100065759780918)))) (node (node (node (lf 7379382255801213173892) (lf 98965375254580) (lf 828753600296828940) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 10201579626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8265042165009354391606) (lf 16040714443) (lf 16040714443)) (node (lf 3326211) (lf 1117024657037197402) (lf 3326211) (lf 3326211))) (node (node (lf 3422740499) (lf 1035937874518523976) (lf 936831191234428950) (lf 3422740499)) (node (lf 3959873587) (lf 8486403079600620503068) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510664) (lf 117653516156986) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260721) (lf 1130500273425743892) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 126452897923174) (lf 828759099599880230) (lf 85232590957989897410068490)) (node (lf 136902151184537) (lf 94566456180780) (lf 136902151184537) (lf 136902151184537)) (node (lf 125909316706469) (lf 105561572720704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 1130525563401519142) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 123155503644730) (lf 8191291221909447508030) (lf 55528894341157)) (node (lf 15369543875) (lf 7896071253637961613364) (lf 15369543875) (lf 15369543875)) (node (lf 679987) (lf 1117010363385823308) (lf 679987) (lf 679987)) (node (lf 125354527219812) (lf 675614715594063880) (lf 125354527219812) (lf 125354527219812))))) (node (node (node (node (lf 1597573) (lf 864776899690758172) (lf 7231916385199915925512) (lf 1597573)) (node (lf 99517413499013) (lf 109961364193352) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1080962874132234292) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800631) (lf 1080990361923141708) (lf 8523800631) (lf 8523800631))) (node (node (lf 774704907479523466) (lf 1035927978913873974) (lf 8191029990041315360788) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 810733700873879580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 963870384271835190) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 9150666050922397696102) (lf 3260687) (lf 3260687))) (node (node (lf 12147925139) (lf 136347495530507) (lf 999900282681540634) (lf 12147925139)) (node (lf 846777897163571348) (lf 1008892084881145884) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364451407) (lf 123152416636986) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 137999044313114) (lf 3350935) (lf 3350935))) (node (node (lf 103364630364300) (lf 1026906487148806172) (lf 792726998811541546) (lf 103364630364300)) (node (lf 69823216705567) (lf 1035922479140929580) (lf 69823216705567) (lf 69823216705567)) (node (lf 2040039) (lf 109957203198024) (lf 2040039) (lf 2040039)) (node (lf 3424627) (lf 16845832262) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 1080949681804935196) (lf 1071961174046130184) (lf 4630585349)) (node (lf 12416508069) (lf 1035945572240769110) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 9150593965840568942644) (lf 58829979639883) (lf 58829979639883)) (node (lf 140754200477880) (lf 8486511197877514797142) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1433735) (lf 9329000506) (lf 855765298966937620) (lf 1433735)) (node (lf 8781505959783715651750) (lf 8855256896282189807644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14094467220) (lf 1035927976967716918) (lf 14094467220) (lf 14094467220)) (node (lf 3293467) (lf 138001058430984) (lf 3293467) (lf 3293467))) (node (node (lf 1252047979033116695) (lf 126450683035659) (lf 104465953177632) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 1080949679992946716) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 900825484630753344) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 138000118136864) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 864790094702706740) (lf 909831590682116158) (lf 14966579355)) (node (lf 175926222913568) (lf 1026915280154820652) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 1008916274136957000) (lf 16175177957) (lf 16175177957)) (node (lf 3473791) (lf 138002265882694) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 94567328989228) (lf 6272586616372495335436) (lf 13221798021)) (node (lf 1515697) (lf 123155503890528) (lf 1515697) (lf 1515697)) (node (lf 5436448781) (lf 7379562420672666271798) (lf 5436448781) (lf 5436448781)) (node (lf 17248821441) (lf 123153758814298) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 105562176995392) (lf 792716003695263766) (lf 5436219409)) (node (lf 106114751766673) (lf 864776896402423836) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830145746) (lf 1035933474257109050) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326247) (lf 138001058463756) (lf 3326247) (lf 3326247))) (node (node (lf 828746454143238280) (lf 123154363039840) (lf 765702101304426532) (lf 828746454143238280)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181492323) (lf 963875879414054976) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 1130514568150859812) (lf 3178841) (lf 3178841))) (node (node (lf 2886000675) (lf 1008906382290452534) (lf 130855441203274) (lf 2886000675)) (node (lf 5570650179) (lf 8412535051706494795828) (lf 5570650179) (lf 5570650179)) (node (lf 132507191877809) (lf 1026930674659786824) (lf 132507191877809) (lf 132507191877809)) (node (lf 105563317919808) (lf 630578719320277000) (lf 105563317919808) (lf 105563317919808)))) (node (node (node (lf 352267) (lf 1026919677798285323) (lf 765688908372852748) (lf 352267)) (node (lf 1417261) (lf 6715389547731715719196) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 8855337975369133785142) (lf 62127843434573) (lf 62127843434573)) (node (lf 3547567) (lf 8855464099248444571744) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 936831191771381782) (lf 10403094675)) (node (lf 12148170899) (lf 900805695837372444) (lf 12148170899) (lf 12148170899)) (node (lf 6107586587) (lf 126450682921018) (lf 6107586587) (lf 6107586587)) (node (lf 3391797) (lf 1130517865612050452) (lf 3391797) (lf 3391797))) (node (node (lf 86871888846986) (lf 9060728938) (lf 909828290939273254) (lf 86871888846986)) (node (lf 1414164371814629418) (lf 864785692495446060) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 8855446067257749012544) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 1130507971483648042) (lf 3408231) (lf 3408231))) (node (node (lf 10773348927599370608674) (lf 10201579578) (lf 1071978769856315454) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 864790091615698996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023635) (lf 126450683035724) (lf 2023635) (lf 2023635)) (node (lf 10201686122) (lf 6493947543058389352456) (lf 10201686122) (lf 10201686122)))))))
set_option maxRecDepth 524288 in
private def p35146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c97582a525df0aa4976c1e304f94bae1d580b101660eb416f8f9b076602d4056827f01ca11247e98f4f1f9a4aec04092a8a5d31ec439a52e78f661a6a1d5c3ab1f514b9636081cc8cd303d4334529d8c8a190494e52e3875a03241d98461039602ac970d2ab0d814b6e042817ea54f4a9c0c480831dd54a8630385fb00c601941a792a08757202c7c58f4f07563e6c1e283a9064e0ce47bc81df04a209741168f651d9a1b5401e80d525ab199434180688757202c7c583ab05023d941418eeb00ae020c96a8f4f2576095c76692db030a0264058929f02fe0c9c19d83391e723c747bc80f525bf077c96452db81b64aec03f92db038a07040de8fd71e3a3ce495192dd81ea02ac334c6990d361a7433286690cda1b0435d86b1039a05cc28b813ca5b701fc1d883ad06720ecc7bc81df25ad4b660de9294a5ab0eac4058f8b00fe02cc05c82b9055e3de47cd81df05020a0c7b28eeb00ae02640c292d507520ecc7a792d704ae3b3296bc0db2576072c36086c50cca19b434c86d50d0e02ac117806f08063f1296ac80b1f160eac1578f9b05023d9415c8f7903be0c9c19d8f1d04ae3b347a792d3845a1b54332868301ae4aec96492d1800601a2964c13b045a4ace359878d0db52e9e09d8069174b1abc434c7b10d05216636186718f661a9a1d5c67110d221641d483ab0ce221a442c83ad05720ea430385fb069e0d8c4d748698c0a17ec0e281c11fae21a478e48598766202c7c5867110b24af403f92b290d33f1427484d3174919c695e880b1f1601fc3388869174e4b241d992b3a5aa4aca964c3a90756202c7c58671174e0eb415c83a90c0e17ec1a7836313754b063dc879a974f18142fd81c503823f5c78e8ba71f894ace95992bf878a3ea2959c3b310163e2c95e807f1f364acc0e28fd71e9e4a8c06d92b0a5671914320929187622eb61ae83d2974f13a42698bac9017021c95f4671974e0ecc3389291257a01fc9598fd7101602cc05c92d2901701fc1d9806307620c9c1a28f7903be08b436a86d90cca19b4378869d10163e6c96482ca90174af41728f4f101603242308471015603747e9480b9e9e191404180851dd6067c79c818910154ace03f867100c64a4495e92a325820ec419383451ef2077c11686d90cda1a7405580cb1e9e033c06e8eeb1fa6020c95980c91e7211bc2818fcca593032c7cd80d101ae3bac7668083009a0272960c0b9018e4acc9644ba7a58219c694892bd1e3a2e9c7eb8671075a031c15a85351f16130c96880ed01ea4a5a338d291257a0ecc96b80b30172031c15782b51f363e2c03f8670a5af4a4496c524d811249325d3cf1d25224af428e8ba70102140c79c808503064afc0768f8b25a20ecc96b92d987620d747d452d7810a4af496ac0b325a7031c15786711f354b461d483ad064e0ae40a08f79259f1ad40ef822d259b19d436e4ba78a32147428a92910c8218142fd8fcd011213a45d384fb1e72060c018844d259711bc2a952c99e724b1e28184491f994b163dd87878f6a1e1a961c6dd015619d435052c187560ea295fc2b504f14af67a792bb834a069c0d48f391e3a4ae604292b2a56f077c11652b587563c72959c105030519c63388f4ea5630b2c957c0ab255b1bc4955c7b10d314aa606f82cb0de2199434c80ab08ca3f12338c0db05961bc437b86650ce21a6436380ab25463f5c298853703a20614953817f1e714a9e0c2818703123c0c77592a580aa0262951c46d1f894a8605e80bf07614a7e058879581660ec233ec67d0f294a7605980e725370f4c1d652998c261a0432852979e724a560428182a457184c915529386723ea21d5c33b1f510ea61d580c307514a460e281bd1fae13ec79c470d857a174406283ac8cff19fc386528fa4ee1a0634087b6a51b05241a7528b82220582944c6130ca5499e933870ea50f0c34942c7a50dff1ed437f467b8f4e19ec39283b88d031a043d1863689ab188420284d4a5070bec18f528182220c321b0c6270cb20d8431f527f8c2618da93ed24f006949ee3408720a4f312bc93a52778c3e194a93ac12f097949ce1dd83350e421c263dc8708a4e304940ce526f895e49b609284bca4d71edc3dc86fca4d30bbc1864b9d977214345ce4a8d8a1e2a323cfc79f0bf1499e3dc87a2a4cb126c2aa475b8cf61c2c19a47018f721d6a174c7a90e010b5e17482d70191498e01780310ad509d615a8274a4c30fcc00a872d0f62198a92fc64f0baa129e3db87b90f1d127624e80b5094d49761b4925b870e0c7292cc0fd0265495e36a87b10de149561c4864ca4a71e3435952518176030401a524f83ca079c307524d88ea1132925c4790191492623884a4a48f1cd4922c7b10e99139e15885ce89c3139c2ff84e0a487152c326452f9d8a140c765444781120f8c223452b8a5e0314295524188e214c291fc06101d210bc03b444788de111a91ec225042200d291dc3910c9948e61c5864ca46f07a413a52358c6a15c4919c7a50ee71ed43b952318c1a17fc1b18239069d48be30685ff037606f41a6522d89261264064522b8c6a1944914c7a3244f1ee43db52258cae488e1b3863e82fb04340be52218c3218da90fc4b1096600d290ec2c50bb1486e17b839506fd48660f482b3047535866b084ed09de35026b0cd3d09e2358290bc4850916384290ac405084d) (ReplayFast.packedGroup 6 0xd4c6364be18c0e17ec5ff93a924ba0d345f04bff8c8a181c5ff8c6d06ae0c729ddc27f1e4a021c13d8279003a078c05982ab1e423c9c143809d1da54ece9d993bb04b23ca29dec24906954eee79082811e4e4ed612f8f28a7670e4c9d9839d072a365c9dc86450c824ed29dcc6450c820f329d9c23d07264eac1cb93b2a76f08f432286070bf619049db53b3847a191430385fb0c824ecc9dbc34d079a31b29d9c23d0c8a19049d98c6d276b097c1e753b38c0e17ec9d253ab8c0e17ec665834d274b09341a942f987020e0c17c82f705e205fa386c70d075505fe0bf93ab274a3acc79493b184ba095c79382811e414eae13f8f2b1d824eac770823d1e263d140d493ad1df204ec35786b30f621e3435286db022a4adc0238f6d04823d629d5c28505063d641298f8e82ff4eac7958f4501aa05fa11ec1bb257105fe9d7827f00d21a0c34287b10f661b5435392b71eda0454770828505063d6411e8f8e822b02149d68ef9022a06140bf81810162006c04c53ad810a4eb29d7c085007200ec7708ef9275b03fc0cb8180a75701fc9d393a527560eb406281a5038207147828f371e3e035409d86b30f1a1a7c055846b26923cc29d5cf2927530d741b48be0a74b4e9c0de93a507594e9e15e83aaa74b06f495c86070bf64a4417382d5078a0ec41a793a3847217241d55291837a191432083ab057a4a4296ec1bd0c8a190416083ab057a4b729d0c2f7073a0e029cfc2bd273b11cc9cdc5db0b991ede3dc87b725114e4635387b30d094cb6178838126471c3c3dc87a30c694a76058929c8a5f14bc759529ba7220b043228641265a4e4499182c107560af432286070bf619041a781c125354e667b3822d03b2096c7a9532385820eac322864107a61c3297dcf891f024c8c0db92fa8e1b0ea411c870ca72f11b47b7539583820cec1d8539381fe4b62952c0b1016e4a929c8c3ab057a4dd49c7c0c5271b17442ce85cca713018c0e09388a71717242e885d308c20b3a9c4c33b029d4d9e9b38f05034e3c1a973c0ab25ce1b8295ac087056a09e413e827f03ae4ad29c3d315256d4e163d086d8a70704ec78653818d8a4dfe3d08686a6fb02ac98b8140a6f7130c26985351eed4de606f80aaa6ef1ee43875375875a0d741d853738dea19b6336868700d13f2620e8fc8a6e300f4034536f818a0ec29b6c37306c60ea29b5d2850c694da61318eb4a6cf06a40d78f1ea6cb4c741665363807601a2943d2870c694d863d98690a55f4abc166535fa61e17b29aec2811ebe09647d0534b81064d2a9add2270ee14b062fc92c10ee14d661f684baa6af03949aac05701314d4e03f81df266a4d46137934f8dae1ecc3705315a62a1b629a6c08300ae4d2e072809ca693022422453478d321ec4347534580b202729a1c083009a0262998c0630c8a4cc403b815903394cc6322804d009e0682987c46f26611a8e06d80d71d6919e639f8675815619e435146658daa1b7433286750d061cf498753418d3a02aa987d30f00d94cfe3d08738a67b0a4c13c533b886212ea99cc22f266f075c13e533583be08ba999c0dd1e814cc60418448a65f03547a0532b84ae4caa996c3d307514cae150809ca6530f74269840ea64f00bc13e5325845a4adc0eb8f7b056a09f2991c0ed01ea4b64792532180d2000c09d42cf859e02aa98fc08f05961a4498ec7b30de54c6e044846f01914c4e98980aaa6331e8435853178d624c563d0869ca6271a7c929813a859f1a8416786f98cea1be2988c1af03663c6a987c00708114c3603e807f1e494c2e041809ca6133d5c1408f7ca60f1ec43575305810606140c3809900aa3bc2981c03d01aa4c0603492ff81564aae9558682a5f7134c0a052bb88923e82949c24d1ef93d6e7ad8eb7082e3d721d5c6450c860eac95d808325264af415c92fb05424bf60f4827ca5f74af47d492bf878a0ce41d452bda57a4afa975d25705954afe9498f651ef2076495d808325d60eac97d8f9b055e0a3c7c5807f25fa4afc1d883ad064e0f1411686d90f424a8434e80c908c202aa95fc3ab25760a3c7c5807f038a3f5c95180ab0d3a19b436c92b7064e4afa97ec3ab25f63e6c7a780d51d9a4bf40e092ff257f4afc1d452ff8c0e17ec12e834ea5fb0abc16c83aca5f74a4c7b28f7903b24aec04183ab04fe191432182c105420ad413e802f25b23ce403e92fb256a036c7a752fb856a4aec041827d004a4bac23092a3019207147eb52b581564ac434e83b30cda0ea436c832704594a4e95d83ab04fe0a4c14c8f8b1f3601fc95a81a5038a3f5c7a792a301b602ac34e866d0db24a4c7bc92b1256e0ecc19383a8a5274ad40d292bb07560a4c7c5807f05323e6c0e28fd725463d3c06d80ab0d321994378827f05960ecc94983a8a56b4aec95a818500ae4bac97ac083013521a643486d4a5a706bc09d52b59e9e4ad497d8ecca56b4aec1d582931f164bd415c8f7903be0a647cd807f256a0ea41d992d6a56b4aec1d582991f360a4c7c581df064e4b4c95a52fb84ae3ea297cc2cb24ae08b297bc7b10da94bd695d83ab05324bce322864125bb0ec45d683aca5773bac7a780cf00f64bcc0e281c1037a3f5c78e8f3903124a8c95d92dca5e70eac97682af257e0eb2978c7b30d754bb63228643054a0aa404382b525d94bae1d586450c8602b405880b3075a)) (q (ReplayFast.packedGroup 6 0x4f962248faea7c73e3c1968f0ea7c30abc5ff46e58ed61b929efc33b11a94f769ee8f38851b078c14653dd86fa3e2a397c7a10e5d4f6e0f182a4a7b303f49c453d78e3e1cfa147c083051e09e29eac4611ef24f4e15893d18bba17329a3d34701554f3e34d80aaa48b02ac24892450d314f3606a8f3ca79703c40778f23047a3c2a9e4cf7b06fa3e3a9e3c08703d13b7e0c2818926aa3b7a146c087051a09ea77bd38103953bc606693c69d9f00e401d8ef11d9e4d5477b53c7811e01ac9bf8692a78b03d409d53c3837a4f0615783aca77f01fc13652fda5fa02aa9ded29501fe068a9ddc39707714ee63dd87118f6a1c429dbc0d50352072c09d93190d894d5604180e305324d529dac7a70e4919d633a875483d307a4159827ca7631dac33953a5847a03149d1c5cd1e394e4605592aba55601aa97ec78d0d3d4b762ef85cc91ab0f141d447a78f521e9a42fc6a101551c36795823d1e25147e11e8f2882ff0bc41864115822a147c0bf885f11aa08f43868f8f1e263d140d492fd018603140df8fb527223dfc13e803303c611347ac8faf010211ac96e539181b601fc7db85cd0ba64abc9b2c46d1f594bf611e870d1e8a217c0c1802f25fa4d947db8f451e2617ec3208605271a11cc23c8fb11f6a154c7d684e90a86134c72053659f1e3dfc03f80db018e4e4415d8f6d26a6077c2bf826f0b8e1b842e99364a7230afc9a8c24d1f394bf613e82b71f6d4b76981927b9f3a098c7604b83847e3e724fdc27d1efd1c3611e86450c821c3493d885f0c8a181c2fd864306a60d3411b92fd047e0d741508b828e1b217c32286070bf6190c1d98b83139e0d4c1a6823725fa1c3246ac17f1e56235496e89cf8766273c4fd8d34a5bb1904322851f02fe3cac46a927b879e332246ac8d5022a0c9c11b8f2324f60adc79c52bd861a4a4608884bc97072dc45e78397170549ee792930d03be4d4495b4cc9939e338246ac51f02fe191432083cf11a9217e3228643010e020c152885e91ab235478f497fa56e08b499b8f2491ab05fc28f8f271e5604540d583b501b623549588461271a3ce20bfc51f02fe4a6c793470d847e0a8228fc1150c0e17ec28f93a71992045428f870d07520f14794470d822a147c9d3870d05b20b9c4058f2504923c8c9a9857f0b924af2386c1150a3e4e9c30385fb075a0704386825f069d147e28f86070bf625fc795927b05b2273c12f93bca4f725fc795851f0c0e17ec5e78397073a2e0c5b0835d2779273e4e78395073a365a4e7cccb072e31b24bfc25f12fd1c3e1dc927b0e1d25fe11e851f0c0e17ec1a6897f05b22f3c4e78b6092ff181c2fd834d0a3e25fc6368d97139f0e747ce497f8c0e17ec1a6851f1f3a0e5c1ca8cca8a3f181c2fd8d3516e20b641698ce10a3e4ed411e825f069a4a4228fc3ad037a147a08ac6070bf625fc4e793a7022a332611e8cc9037a4dd41d6834f05ce4e8a08ac9cf022a147a4e7c97f022a273c9da49fb873231624e7cd350c0e17ec11e825f069a31649dc89fb19c125fe08a8d350c0e17ec4bf89cf047a4b749c88f8f27624e9467053b18c8a19041e753918c8a19049c883cf19c14eae942830aa7234b7411e8d350c0e17ec9c893a587324e9462c5391858609fc9d488bd1efe4eac1408f6d1eb2077c12b82731d821b8c9d7866ca5bb08f469a86450c0e17ec32083cb069a3384948cc5913f70e647ce49cf9e523c9c08a88bf04fe273c05989fb1e420a041438f251da609ec00e809c93f704544bf8f27139e22fc13f823f04ae3acc06b93911e46031c7958f27117a34d479282bf03be09cc37186e10f421ecc36c86f3256e4cd41cc857f05a2174c2e349cf822a22fc13f82791e4a0a0412c8f2092ff05fc28fcf2926da27ea0bfd3a7037a4b749ba8f8c822b181c2fd817f274e045428f823d199206f41a783ad04924a4228fc1151e510be630e851b0ca504560bf93a704fe202c08a82f90e1e1ee437e937526da06940de81c51e3e3c949868f3727623acc53b89e5149a0d5c28f89cf2606260a0bfc97f02fe3e3c12f897f1f3905fe08a897f1e5608f4789827f27523dfc17c870f0f721bf414082831dc24eb477c80ef02fe260e178830a822b25fc17c870f0f721bf417b811513054eae11f82451eb20a047c74115864e332413f93a91efe01fc7ce811505020a147c78ee104ba3b049d580c5034a06fc7da8f45260611ac9d9d3491f5d4eae071823d1e2602140c180231e8a06a4981846101920ac47db53a9810a4ea208acf9d010a09fc7ac830b04ae09447608f8f022a3b841418f7f2723078c13d411581ae4ebc11e8f13275a3be4077936327220452664d3a717ff06f41d8498385ee0c9c4bf82f90e1e1ee437e827f1e56202c1d48f251e524db41b483c51e4e0a0418589ce92ff09fc322864107264ecc5ff8327073a0e544c1897f1b2e3324792827b04f200bc0f480c305563c8c1e5832d06e6053c7824cc9930609fc11e8cc9275309ec13c802f01864a52664cf0d065a4a4c7b34bffa7660e4c17c870f0f721e8c13f86450c0e17ec3208cc9072e2ffc9dd8085047a0d3463683cb05aa09e47be4cc9a7660e4c9d5823d27752ffe5ff835d06ca365c5f08d9497ff332c636837519922f86309863485f3181c2fd82f907264ecc1c282f705e24eec11e93ab072e2f849db823f2752) (ReplayFast.packedGroup 6 0xa3c13f82cb1ed11a560058f2300fa49c406a81a5018602dc0c481cb02e21b1c1be878d1ece1a5413c827f0072023a0b8c0f500fa1af40b84251801603540d286450c820cb47958f9d00fa03d49e5818527de072c1e786c50d8e1e843c686870d621a7c09e80ab04a201ac2008fac84a300f41288f58a7970cb49e6527187664f2c19383a924e20cb49f793cda7e2002c79580f5026a071c06a81a527ea01ac34187b10d5e04f4261852b0a6e4f329fac0b1016e00dc01c809b1dc14f360058f2b01aa069403586870f421b149e681cc93f7030c05b81d703be27ea9f8c41127ea4fc47d853f5884a3eca9f8c00b1e5603d406a81a5018a02c49f8813d0d5e1ec436093cd039a14dc24f53cd816202dc0c381891df24f3477053ef80160c9c1d4832d1e5603d406a81a5030a4fbc0e686c50f421ac409e93f19f6613347d653ef80160c9c1d4832d1e5603d409a81c7034a14dc29584c3027a1abc3d8868327d63ecc2088537018a02c42a3849f1f614fae06a806e8d7b1af435d87a10f661ac4361813d039a4f5626185370a5549c61d993cb064e0ea400586451eda0e541cc89ff24e2002c79180b1016e2b5c0c381891de63b649e6c05501354f2e06a800b034a0784791807d278a1acc3c6869f01564e5c7bb81c51eda0ed49ea8f68a52715fc2e84fbb9f160a347b2469181aa2e9a0f0c0d527e1002e0d280c5018602dc30385fb047a06f40df800b27de07843488353279a3db47bb8f3d252650047b393a904fa09fc0178033030211340c28f7101023eec1da93f71ed24fd4147878d1db21a540474fbba5264f340e593b70d8e4f2c3c68ef30d2a4eb40478ed88d234fbc0df823d018a02dc9e3869112523cec7dd49298bf61904302807f00f6020479f8edb1f063e0498784d309d2154c7c2854312513eee7ae81e127de06947dd800326253d7603380d50d463d747a04fbb80ce3eec9fe81a526013eee0d293011ebb031406180d501b23d747a54691a78e07849f781bf037a06947da8f4d1f12035403f869101561a6434e87b10f421b0435893eb076a3e9c1228f988d234f1c0df8f8900fe031406180b70d223f2c2268fc300620f8c23281811f763f447eb8185007e105c98785cd1dd2177c77882831f3107869f7800b037e069406280c3017a02dc19381e11eee3d349e380d51f123e9c03f823f1ec600f40ed930300d21a0c3d887350cc61a447e5844d1f8600cc1ea83e3047600547dd857f026e105c205469188d23f0a0f0c00b037a069406280c3016e07849e68f6d1e7a4e5c94994011ece4ea413e827f005e00cc0c0844d030a3dc404093cf0f661a440478ed9051e3da4a01c3b5256150060059293272e4f340d2807f26014a4e01c803b1db24eb477941e1818a02dc0f08f3b88d611b42248fbe83c33cec01e81e10e6a1ec434193c725263cfc9fdc0d500d14a4e0f087390f421a740d2806700fe4a4c05580d50d4609147a04f5da5ba3d3a79dc1e10e721e8434e81a5280208fc9fd8f3b00fe3d72a00c1e10e721e8434e93c7034a3df403f92939e863d7606a80aa9eb70ed416841e1a7de07849498243018a02dc0338f5f089a3d741ea83e309a63d6c20353fba78e3df411f8f52a5274f1c949807f034a4c0c1268f4283c30c9c9f793fb03c215fc9948f5d047e3e7a9ffcf65047e3ea20f0c0c5018602f411d85d103c23d929fdc08127de069406280c327f61744040857f26524c0c7a353fba6063d3a9f7c23d00163c2c9d28f1ca7cf150c24853a5818a030c446c58f0ba1002e0df823d034a030c9f3800b1e0e3c6c06a93ed111a4fbc055869d0f421b6499bc0c3016e4adc11693371e19223611e81bd00163c4c78380d527ce181c2fd822906a6191432083cf1e1e0ed444693a48017019c00593fb27fb03543518f40a7f74f9c9f8c1a5174d4c8606180b7256e08b496fd3371e7d2e9e990876b0dba08b40078005174d002e9f381bf034a030c05b92df00164c843b586dd256e08b499b8f88a6431a2c35a9320a5bf4f9c0d280c301aa033476a93ad051e3bbc79f80ef25bd002e9f381a5018a030c9f8878d0d3e1b6c1168231001615fc05585d125454fc69f393f127ea4fea98ad31504614fee06280c327a23d3a9f8c6c70d664fc49f3823d037a181c2fd822906a6031406193f718ca4fac17385cd1e9d4fc69f3823d037a181c2fd822906a606fc0d280b7275e3d147da80d500d21a0c34386890f621e843c686af0d8a4fd409d813f195603b428d93f0a7f317747a753f799560e5c62853f58d8e1acc0d280b7027604fc076851727e306040c281cc8e3b1e3438e53eb834a02dc09d81cb01da4faa9f3d3e727e14b8605592e103a54fc60de823d0c8a19047838f1301aa4fc41e793e3076a4e94455839d11c14e9611e8f07037a3c4c1da81bf1e364fb40d280c301561a643d886f105a2174c9d253f39e324b7478e53f1847a4fc47688039037e3c6c9f68f0701aa069406193ef26014b5696a8698a7e308f40df8f1b27da3c1c06a81a501864fbc05586990f621a0c9d693631dd94fbe03f807b1e1a0a3c76853ed88da3c529f3c1bd065a4ebc7a280d500d21a0c3d886990d5e4f9a9f5c18503014f9e0de81bf1f6a06949f38ef901de04f42698faca7d311ac05553e7837a3d1406a81bf1f6a069406280b7275a3b8403d80ab08d6))) (q (q (ReplayFast.packedGroup 6 0x31406185cd0756190432283cf06524f1c005930d034a190c7db8f391f164f741db8cd919c20a9495892a9087e3f4c9878fcc8653031406185cd00024f1c7c5828127fd05c600093c70c8a1904321832f06520eac1e7817104860a8211fcfc508d23f320b8c5d3001600049e3930d0c8a1a1c11f86750386022c01c819f02e20a0c3508f2b1e264fc40c48ef08d430edc79c41718c8a002c045819f038600049e381a51e4a3dfc7868189076a03d40b893b7073a2baa343c03d00d21a1c3d086f5059a3d6c1408f7e8ceb00049e3800b034a02c411f81c30cea3c247ac8f211dae4c147a9837d02e119d6121800087bf1a64055423f9ec608fc7d343b7876a0df45b3432f818a02dc79d85d3001600049e3930d034a0ca41d580ab065e1a643d886f11eb62e0a197c0ab255e1a643d886f11eb63dfc1408f5886534e94000c00b034a03140618329065e070435085cd0ba600047918f3d1eda3ddc9cb807d01aa02ac34c87b10de20edc7ad8f68876f0f84350400181861a8419480b700020edc7a680d507c23e641da83df03ae077c13e8f88876f031406186a10ba215fc00581a5016e0edc78f80d50cea1afc13e803303ae113433980811e611afe9868f2503be19ca33ac46d1e5d0ede06280c30d4217442bf85cd034a01f433a83b70d7e19cc2368f468d7f035c06c8f410bbe3d2a1dbc0c3016e075c0ef83b68ceb035403e8001018a030c35085cd0ba606941f086bf0cea02ac1da92ad05a11afe06180b708da3e441da83df03ae077c13e8f808ceb002c350879d00fa031406185cd0e36069433a86be8f3b0f84793471ba7f23d0235fc0c501861a842e685d307c2176c7c88f950a861ad620d84908d670df46874001818a030c35085d10afe0cbc0e08329000206943868f4513f63ed403e80d526ca19ca350c695065e0704194800b034a030c05b8f791e723d3c7db8fd7254601f405586990f621a0c3508f8b04fa078c9b88f648d43002c79c807d034a4a8c055869b0f661b8435d80c5016202dc1be81df04da09fc95392c702e91a5606a8f4e8ce74b0c117432f80020ca478d93ed1e160cbc0058f0500fa069406280c31e3a17442e6857f045e1b743b586a10156035c06c8f0f0bbe3c62194c001038607147898f0706523c441da825f1e1d0ca600081c31e160cbc06280c3065208bc2bf85d11e390cbe06180b703ae077c13e8f0c865300040e181c51e26002c7828f0b1e0e035419480c501861b543d886f1065e4f8c16885d327450cbe0e18001018a030c9e88f1c865301f40d280c5018602dc99b86dd0daa1b643b587b10f421a84378871b01560e841be8f0d04fa09e4019827f089a0b2c78b8f0f08c64fca000c00106521a541974331866208c2197c32f00023d121f0c0c501864f421efc0c5018617442e6857f0ba608bc198d25705a10cbe00083310652002c78f832f018a030c05b8f43078a3d0406b8f4f0ba217342bf85d305a21bd43d086d9045e4cd496f43b784fa3cfa198c00100161acc1db83311e3d0ede0e28f44866300043598f4d07660ca419786b506620cac4fd80f507be08bc36e876b0e7a0f847d7846b0a060eda1f0c0c5016e11347d683d509a611b420743df818a030c2bf85d11f6d0ede03e81a50d4219cc35f80ab02e6035c0c293f5076e005439183df07c21af63da879d0bf11ad64fd81a5045a1b743b586b527890cbe194800107520c9c19746b38652000434ac00b1e3e0cb4197c1a5065e4f12334c1df06fa09fc136432f8d661e3436d93208653000479e4319a7ee09461ca83991a3507866328d77073a33620e3c69f015500060e381c524e2000406280c3075617442e68f77026a17ec3208605273e166c7b985531ede13a42a184d3083636c2000c1c501aa09440f086c50d8e1e843c686870d621bdc03481a5000604f40008f9909a63e42000c039000a000401b80d5018a030c19482d1030a174c2e692d683c3094406a81a5039606140f086af0f621a0c3788069006e00e418c8329818a02c406180b705960b4413f85d3013217347754319816202dc04d8edc83c3069406a81cb030a074c194864103c20c9c1d4864504a20f4c0e2800b016202dc19780f5031204f418c8ee91ec6015c04d432f9e6e150479a43298c82078419383a90c8a09441e980d50016069406180b726e21a0c34387b10f421abc36286f503a6072c1948f27059609fc14082791e490ca60c281c5034a03d40c38189027a0c647cc8ee91e020b2c13f92a48633145c28d936d14a509460f08327038a035400581a511aa3ca47d380f504a23d5c9b886830f621abc09e84cb1f4909460058f2900fa03540d280c5016e3b7c33480ab08d64aea0e3c1a504a21a4412881350016071c93880d5034a030c7918f6d01ea4f1434a93b70d623b640c281870f423bcc38d92a526e63d9c1be83a084a304d400581c70a2a49c406a81a5018609447918f6d00fa03d419783290d2a3b6435e8185030e3bcc952827f26e63d9c1be831926aa3d4401e81db1eea09b437186e10f421ecc34386b10d8601ac09e84eb03a50c660058f231eda3d9c1be8ef31ed619143208643079e0a8418c8be7061a1c1c39587c10c9e33929b9c27f051e0a4c7b48f51007a4dcc16546bd8d2a3b640058f2324e203540d280c3016e072c0b886c706fa1e347b386f704f2) (ReplayFast.packedGroup 6 0x3f5c7a78fbb0a861aca005c00b1f6a06cc7db80c708ca01f423b8faf0cf2177495d473f9dc20a3c7bf400b8836119423e82c100fa06c439f847b01561a6434d87b10f661a0c35d92d70986002c5f34ecf8062112a005c0c104e205a400086450c0e17ec005815702a20d2c0ad806b033a00f476752d78d3a1e8439c80bb0836119496f473f8362119403e873f0155491e34d869d0f661e8435d8739081e101a39fc477018e119434d869d0f661e8435d8739081e4aac2eec57f0bba1722005c1b1018e02ec03e802f01da03f413e817702e60df4005440f836209c403e801107ba05dc1be936484e3000496b8271081e032c06a80d7019a03647a28f411daa0abc1d680831e960f142389246881f4b5c00093ef0a6209c47db873f081e4f967db92f3857a0004979473f8c820ac42e685df0aa9103e20782711f591bee055931702790cc600082bd075a0ec42e685d107660c9c2e9857f1f220cc47b7440f84e23edc9f7840f08d21bec9a48fc88df74fbc9f993fd081e11a496b80010a6a130c13886fb01720af49f246fb800217342e885d30afe176c7d88f9528020eb420583b30df5103e9fe93f325ae00049f78535098609c49ff841d1f660af41d685cd0ba20ecc2e9857f0bb650047ca840f0df71cfc168871f0df550061ea83dd25423f1a9ffd2d700024fbc29a84c300fa4ffc05586990d3a1ec43d086830e724cde99b8406a7ff09c40d3938d057a3d129fed2d700024fbc29885370a6a130c138841b27fa3edc206c2bb08194ff696b800127de14c429b8535098609c47db873d8836119420682bd056e3dfc7b681df0e7a101c1ea83dd25423eba39ec7350e7a1ec43b5874d0dba124411785d30afe171a9fbc169034e4d9c7a293f5868a0ec2206c4650b9a17442e9857f08194fce9f7827127e34f4c7db52a181121132923d2a101911036206924709214fbe13892d7279b11e47db427184e2035406b8f4127de4b5c23a93cca7df4f4c7a753d59dce0a3c7c253cd84e2036496b84710a023f1a138d2d727c609c29d1d39b1f8910e6210848c84e34b5c138935d08723efa9b6cf17174e3dc221cd36d04e20df421c843f1a014d7600084610a6214dc0d8846908ca08fc7e48fc7273a3d241588f93076a4d16037938103a509c613893cc9fab06c403e934484e711e47e24271a5ae09cc13886b59f9a11e49cd4271a6da01f40d880ab0d3a1e8439c869b0f661b8435d92d70002069413880c705764e8c29a42738d6a4db403e81b101561a6c3d986e106fa09cc7b88f9303be4d741364273a6da01f40d880ab0d3a1e8439c869b0f661b8435d86990f621d341be826707264b5c00081a504e64fb47ea8535057e130c203840f083a15fc2e385db1f9d1ad603e81b101561a643d8874d25ae00049f782ad04e23f3423c85cd273a14c42e98fc70a6e1ad2138d36d00fa06c4055869d0f421ce434d87b30dc21aec34c87b10e9a1a0c1be92d7000206947ea841b27aa101c21e8453098600dc45f82710a6a09fc05a8479013a3baa9f7d2d727de4d547e653efa6da01f40d880ab0d3a1e8439c869b0f661b8435d86990f621d341be92d70002069413993ed1faa14d415893a389864e8c20342738002106c9ea8407087a130c139853503be11e47bc4fd580024fb429a84c3080e103c20e857f0ba23f529f6c47108f23f4a9eac41b080e4f54246536da5ae4db49f1c08908ea11229e6c5011f7d4f2e1da8f46a74b11c429a536da5ae4db47e6823f1f1606c403e80ab0d321a743d887a10d061ce47e2933d87ba4cf49d1c41d1fa94cf60438001080e01b42618039007a14d47758f65018e4cf27ddc6990f621a0c9b88fbaa6db11e49b6939b857622329b6d39726d92e9e1968ba6a72f4dcc7df8f8108c63c047e0537388d211947c18f011f8d4db623c81b100fa02ac34e87a10e721b649b692939f024ce415b9292a6733dbc7c08087056e4ce29b6c00108f214d4261936507ba103c203857f083a174415b8f86a6cb3e0c7808edea6ab11e49e9534581ea0cb49be5337800e01aa96bd2d709f63f5a147c2ab051d4c860d38f4c9ebb022423780eb1eba1132982c25f1f514b7e20383d508953ede1d58fb68ceb3f1433a8fbca5af3bcc27d85011f954b1e1689257256d4aee23183dd25554ab62e8857f08c6036403e80ab0d361a743d987a10d761b8439c81a51f864aae20d84088ccb4adc36a86651eeb1ec42bf86f11eea1722953c27f268949c613e81e31dae3d8a922c74d091d3d4e043827d004a3d4a1dbc283076d3d4e3228643010e09e413e80c903c63d4a7bac5d305a13d7601380c89ea703941544f3b810e0adc13e803308ee1132790c57f0ce53b7e7c18fc7010e0adc06c8ede9e0311cc15b939a9de7022423b84489dbf09f420d81e31ebe3b5e055803d255531962e68f910bbe3f025f3cfd709a63c725c1cf891db63e14281930f1f0500067ae800093f70df40bb479d9e9e3edc953837d04fe05dc007826c8e373c6c2818f168d7f1e84335400b9e7e061c77a4001800209240054037806e01b2350c4d31e2d1a1e05586990f621a0c33ac03f082e01b2197c54324890ca69bf8750834b0df4008801302ee1104139400b801600041268f8c801700049d2800b1e9d05c6269937c8017000406280c302e217341d5800b076a4d42005c1710002)) (q (ReplayFast.packedGroup 6 0x1114350440f9f32134c78740379f123e0c78683dd25f6134c35b93d7080d004e23b8479016a031c05d841b04e201f420780ab0d321a6c00987b10f6615fc341874d0d76172401b85d30922123c23d8fcb1f6a114c1be8ee902ea026e0c2809a88f7106c29f92ab1f65103e23b847908924f1c20d807d1efe103c7c44449889211ec332c1b11f6d11ee224847b04ce134620d807d01561a6c3d986bb0d321ec4341827102d201b40018fb727ba05da23dc0c7017611f42248f8b04fa00cc03e80ab0d321a743d887a10d061ce4225847b267a3f32224c0c70836002c0008479089206cc98a8f771f320eb41d883b3064e13443328f8889a3031c05d827d04f2075c13f92f8889311e4063800b00fa000422483b1064e1acc7bb80ab270e1342359c6b30002031c22483b1064e0eb41d984770836002c03e80ab0d3a1e8439c86d90f0a111495b8f70888b01f4055869d0f421ce434d87b30e921a643d8874d083609c41ee92bb088a101c2bf84c30b924e2c2e9826b092214dc9e64785818e3e4c1ee84071f1a134c9ca8f0e8d671124005807d09a3031c05d841b00020eb41d984d104f209fc055869d0f421b649588001018e0ec419380bb264a3da2268cf7b1ece02ac3478f750d31112623c80c70176106c138807d08923ddc7da92710d1e3e242bf837d0b9216c4675444988ee031c05d841b00fa1acc224827d03c6134476b8f5889a3106c23e827100fa3b7c05583dd0d321a6c00992470f621ecc2bf84d1098e1d343a485c9088a174c2af84910b72146c3c28dcb0f7216b43d186331cf51ace23b80b5018e02ec20d800b00fa02ac34c80130f6215fc3a685c90ba6124424792ab1f5e3e3c229844f255e3b849538faa889311dc03e8f7f081f02ac923832f898e3e1a005c0010582002c156832f08c2103c2248c650f3911262078461055a11a42248f5d25ba08fa224d3491f8d103e230846527450cbe00582ad0002103c224832f00160ab416086b318ca3f12359cfc508e63f02224c32f0016112495f86b326420eaa359c4490016000415683b1068a0c9c19783ab00fa11cc3438f1901ea05c2224c00b055a11249e88fb700fa002c156832f08924f44055806504e200047dd837d116603240758fd28d0f11e42398fd088930cbc00593c704e211247db807d01561a6c3d987490d760cbc1388fbb06fa1a1c0bb81751f7a00447e984471dc63f32224c07d08ee11cc7e38fb11f0a0f741be80ab0d361ecc35d87491f9d0cbe00582ad00020cbc207c1b127ed10362728534865f0cbc0058001055a0ec41a28327257e4f12197c40f00164e8c207807d08360cbc20680ab1f6e1a743d087390d361ecc35d827100fa00047eb85350986101c7dd801113f5103600582ad278e10342248fb4881b106c00085350a62130c29b840c889309c47c492ad06fa11247e5432f80fa0cbc0558fb70a2a1aca197c41b081e002c156807d0b9a174c9f3832f1e894f9e00582ad081e17442bf85cd0ba64f1c20d827100fa0cbc79f80ab06fa004c224c8b30891103e00582ad0002103c1c983b1257e4fdc1938345278b01f4055869d0f421ac49e28f108283101c00883dd02823c5a9e6cd1b1a1e146c68452df83623eb2207c40f1f8a002c96f81b127994b7e2078fb7081e01f4055869b0f661aec34c87b10d06106c13892df1f754f361228f9c881f002c9e3827100fa11e423b9315081e3eb47c08fbf06fa02ac34d87b30d761b843a493cca62b06c40d98fb4881f01f4055840f083611dc23c800b055a4f1c34c80130f6215fc3a685c90ba612447d3847708363df47ce92ab84e2491c1be851b1a35103e122800a80271a743d087390d361ecc35d92bb2556103c7d7400b8016004c2309314a6434b747d15315a7a60eaa009c01300160abc00083ad07263edc17385cc8027004c1d5800a8027000400582af075a0f1423980131f4509ce98a80aa8027002c23c8273055e00041d683c500263e7a139c1b32641004e00582af00020eb41e28f6b08f2002c1578001075a0f147d3800b00fa106c00082af07620c9c05586990d3a1ec43d0874d0e721b6413992ab002608ca139c2af0afe17249fc85d327cd002e00582731f624fbc7db92dd85624b729f7c00b04e63ec42398fb684e709cc23093d30f3b11849a4823e84e706c403e827327a602ac005869b0f661b8435d81b104e201f47e98fbb01d60df43ce817484e7002c13981b100fa02ac34d87b30e921b8435d82711fa63eec2378fcd06fa4f360d28fcf82ea3b8e288844284e7031c0d8800b00fa11dc2398fc71f820f74055869d0f421ce42ee8409083a3f3a005c27300164f349f8427384e611842328ee284e7002c23e80010c8209cc9b2c5550a613ee604382ab019109ce0058fb9083609ca7dcc47900fa06c4055869b0f661aec34c87b10d0609c47dc92df86fa4b5e0bb800300d53ee603e81b11f7602aa334c4671f85002e334800b1dc74f4c7e2468f81561a643d8868300da001433942e3810e09e417180c88cd3002c7d6800b04e23f140d88461018e02ec03e84771f7e3dbc05586990d361ec43d9868f0d761b843a486690886001c0d28f81051e09e4771827f012519a605a80bb00fa113c2298fb91dc60a3c02c8f810cd20272005c00b27a63edc005846500fa06c405593d30d6711f4320855304e2) (q (ReplayFast.packedGroup 6 0x11dc23c82bb04e2027479986871f8e08f40c1808102e23c62138c00b08f20aec23080bb0b3600dc158844500fe02ac34c87b10d061cf204ec00b08f20aec23b846101760c642cd8037056200042fd8605013a11247988fcb00fe08f40c18f1702e313a407684d31c7634241ce937c813b05c400584790576118406080bb0b3600dc1588001013a08f40c1802f04e215fc07c42718c0e17ec11d82450699027600584790576118405a80bb0b3600dc158827101f2113c229857f1e5a3b4c2e4805905ba02720b8c00b08f20aec23b84610176166c01b82b1000211047b884491e623f2c03f81708883002c23c82bb08c2166c01b82b10bba03e218cc59b006e0ac400580010c8a0c647958fb1010a4b6c0c1802301fe1344005870d1e564ebc08a846108ee11e47d78fb508823eb2347c08525b6060c01180ff09a31a3c06443198b3600dc9e9800b08f20aec23b84610176134403f859b0562000405586990d3a1ec43d086830d621cf418c8f330d0e08f40c186b71e311cf600580011e5e060c07f93631df50c66005800106323cc47e5823d03063c5c35bc0ed0d67134c09e46a1801611e415d847708c202ec00083191e623f2c7b88171847a060c78b80ed065a05c2268c59b09a11a3e07181a28883110433cc41b09a619d603584070cd34ba4341459b88e64b72268d3d30b360ac400580bb08ee11e42228449057613422cdc0cd01b24f52268c08108c20ac400580ab0d3a1e8439c83191e661a1c2ee823d26523c62222c00b00023cbc2228f808893002c0008f311f06111699381828633002c08a843d04e10aee0da81b91e3608f479b42718102106c07c80ab0afe1a642e487b10ba6491207cc0810cf24aea005c00b01ae03547a0930501f211cc96e800b04a3035c99740f9801600de06c80d71f2a097c7d1400b80160eac01b800b08c20af49c64013876a3362005c0131f5a004c12880f9001609c4322864106fa0f3c9e58cd88027004c12880f9006e118423493b3006e11b4234800b04e20df415d93e326b90aee13386450c863f2c98782a51dd20a0c5b6401380263f0401b801308d211b47e393e31fa1094600582511f21078618c81e084a300dc005846908da3e4c9f18f9881f300dc07c879c82eb0ed40f040f9806e01b47c0846d26e64f8c7c4406d9e764e5a01bc037075600dc00592f2806f01b47db803700da004c128807d01f202ac34d87b30dc21aec138837d116605dc0ba800f01e20614136827f05060a047e98f031dd63d9402d844482830c641e781e0806f00dc9e38f8b00db004c128807d01f200dc055869b0f661b8435d82bb028211240368fb088930aec009827100fa0df4459817702ea003c078818504da09fc1418281273a3bfc7738f612736016c05a809882830aec9e38f8500db11cc44640378026094403e806d01561a6c3d986e10d761a643d8868301f23f4c0a0803704e201f4459817702ea003c078818504da3c0c33a827f05060174775844581ca02620a0c06d1f6e01b47bc82710016004c0368fd304a201f4055869d0f421b6434c87b10de203e400081411f16021c7a980b3088a174c95782d104fe0c6413d832703ae08b2222c0131fa601f405586990f621a0c33a8331885a12820a0c06d04a203e405d80c71f1609f40a0827880db01b4128c1b1034e3d12036c06d04a203e4138807d01561a6c3d986bb0dc20cc47b6837d116605dc0ba800f030a09b413f828305023b649ab8f5086631a743d086d908e64cd42bf85db0b8d094600580f9002609c432286070bf619047b98fb103be06c41be825105023d8412c834b07960c6466c406d81f20cc42398f011efe06c403684110bb6173405984a0866303e40098f731f0a3ec404382b704fa09e40d8814183ae09fc12840f981f20eac07c801300164e7c7ca40f980163e6c0058f9100163e3c0d880131f2a3c047bd8141083a3e5a009c01308ca118c33493e31f7d004e07c80131f89094603e80ab0d3a1e8436c82712562094411640f98026000407c82bd07620cc419c8f9e8663002c7c8833100020af41d8832700fa11e47b78fc303664ad405593871f0103e6009827100fa03e49e3939b08f211dc98a8fbf1f5a3e04055869b0f661aec3708749034a114422140f980264b7c0098fad002609c403e80ab0d361ecc35d844506fa345468d8177001e03ec07c84491a26157c30d847b8b061af43bf44499e423dba222c07d00261114055869d0f421b64949827100fa02ec0638479262a3dbc7d680ab0d321a743d887a10de21b64224857f0b92174c95782d104fe0c6413c8327256e3e02224cf6f266a4ce2222c00b1f21004e009807d088a1994055444588361112009c013083609c42248393057a17342e8859b0b32372c9158dc88893004c9cd8001089206c498a85350a62130c29b873c8893106c03e80ab088b1a64207c7b10d0601ba0a0c07d001602ac34d87b30d761a643d8868304ce09c49e492d680db01f4055869d0f421b6434d87b30d761a643d886f10d0609c47b38f7f0d1e01b42bf8003000a171c0bb822d0ba60e5416840138026199422493c70026134201bc37d1f6d004e22480c7000211e4009931527ea4c42009c47708f211249e380c70836000400983ad07620ecc1938339068a00dc20d800b00fa02ac34e87a10e721ac40a0840f1f4e) (ReplayFast.packedGroup 6 0x11e42cd8087055609f413380010bf618141468ec11f5e3ec439f8fb51f5a103c22985031e2613a42698dea8577021c155827d004a0b8c2e6428d80fa0aec2cd800b010e0aac13c827f04fa0a3c146826726aa4e5c206840f08823dc478b8fbf1f8e3b947e5832d01ea134c069937c88834d542fd860706a601f4147859b010e0aac13e81d704f209fc146844101ea111428182d903c111167e88fc31ec63ba41ee804308a6034c04980150d7e1a4a220c71b1e323b442298cf91c0e0e74643440d80021034762440f805e009430385fb0c0a09741a584df02ad10360008ec71d6e3ab4021845301a64d1c049400b80160aec3328f38857710347959355057510369aa9314867317ec302840c865f2aac1cc8ac484a310f4626400b80164c120b8cfd70c8205c211fc2d5019105c62a98fd306fa343c2a18f4e806f0004766400b8b3600dc7998f1f01ba002c9e94037a7a6166c01b8479001605c4128823f1e9a037434342519f8e03747a4423f86fa19042a985fb0c0a140c26f93cc82e33ec406e8f44813b000475a80dd1d8d00de0008ebb04ba3df2005c47908c2166c98680010156002c04e803702e23acc12e8f2882e311e40008171030709847604171864e00040f0852f04ba3e842818fa6806f1184055869d0f421b6405d82b1006e25fc791403788c202ac34e87a10db211e430385fb006e0d2c95b8f6d1ee23ddc28181e081f303e4136403788c202ac34e87a10db21a6c3d986bb08f2000401b837d01f209741168eb881f3003c0ef81771ee2140c7bb409d8c82191412f83cc806f000412e8ec080171a7c3c6876908c23e0c7928f811f0a3e2479f85030a860cbc2924001813a03e400082b907620ce41d686450c820f4c005809d01f2000415c83b1064e0eb41d9868f006e11e41d540ed8f1a1aaa01bc0850002060c07692db030a08f401b8171276e06dc7a641719e0e06b478d4037813a05c401b82510b360eaa0b8c09d01f2000415c83b106720eb4322864100160f4c0428001030603b496d8185013a4e4c15c83b1068a0c9c1d683b3278e019434786b7016a118403f92e301563bbc01d92d48017027407c800105720ec419c800b1e5105069e193e1078a0d3a07cc0f9013a0e4c9f240f9813a002c00086070bf60abc1d683b1078a147c1a7409d8016000407c8f2b010a060c018809d08963eba04ec00b01f21c3404e81a91e89027604e80f900161c3479580850002060c07f8ef904a24d8c34187b10d5e1a6404080ed015604f4230846b098614d47da40f981f23bcc044800102e23b3c0c140f981f23f1407c809d02824f1c0b8823d04a23e6c2228171010a00040c180ff047e103c7c18efd00fe00ec05586990f621a0c7e4806a881f020405586990f621b0400092db030a3d3c18cc3b50395050607c800b02e208f40a082bb081e11049f64141813a03e40b880850002060c076802f0bf608f412886050282103407c8171063208fc34a431981023f320a0c0c704fa0c6207cc0f92736027407c81410cf208f41288f6f081e2e9c78a4271836a2e9a0a0c0f9273603e40a0823d081e0274128938d056e09c49b6440f801600042fd8605081a0aea138c3dd08d202040428001030603b411e80ab0d321a6c34e87b10f661e8434186670d621b64138840f1e164dec09e440f810a00040c180ff01da08f40ef801500763bb419692b684e30214000818301fe4d8c77a414181f2002c798939b07ba11a404e800b1e4e035c0a08f35000214d4261841d080e103c39a414180163c8c9c682b71e4a077c234808101ae045415d80ab0ce61a6434e857f0f621e842e386f10e9a1b642e985db059a0b441168f3304d60e6420d848f087a346a07cc00b000202ec230847308f200dc15d80f9030603fc0a08fbf1df6020401d93008283031c05d800101f2060c017823d018205042c786070bf608ec126834c8283031c05d800101f2060c017827d01fe03b411e800b08f20aec239803708c2112403f80ab0d321ec43418141006e4d8c77f4141813a002c23c82bb08e600dc06380bb000203e40c1802f04fa08f4076844900fe181c2fd83530c8a1904350814081f3002c23c82bb08e600dc23080c71e623ccc79b8f2f010203e420d80ab0afe1a642e487b10ba61d34248853f1e69027604e8fb7013a00042688271055a1a3c0b84271889a027426880010cf2021411e81830d1e03b41558f1d1f163de40da832d259e09c2226c4d10002113429a809d0bf618140b8823d09c9113604e84d10016000439e8089089a00c494b473d813a1344000823f02e21a3c1558f8b00fe1a560428001030603b411e800b05763c745f38f79065a1a549be468f8c8a1a3a268c24909a11ade78693b71e7d134626893ed013a134406380010d6e3d747e946b780160aec04e80c7017600040b8823d030600bc076827d0d2a0c6623083190893118406380bb08923d9c7868081065a02ac98b93828cf3002c79744d1813a05c41248441818e02ec0008183005e09f4076823d088211160da8f1c888303642308f8b063301fc055869d0f421ac4138cf791e3a0cb409d417180163ce204ec00b00021914158859b006e02747958fb1010a4b6c0c1802301fe1344005870d1e564ebc230847708f23ebc7da8fad07ba19e204ed3d30632166c01b800b000217ec30280bb08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2a0b8c0011d763af43228643275a03fc75682a5252a0a0c5bf81bf09f23b2a04dc001013609141238ebe81f3098404ec0011d7d026e000809b0305003e00781e08137002c04d825d0c8a19041e6800b047a181c2fd83531f42078411e8169022a003e21e8f11001e0cb47b5400f801e318204dc23d010a000475c8ec51d6a3ac40d5832d00db3b3404080010562166c763809d08c602ac34e87a10db201b411981d703be09f475d406d85621772005c001001601b4759824b1e5101b60369351001501b6320864500da0f3c00593c701363e4c7a48f83076a0df435a82e28137002c03686410c8a0f3c12793c700023aec75e82c31d6901b6036809b001501b600582ad00da11e49e8406d8016000403682471d8101b6005806d0137091c01b406d80164f1c2cd824700023aec1be82ba8017002c794800104c63aca009c053247d002e005800124f5003e12883971921002e0368fcd001e002c00981c30c0e17ec1a986410c8a0f3c0b84013801601b407c8f9a801f01b47e686410c8a002c1e7806d001e3e6c07c801301363d0c000936882e314040f0409b81b60ed404381b100fa000476681710a62026c363878d0d3e02ac2348fc4813714dc070804d013607420b8c087018e4fb413c827f2551004e322819f0026031c29885371e9e0ed406d81b100fa10340c48eea81f3002c036803702e203e47bc41718cf23d3207cc6410c8a0f3c06d81b100fa3f5c95185030156103c0ba869d064e1e8436c8257045a07647b24013810e191432192ef04f1003e005806d036201f415f8f9b002600dc03080f90106038406484711f160df47e985250d361ecc35d86e102e2003c280817682e309b4140825b1ec903e6005806d0c8219141e78f9b033e03e41be8643054a140433240f99e7e3b6c1da81890b1e141c56f4013801601b43208645079e0fac07c83b7002613440b88f7680db069415b808704f209fc133800b036201f42208f931e920ed406d806d2561110600581a5056e4e3c3218645010e0adc13c827d03c60aa40eb802504fe099c0d8807d000201b422084790192038428f8ebc8883190432283cf036201f4222851f01c203242398553089a3dcc79e84411eed113603e81b1089a1a743d086d90d321ec4378822f0afe17242e986791e9a036c7ad451f80023ad43519402888b00043208ebd1e823e640708503019211cc2a98f950a8635ac68783971cbd06960d280c501864e321f5c6410c8a002c1e780f90889069600581a51f060df47b88f930362191432083cf1e920ed406d8ce505c6145423c85310a6e155423e81d30d8a1b1c3d0878d0db21bdc99a8f5b07c3186c92f42e399b233943208fcb0a32154466d41a58016191432083cf034a3d9c7b48f3d05870df434341a58c82191400583cf05c611cc03e864301f214c429a85370986147c07283eb06fa077c35086ab07c21a5435781a50d1e0b0c7a1826d0dc61e8436c822d07322ddc12b82a08d5f11a47a341a583be0df40d8807d01563f5434d869d1e0e1ecc3d086bb0dc21ce40d28f468d57000475a8687876a33843438cd88d43002c17180f90c8219141e784730a6214dc28f80e5010600043218ebd009a4cac7c641a5834a09b4203827f08224cc49a143eb88e614c429b85350c8219141e780011d763dec79f83b501b60f84350868e87c3013403080830c0e180c2fd8605081e07841a9814b029248fc1f5825707c11a860d8807d02d60744363878d0d3e4e5c055451f836201f43228643054a067c2c7837d03be147c33286a11daa0a0c0688b7104da10fc97346a186fa199434ac3b50d1f3384343c43d19a9147e1be80011d7a3d0476e818915020a1428f8f548b1f06c403e8f7b1db63cfc0c480d1076a10360e88ae715be1b1c21f92fc81f31904322800b079e06c403e8013076e10341be86870b1e140c7a683b501b6338421f80ab0d361ecc35d86e101f20a047b182571f4d1a1e7cc86798a06163e131840e881b022c3208645079e11f40d8807d1ef63cfc7c48b8301b605d423580ab064e1a743d086d927310ede3228643054a067c206837d0b1e19942818f4d076e3ba2332ccd916da0ed41418ed48b1f3d0476e8f990312140c565440d9ef63b6c79f8f8903120ed42818ade8027000475d8ebd1d6a14bc1be801285c70b8c7b3837d00163da43228641079e3cf41da8cd90a0610347bb452588c64de228fc2571f19103e32286070bf619041a583cb03c10b8e005840f0c8a19041e782e3081a13460d8807d088a0df40ef844d0d361ecc370826d04fe1122226c44d1f2a3d2c7e880db27d1113623180ab01be4cca224c04d01c24c2a222c6410aa63dec79f8f891f0a11061da85030a8635aa171c6410c8a002c1e7819f081a191432182a50c82154c220837d05c6140c5658cf91a1e33645b6808d03923b52220c6410aa63dec76d8f3f1f123e1422983b50a863542207c0011d760df432082bb081b11e49b243e183e200d2005c00b260905c6281817080170f8400542e39dd23d347e8818908a62b2215dc6410aa600042978ecb1d8e3ad42a18d0e84a331641288c508017002c982428f81d60a3623880c88017002c04382ab04fa0a3c00086070bf618142cd82bb08f20a3479b8f2f1e563cc47598f231e663b4c207845306a63c14274832d09a63212146c00b0576) (ReplayFast.packedGroup 6 0x17c01a4ee58ace18ac3074115859604549df4ee3837604140ab4ee185f60e3c18f4725837a0ad41d3435b8c4e0d6c31f42e985d21c9276fc26b23493b761ce928e9db70abc1d84ed79dae0f4a76cd2270c9d3b5e3b785549dab15642b84ed38b0a3b4633287709d9f0b641e94ecd84260c721b5c12b06d60c7a765c6590c993b2607f817a9d8f19641bb863e9d8b15542a883d30ede0f32761c56f0d5e1e22760c6550c993afe3558790927f1a6418545058a3a1412489c93f12250e0e1cb8382927f142449f4ebd84420c8a75dc4af097d3ae61fc84c09d6f197c2a64eb58cb6193224bc65b092e1552759c2ef07320cd2758c4af09793abe1c3864c9d5b0bec1904d13870e0c7a684c71305d205fa675c65d05ce0f4a672c7a50c6d332609684be98cb15942b1803498934ed41dd4bff825e0c8a144c2c505112f9e10d831c974b0bc41c24b8383c609da562c08100fe25fa540c7a70f1127ee16c83ca939f1e9c31b497f8ab616f2494c2b517fd2356072888d80b24bd2434d2db22491ee60c7808e881300fc20b84090cd201aa3dac417083a46c23d9c1bb020a05ea3b3c08f0ece07323d8c15b029d1ea61da81ab048d1e8602c930a8f3f15ac307479d871e0c723cdc363074d1c7625784ba85370a6c985437d8e3a0df23cbc1d926e221a4116478d85f60c723c5c46707bd1e1602a930a8f07056c09947818386053a2f5c01725e917962f585e50c991df6066875c8eef031c24f477581c6015c14c930a8edf0abc0e2828e8ec707143b1476d8a8e12323b5c3d7080d1da607e81568ecf4d84361476588f21ca23b1c2bd24951d869c081cc8ebb00e4034475985e20dfa3abc45d01211d560c681168e930c2c37f872307711d1e2a381cc8bcf179c2f0864c8e8b02cc05883ac8e8700cc1ff473f87be4b9239ec0ed09a11ce6193937c8e6b4dfc0354733830a045a395c51f0df91ca615e85ce8e3f0f6c2b742a381fa053a14fc2a30c960a7a38dc2bd07591c663a6848c8e1b00bc083831f044d1c2e1d983a68e0f023c33686928de3069c0c3803b048d1bbe02a80a08ddb039425046e98d42045a370c69d07750f961f383e50c1d06ce0d983de888301a45d284408dbb0af41d746d98e121bf2369c0d100860a1c36946d582a20d46316834a86930d24300835087431c741d046d380f64c7a367c61926591b360d493028873036421c46c78a2a24a235fc07b1de11aee0d4813c8d2306a4348452f800214ba049c07b012509be03f826e82e701f40b9408f80f6023a221c0810885024603d80908d731ea43cf46b78f521e0235ac7a90eb91ac63d4870a8d5f1ea43ba46ab8f6a1ba2226c7a108991aa63d087608d4f1e8436746a18f421aa2281c7b10a050f7e3d883de888b1ec4222469f8f621d1a34ec72b0e511a6e39587188d331cac38346958e561bba347c76f0ed91a1e3b787648cf31dbc3a246778f2e1e2a337c7970f0519ae3cb87428ccf1e5c3bb451f8f72147a332c7b90ef9198e38f87548bf31c7c39945dd8ed61b4a256c78d0959166e3c687628b1f1e34363444b8f66112a292c7b30d99147e3cd85f88a271d9c28944ad8eb212b2281c7570959005633b801489a319bc00a444d8cd60052225c667002911163318014848f0354123437d86fa06c41d0444181ea4b4a21fc9cf1991103e9d39374881b189431f4275810e09d2050c08301410fae044844a8477019411d427d810e09f213bc08704ed09e6043827887a3021c91b427b810e09ea0a7c063029d0556031815482af018c0ab407780c201da04cc0830131027e041809e82a7018c0a9415180c605420bec08502f905ee042817a830302140c0406d886e01b21e4c15b27b10ede032921886a70004765434d80023b22171c0011d890b0e0008ec28577000475e42ad80023ad2136c0011d6109760008eae84af0004756425180023aca125c0011d81091e77b8068848b151c212934483d300ec06b93630d0a1ecc353811683c30a2c38181d78f2e1bb20d2c05525e9060e06b936282ef0e24150414181fa042425e413b81b60ed41654115a63a1b8207cc04d01c24bd2055c3d10c920f22036c00b0c0e17ec036823d028101b6005806d11aa03e2036c261013a0c9c036409b8f621ae2036c00b055e0f141d680b727be4d9c12e800100da3ae2005c0ab00163e82007d2b704d64baa005c0ab1f3a002c04d80ab013a02040b486070bf608f41a681150c8219141e581e1087e003c9e3824102763e347a181b501b60ed498492b08277020409d400f801605a430385fb047a02ac1a681150c82026c32283cb001d05d603d80d1050e010c04740ab8016026c05580011d8a092c7b882571ebe07647d7823d1e2e0cb411686d50f621bc430385fb06a63e4c0b481150c8a19041e78f4901b60ed462482cb04d609fc9d48f828157098c0554171802a4ec436e413b847a3c1c7878f090356036c1da92b104fe0a049d48f0c815702040b48115047a021400086450c0e17ec3208ec11d7a3ac40da83cf0d463ad405583b5275207a413f8353256210fc0ba40ab810208f40008ebd0d463ac475a81b5076a05c475780ef02ee06fc765846b01561a6434e87b10f421b0435881d3027604f4193851703c105de000823d1d62020496d818503961b1436387a10f1a1ac434f813d0156130c230846b0a6a)) (q (ReplayFast.packedGroup 6 0x2bc85f8fd308220304057841d20c542fe24f91e0a15b474c850c417239541be2088fbca0c7127c8e945eb815e17aa0c6d063221e06348375063831e061c8314fd3a14210842128fd30906122c2089201004e005c48c90ab8b4a0ffa851c6130c9d42867e980612142151c80150a19fa601848225093804e005c2df83fea10b0e5c944506d817a008c94a5069817e02f48344fd388323efc7e9506987820eba830c6ff061541562ac856e9e7f3cfc31c45798af20ffa374c6e90121414e7ed902ca02f0e2417083d2925f16bc4974fdb883610848e44fd78b8619327e9c061209e106c9054fd18fe6122c400474985de1d22204c3d708113f3e03280610832109480b4fcd9e6a15ba7e5c93f1da91b7605e806321fe0cb48fa86dd24253f067df8fc09f8f018c7764fc19f820dd40328fc72332018c8828fc1017e02f47e583650fae0cb41d791fa9f8f3f1c7e08fcd06f23f2403190fb083a16cc3f14fcd9f820dd47e384cd1f823f2c1b280bd00ca464c05f87d7065a0ebc8f94fcb86f23f027e4c06300c2413c7fe84cd208d3f1e03184e11f820de43f54fc180c23efc8198fbf1f813f0e03184e1018202bc25292112202481c20e84cd11d13f0603184e123ca475c874841d099a16cc4744fbf818202f42984fbd818202bc24f4fbb873249dc7dac3b91f671a743e04fb180ca018c17d834e9f5f1a2439d841b266d3eb60d781b124e53eae1eb8415080d3e9e58a84ed16593e8e24687358e6a1d427d0c04d01c201da7cfc01f004e00b40198f9ba43e12fa3a5c463089e110c1f9872f0e953e6615c93f49f2f02d405985d09f2b0f8c9504f93836e217a7c8c1971d913e3e62486389f1b153477b922c9f170e447c3d3bd033d3e160138017092e0ffa7c0c06300c205827bfc7a51efb1dcc2b74f7b8c2a18ca7bcc4af1eef18b43074f758cbe49527b9c4bd1ee3130425883fe9edf189c7b6c3650c7d3da62ad856e89c718b42714f6787e215ba7b2c3ab057a17223c2c64b033e1e140ce4f638c5a137a761c55b1d8616da7b0c2ff023e0c8a7afc55f0b6d3d761e582c10bad3d6e8e79035082e47627acd01522f6105c8be4f558d5e1e4a7a9c55b0ae224fe49f877a9ea3020c04385c304420a9a7a7c213053d3d3610983249e970a1c83d4f49890a17527a3c5ff0c7d3d164088f3d105b20b428488229e8701d40b24f41a44e194279fc7a50dfe05fa79ec5110a16241a79bc4a926b13cd633387029e570dcc1b481329e47020c04281a09e3f18a427247e98a1a1fa2454c39d2455225e3d286ff130521b61358087115221b40c4818d215521b64548083010e414c0c39068906309ac2dc48198ab609ac21e85bc90230e2c4594377903202e405b8f2b1022225c1d88029016e053c0ab83771e46210c04180851e3e44621bbc37710da210a40cc89710223cac40c8029016e053c0ab80b9074e20c443683791085162e2c5860e906320c4799c8430a162532796c16b2231226e1c6889a906302ec05c80b7081a195c32a85310b9a3ccc796882d1062211c28c91fe9e5b05ac7964f33810a449a796c8d1127607248a7486d82b621b2469c3790819225e40c88971e56142c4694f218cfa175278ec5c10549238e33b871491a7234c40a48a98106021c042905f2212063c850488f91c622a41cb888e91c70e541ce88e2912f254c1ce88969e37156c2b8489b84260a9a436c083010a226c4364811816e00a40ab88111d6119fe30c867e92c342fc0c6909291373c74856818d20d9222e3ad87bc90db3c84886467f866a18dc33f87ae90d344440c79066902302dc05c83b10222206409a88691022225c43683871e6621e2408cf2b111621a401480b7029e056c7958819026a142c088889b103e0e1c4088f2d11a70e74423489b811202141ca91190a0246fa434c8691e5600a405b814f02b6044440c8135079a21b4095888b0a16204440f83951e59222e285881490db00a405b814f02b63cac44b888b105921a601480b7029e056c795886910da225c49d882d0cbe222e78d88d090db00a405b814f02b63cac40c80bb017221b444588310cbe196c40f85cd072a471a445c0bb0172021478d816b1136197432f85cd1116258244dc0bb01720214469865b11c61734445c39d224d21b605d80b9010a205444d816b0cbe196c44785cd11520e5c8934869805202dc0a7812b0a6e02dc795881901763cd44368879102205ac4458531073a14644344f358222206409a8507112e3cce796839d12a53cae01480b71e56053a797c38b033d3cb630c82f7061a1b6419a48b3810602140cf4819805202dc0a788b310323cae93781569e531ae43de4ecf87123b3a793c3f90e3922ce28588b29e47189432c863e9e43428c0c790609e3b061c0c490549e37020c78e8f1b1e3f42140c4913e9e3b021488c8f1b872a0e644644f1982923bb20f7c64103db07b40f7860e9e2f01fc42f4f15a6960e4497a4f138a6602c42514f1181d6128a787c1d908893c2e0dc93409e13034406d8fda9e0f07640fe4f05837a05ea781c61b0ca13c0690f8ee49dff014403b47b78f6e1e8a77ec55b24693bee2b98ef9a46618d277bc06309c13bd654085b89de7175c778c67d0f553bbe62492209ddb12bc2724eeb8072114c04846e98dd21a4a024c049022d3ba604382b50191042e08592949dcf) (q (ReplayFast.packedGroup 6 0x145477b806300c2401c8248ffb0a86134c493424784be4732101c33904ba09c42aa825d0672080c123841d082e019403190af22a6473487a918d01aa06a43488ba7064e41a48f6457983ee0c442a5cf350ae5091e138824700021044213c0c1015e3df2123c41d082e106c0008411004e005c2bc92028407097419c82710aaa0ce42a5915501aa47541238203240200fc034806321f245540d480d500ca464405f80bd0d12163c0e983b304be46d434883b5064e42e2101c0630a9643e419c915500ca46448ea847d07da096421391710e821dcc37f82028a970ce420884230a96407c8e44797818202bc84984a08a970ce4211825d0902152c3cb47c58c5a3c623cbc00100ca018c8a890f323161a4419685e7064e41a48f5454b8b4a3e12240c0af08220304250444180721102138c2710f2e12043e2854b04be46da3e2c25f236610948da4797883610743cb854b218247823cbd1e504be46ea138c65b08220304057806504e2106c20e87970f361284908479b8cbe02fc05e80630a96455c87f8691064e0cb41d791f48f2f46642a5919484e3019424082712326152c7e74481a3aa475c212854b23a509c6240879b01ae09c412c917084e3109413886570cbe02fc05e88d9075e1e5c76c836310091e5e1b1880689031e6c06b86570cbe02fc05e84810f8a45542128797064e0cb41d788d88f8b076406b86910f8a1b343e587cd17c248a493b479b80c643e487d84250a9643da240c0d70cae197c054848111ba237c3cd48dd8cbe02fc05e8987174e23724c3c06321a1237e06b865f017e02f41da88dd91b20ebc193879691b347bc2a591f28f37237437988de8903195c32d865f084a12044c388d9130a45541da922a867309740318061067224247ee8fcf20863fdc12c900d03b2155432f865b0cae097c801902101ba3c243cd83b50f8a120446c479b80c202fc05e879b20713f7648480611fba41242328259201e15540328061203207640318ffb017e02f432f865704be401c81381a901ba1f1481e83af064e08b49c293410f964a643e647c583520cb41da822d0f8a4b0a7eec90900c202fc05e84190aaa197c32b825f200a40947848fdf0de63f7446e4fdf817e02f403088df1fbb0ed41b183af20753c263ef8807100a0ed476cc7b717c115e62bc864c921301848169031083240ba19cc25d1212018c030854b067240b47f9903102ca15242068807100a1bce3098be11db21e8a19cc25d1212091c85a80af08220304250854b06720184379901f20963f7c20a8fdc8de742d40578411018212848578f08859b0b34292c5250de5407e05790aaa0030a1c9574f0980c217a42ed8f09203e10548104f0980c24104030808b1e12018c20a80451fee400c0d490010ece0a1c12c900ca00302f40308185031240040be84baa16b02bc20880c1094201842ed9050a15f02bc20890ab8182128401380172155412e05780171e2a4d2c823c5c10c990ce606080bd00c60ce22c0c0610b020aea80dc61920134dac9344fc785060a1c8044fc3850a406a484c411018202bc030904f208e106482585510cb612822c0c0c100ca018401392a100db01b41714317862e193212ec909048e104406080bd04ba106c20e858112ae42c4299859d1f85160620880c1015e01942c090b484bb242412380c1017a0194030825d209e40642c08957216214ca2c0cfc112ba160431987a31db2257a484c909018202f412e920b097612bc2964909848e3f04484895c84bb091c7e0895d04ba13bc3f9892702563f1c43d895f0c5a2f8444c90578f4a1bfc93449098822009c00b83ff20ae24227e7c06523223f3c8c75063a2e210948b750578b4a165c4ac8957090a215630a86350f5b3c843d5425d8f5a01847f2825d218a1094863425d80c21eb4031825d08220304057801702c241b442a8f151ef9215685290af0336215482b47ad8f5a107475890cd1fcf030405e85349efb179c250485583121f3a3d6ceb11f0201840318fe10a923fa236ec51f0f45152626687ea848f104406080af00c214dc7e982470a92127c7f3468f8e764cfc9299341001204f22a4c537048e3f047e990bf082201847de9048865718242fe84e4848f418c7e9841110aa10747be86390f5a1a3c2a4850f04b20304057849f048d080e0ec803d01aa1a44034832b0d061a1418692f70a4a080c82a822e848f018c87f9173035200f412383b30db9430612f91b88dbb01948ca806321fe1a4419386dc9efb215420e90631fa610447e080c1015e01947be84a5232a09648b9825f2372035c402879706e60d8c36e4f7d90aa105c7e0859d12ea101449885a512d215647e389890c22193c7be87baa16b127c8ca485590aa3f0485a90bf89e22014092850f108142d68318fd308223f0406080af240a12942f491b5216a4554032919101ae018c87c80bf017a06a43488805174e0c9c1b990b9874e47c285ac065232248142f491b501ae018c87c80bf017a18e43d587ad0cd61a3c2138549007e06a4348850f174e0c9c123870b23e142c63148fc6a0b31bfc18848559fa6104406080af10aa127c8624855a0c63f4c2088027002e105c7de90c107fe019485a856d0af642c401e81d910aa09fc10085250d0a097c85c80d700d1215605780172616416442a828704be42e242ac50d10a9418e7e984110182) (ReplayFast.packedGroup 6 0x171c06385c8880319443de86b10d6e0ccc2fa8584878315647698ed480a7014c2188076840718542ac8f7f0c69063636e86348003030405780630822080c0c6854900020f0420e841b21fe127c03180650002063410185490782107486c841100c209b420d90ff082e43d412f90df0d5a41740668797007604442009105248605848698259031e1ea486a87d921de168c1b287c68803104403183c1083a105c87a806104da106c87f86ad20ba044428a816121a615440c786491f9d0f06031806104da04442088ffb083210547fc8ff50f2e1ab412f8fd91fe20f042008ef71ffa131c36644038cae1542200c06300c209b4088924302c23fb412c818f1fde1f3c14383910fa50f0675888dd098e1f22123c18f078108be340864e83071b5c1174139a77e1b9478b4001840604447c0852d031a100c20d841d000201948ca8733242215540c6841b083a1e6a000c2030222018c03081610f9a080c201818d00c2044403181610f86105c20e84010002091c8a987b501aa06a47c94001831a1004202820308060184088806302c21f0c208841d0002152403286ad0fde41cc89980cd04be44f40c1868325ee0f7c09c82308fdf41b4030811100c605840cd87cf031e061c83347d980c204440318161017a008c1c5817b0fb21f3c3f7816b10d11cce28a84d31dee1faa296c411018202bc24f852d00c61c2e7df84e08a5b0634201841b083a030405e870b09a614b4908470b8e16080a201c18d0806080c26689868e170444366c06300c205843f5440384060634088806300c20584366840308021ff485887ea8d9b0184101811100c605843e1900700ca40642a4818d0d9a0c9c196903d0352018407780c1017a097c81380db038e1bec2c784c309a63f2429980bf017a14dc38581d28d9b1f0c0d4806101de4c4c06d825f204d17ae08884c08a93080c0888eb100c2018c2f58ff3031a080c088815f0a9240c2356c797018202bc00b849f09423c5475a45eb8d9a035406b91370822030405785eb0bd212822f5c411031a106c85686cd019a422c101806321ca03bc0329181007609548b481d9015e009c00b83ff261617ac2b6827f0d5a177410046cd840600ec03486cd0d06080c0c6841d0222018c030815f0f861ccc8a390e7088e06a48ee87cb88d20f7a399c06104060444031815f0f861a0c983818d0836451487281a901de04f420083de8d6706dc35946cd831a105c20e91cc8d4f13ec0b945eb815e005c39992f48b470a1c0ec86d307820ecc34986a7270a3c1c1168307064e0dea1e0c287011d07a616283be831b06348a081e904be44e20f4c203031a168c05e802303d206147c282030b4606347be81e980c6434407781e8831b168c03183c1031a17ac36681a921ee109487c46cd8b46080c06a803b00c62e9c87b91b301de060c34186cd260e14dc35d87cb24092e9e2d1820301aa00ec5d386cc8bd706342d180d5040600ec03185eb174e097c7b990e2974f14dc78c45eb8782097c8e9418d8406063c0c280af00c6005c0c692f520b506360c28203031e02bc0328017031a4bd483c418d8352080c0c280230b4606340c780d50bd62e9c782908e831b0614057801703193e4e97f8182831b4bd40c64f7383521b323e3c0bf017a0e9a1e0c0bf017a018c7c981a90356438c87687c707820eb23e3cf930352018c0d690fb040601841618111082241bc9218f7302c21f1c7e7c1a30f9d3e4e20880c1015e127c2d1820301aa00ec7c9866d8cda1b127c9c5370b46080c06a80bd004607340c28f7d1f0b05ec0c64f738406168c7be818f022210447b98797212a108c84b4f7380c6416c03082c3248642640b090971dee3dca7bec1850bd53dce26587ea8b47080c2d189869e33150c7e94f09831e3c22225c07f03be112a784c0cf0121261e0308063022205843e6ceb10fd5168e1018061205a04443e685a3208a13bc4c385548eab01043aa498780c6018431e81611009168e20880c1015e1284101811100c2018c2088017208a058427788050b463dca497c609097d1f3603080631fee41143e5c4cb0f9313ac2778fc112b91f1e32380c1015e412c250452f8a2a030405e806300c2009c01186050bf609b4950929509d2134c29789248ec30cb434846cd8ec201a2049c287012515363d5863889030764116433984d6486a12ec3991e05080e10185151dee019403180610f96120419c86cd0f9211b43e6902720923fec80c80df09a61f1c12c8f93201e4b340ec822d064e0cb481e825d130e15323e6c7c90a2a3bdc0308419098e153c3e689268f93018428a8ef700c6410c8228ff70a7e132c2a789268d9b0ce428a8ef700c624bc366842521ee132c3f583791262153c27889268d9b1454031920521f2119c12c90630a9e45542a187c90d9924be28a8ef700c6107420d90ff125e46e24c3c0bf017a197c1d7492f88da06dc26987c701ae0f7c37d868325a1120683782030a2a237c06080270902176c2f392a112130eac00548df8c92154246ec411018202bc25289270ba613c4497893091b3197c2a847cd8a8240123e5c2030a2a3bdc031806104be1f2c8168ff3206205942a447cb8a2a3bdc03180610f9a475487184cb0f951f3628a8ef700c6018420e90e709a61f2e0b287ea8673242419c841d0e83106c8f04339a3aa09c621291d284bb)))) (q (q (ReplayFast.packedGroup 6 0x1e3a845c39921154b362848dec9f6b0b147da529783ee4a5a965c16903394b1e9ad8f1a9d8f3b1c2ff926ca58b14345cc52c38a32146c71b52bf8a5e49ac83441e183ee078295ac5190a3628e27e4cfc92567156c2dc52ad858a4874955c72707714aa67aa85d8a54f0ba418652a387ca0ffa94bc2ef1f954a4e30b9244a51f02d429947278cfa1c9a944c0c5093d469608481528fdf12d43074737a34a1fba338c6710e6d068602c81a0a50b186c6da527b858a175a939c6650f1d49c632383d28dc7187c327444d83b6113437193bea4ab0dcc0b34ef59dea18d20f0c1e106151b7630a855f0dba3dea200c61f0801492e17786190665491e23a8532a48b157c84c523f80021f8a91bc6130c32185466252358aca082c2be52198002239428688f0a40f11d47ca520389e22702900c4ed180947fe2af85b897b3186430b8bd8a3df04bc2604c2da3de30ec28b8c2ca3df146c28c8c24982f47bc60b51f5a616068a8f7c50d0a0e30528e7c4ed09e228528e5ca1909de28ea806c56503e113a69a4900d09d146fe2868507190d46ee2848e5aa37329242848a2a8f5b1eb493f5193824a068a2fbc4a90bee464a8dbc5bf1d8146d67da86509e431eac2428f20a367147485151b19de62f828d2cbe10f46489c27c8ff2a3330a042eb51958a3a193a8c9d281097d46460928eb8975f2ebc5cdc5091735463e6508509191146362028f38a317122c30d851b24bd45ce0fb861320c145c61f183eaa0c32f8449fd2350f4a17d483045f18be224fa72cce590a1a141c7004e599cb214247065169824a1302857d0af22d145be2868da6a15f143c85751699c1a1444598515389da13c46db50278a32409a8a8c50d0a0e37f28a7c39905f1397661c85091841384672e85090a0e384272ece5d0a1a3812740ce650a0e3a0260bcc170a1230ba89cd1190a0e14347035137995a141c65151278a1a324288cce130a12397a6a8d1191aa214246b551198a0e14346a751119c12142472a510fa43e12ea886c51d1c79442625d910187da3be287fd2330c6543ee02e83fe8fdf1fbc7af50f9822249a287bc6290c1d43d608884bea1e743cc587850d166943ce288850f1c21435686a850d0a1e2c1a872d0d91aa2144457050d98a1a143c56d50d59c12144459650d1a1a2384c2888b36a1a314342878b10a19b3a0c2868e1aa18f431c60b85111541431e286850f15392a8e60c85111545431602f805b097d43067af92c51e053e8e2e08fa28cf719ec31a474987321d2277ccef91ed142fe7af92c51fe542e69659348a16b0bbc64450af8a0e2c92672c2ef0d7a3392856c51b0c9d426620284ef213218da855c6650f4542663d5866f0b051cae311872aa12b156430a9234a1270bbc311851e9fbb157c7ee508f85ce0f2a845cfb51ff541e6315834ea09307dc8249220a0e716c4608506f8c2a18d2836c1f720d30bbc185489180022242833c05725e9418e79a830ea0bb0b04150505b81ca4bd282cc46f08ee17b2370c6e10f81415e10b82a0a0970004478504985de4eaa823c1c914a9411631485909fb30e247ec504394aa13c450d5041818a0eba81dc1c91345409e28d8e32939f184c4e7502586ba0d22765c3891d95390627884ef1c81407e1ca8eeea03300044805017800223fa807c1c907323bba47cc00111f14036062814e974f00bc0188ba704f9258606180c512c140160179294a007195c3264ffd896a00d27fdc61f073219420c6c55f0c2a06327fcc39717c2499c3ac4ff782fe4a145f0496192c209f23e6c6150f9a3d7a7d7cff31f5e1ef2395c2ef0e5649a27fad26b0ca11fbe30987ef0f113fce30d864e9fdf41643d244b7896e183a71fc51d1c7d3f7e32d85528f871f0c0b242df85be0aa23dbc7b70c6d3f7620285829fb30b641544fd3a0ae48827e7c69924d13f2633b87bf0ca13efe111857c9f5f1e9c5f04fa385c21a027ccc61324693e4e34c817e9f0b2a042dd4f7f80ea05827bec39d27423dce9dc86509ea303647d14edd8c3e3b723b3c0cf0ecd091606c82448e1b03f4386424781b6091a79cc61b0b053cc606c8fae8e970f643a54f2581aa0732789c4711e253c5606b92c68eab03c43aa40938086024a783c03d1e0d1d5e06987568f7301043dc450589561412363c1350d8d1afe01c86be82f706fc0bd4f0980823c2239cc65d202d16060e08f9886d70e1c1b5452f873249da161c0e51e290a6e072829a830301f40408f3100fe3c9479d8f38804f060401892db018a4a840de800a804b009405f827d004602f494a930d00c60184136825101ea0b0c01380c125420b8c23485810a5e0d4c29a84c3035e002c351873907613c660df810c9e2f0e347a843d18cae10320bec1bf02f90ace15983d09e0b141c28689049da7261c45b4ba7818e4a824c3c07d00fe2e924b0c0332541237623c82b7019121a60fb828a8fdf1e9c31a47d99e8e12ea3e9c6af0ae11f3654086368f93176477886388f8f18341a747c382aa1da40b347b581ca027a3d8c28102751ea615b85ca8f370714298423383be08ca3cbc96122451cce31086170c3a3a8a383ced50ae2156c70e45c980721722372c5731eaa175a09fd2b3027d1b360df8ec88d5b15a401a422f8c2608ba340c65d0bd917260668706821b043494a45c78722168e32d90468a9303f419b87b08a5b) (ReplayFast.packedGroup 6 0xe4ca02cf0326b63b52a01c2d907122f8459a8375280319641e953ff97c22cd29fec35f01554fe61aa9282a7ef0d543c653ef81be119c95853c38ab6199c33b93ef0ae13f069e183cf058246c27d5c38905c219741e746d98c3e1b62445c61f111649da498c46d1f55249e23284cd1f550a360748061038a0a32492c46907ba101a491c541035a3c92481c9271246240c492822e9207240c493c923124e24c44928fc0924f1fcc28d8fc1124d248e49187f28883033422053f582663ac2945c3991db149ae935817ea0970e544ae49038fe613b448148298a0e143c4144ef1824a05824afc2030fed257617883809207143448149238a1a248a4abc0d5039624ce9c0806a924b1fcc499851b0a3224924aac7f3124f143448e48f186e605923f9d04b12ba1fcc493895f116b1bcc28a8ef691333bc431a47f38fe6255c00085a111e121ee30585fd069d1fce3f988992096257430b80010c6a23c43d285ab0ee6255476a81f3251622d443d53f385e2147a945c0bf017a0194031835705f60d2492e83ac916b412c4ae86350f4a1dcc2ac856f07da1e8c45a89598dfe0bc42fb851e8fe7412c4ae861700c601843f9895906de18d443d87a505de1bfc945830c92b34fcc825895d0c2e019403082650582412c4ae8061000218d447887ab0b6216ac33e895912aa080c2ec83ed08fa10d29f9d04b12ba185c0f980010c6a23c43d285ab0ee63b544aa504b8b66412a9f8c2f7072a0cca9f7d2b303e6099c150536da5ea0aa2982c2c1079524be2e1892f0af9494e0f6827c82e307640b884808783186c1e042478082091a798c4651e6148961c7936c9f5b0e1c982409381a2024a3dcc0cf0f713c0631392249d8b00cc78046bb834e3eb233ac65f1d891086210803f00d5000e798841b24a61aec00880030ce94fb602780769d9b0e3476653e981d201d425053e7871a1932624cc490c690ef616283bca7cb144464752a7a54e3dda16fc09505bd4f868d6916b0da642328dac39723694f7e0a584e4896f4e1c25b414382860d3a087c5ff0c02043a9eec38b19d54f661cb8be8a7af1fd427887e4a7ab182425d53d38a1225329e8c38b03454f3628a8550a7970e5c4e953b3838a0eb29bec3fd26f943ae19690eaa6f74dec6cd5337a692002a3f7c62d0fdd1cce3999336a2c304942a8819b1e3212f208dc38f0346067c08d9160a33f0bec7724ff5872e3fd44c1485990b2045a8cec28107713e7e1fb8f9e99f74674687850919f54676283850d19f145961408758a2c3021401a515d8c92068a7a5d19d1e964572841d1a3235a0a0c846507f81124eca83ad075233e420c1429164a0eb41d4140828720fd41d683a828322c12d561cc839716a94a6e15d929b00154f26238853285570aac13c53c5855609da944c0b125114f0e1c9922aa77f06ec0a84757808a1d5a9dec165029207041d853b9837604140a753b7804a067c0d18085275603fc9c9805d00164ece1f18034a7630fac2b183e30af94ebe17082a8a75b0ad413e53ab806600bc94a92d9018a4ea6950800aa7470fa4950539f869e0d2c0e08150a5c702c4971539d832e059a9cdd24d09bd4e6615e85d082f305e40ce538fa71e2f4a9bdcd39072a33427bbc39707753ace17d8f768dab1b541a446d9a0d21b647595059a0b24d22348d0e72062460c3489146a6af4d5c9bd51cf872e312a69ac3951a69472e8e791caa72f0d3c9cac1090c1d4e3e754826b1a7112de31684b6a71b0bf417f8034a6fb0e3c1fb937ca70f0c049c3534380ca02fc9a1538b838605929c3c30300694e0e238849ea6fb04bc9bc50e9a30a40cc874869122914dee671839d18e14de67b0832305fa00d24a7c12f064924ce4af894f0a2e24ca9bac4ab0a3a13529b9d21f006a047425e528d8c5a4a329b6c1230649313e1cb8399189d4d567fd93550ca14da62429214a6cf470c8d683b5228d4d961cb837ea6c70e544ff52b5a56a292428e8a3aa6bb294c28b8a46a6af0e649aac39718b51ac635887bc82030404081860ea6a30bc41778c52a68f225c5f05345872e3c0a9a1c063017a0eb41a4533d812a067a99cc0c9012a3e2a99bc6151c994cd61ba83d0a667352c2778d689e8705241b18f42a66311f42aa5101a2021302997c7bb0ee63da2996c9ad09de26aa995c60d09754ca677181608a97152c18553278a1236aa992c4e50f02137a5c6cb890a122e326e2cda70a123712603cc070a12300a990c55b1ecd4c7e2848e78999f184c30c8ccea0c307dc8304c35986e142460f4c1d983a142461a531d850e172298bcc3b0a12308a98ac0e50f414c4e32b8f6ea62329442848a34a61f02cc05883ae9c4f39cc2848e26a61b08d41a74f51889e3d42984c55b0b6d23b628488eca60b0da467553038cbe171475753018a2a14ba97ec6191df14bee968831ca5f30e641dc52f39de649fa977c3ed04054bae1b283d0a5cf4d2c2aa52e5858a46d2971c0b50a694b7e2768a3ca5bb143460c52c58a0e4b12274d3e309d14b5e985819e8be317c42b852d58c52183c356c5670d59384e2848e128f6f184c3db454d8a9a15c2847c65d211d273e17c89cf0f790efe162921d0a8a0efa969c3ed0981078617781e0a5a3082410c8034a59f0dcc67544b5896a3b9270cc5091c311536333854c99cb186467252338c6648cc78d478f9e82)) (q (ReplayFast.packedGroup 6 0x458a13dc2831f8e10748af4275867a3dd432f8eaf019e0b440be806d0cda1d542c0805d04ea0dcc099802f04f509d60b280ab026600bc13a45818cbe1554075855108e250621a3c34701d650621a3c043011e09fc0ba807b0bc20d1c2c08fff2046408415980f507ba3c3c809433d8cda01b419e817c8bc3437c7f8841d21b90cf632f85510c961554238864328420f3c1e984b90bc20cf2499c039011d0cf6238833d09411f2e2848a88867b02cc0e292e307620cf427247558cbe154404587548f0303d409e475d819e064c336806d05a2022c32f855111e226543aac38b1e5e06fc7c3466d8cbe116621685548793197c2238554868f010c034406d8cbe05f42a88193019e0b4404583b30a6e075436286c326fe4d8403681c301fa01740ad878106aa04cc95c8f2e80db197c2aa855101fa017403683cd07160e1c09980ab0386018c238853502920ddc16a828e80db197c2aa806d0aa203f403184b900ba0f241c5838707120f0c0998347284e3d1422c83a3057a433c01a924f0eba40442c0c04302ea3f0c04744598cbe15440e180630aaa11c406493bd25c50f2632f85550aa211c41e9842d284101b63228447001616041e4806d07a505f606782d10326022c9e884590a6e0ecc890866d282a197c0ea86c50d421d542a8817d214e3faa336c5370766033c22c8041032619b40ea44598cbe155406782d1282a022c9e88eb10326197c22c87cb0072255c49981a7035a427c08290a89267197c06782d10326022c9e8941508b21f2c01c83b30a6e24cc0e8495787663f8432f90a702fa42740d389569fc306a44ab47cb9d6215448538fe11fc9116604593d10cbe05f406782d103260ecc29b8fe3034e074436193610f963f9401c8091088e116486147cb8766033c0c9853705a23ac4a0a8fe3034e0744360808b27a201ec85284471fc210743e590c89fc33fa47f084cd1331429606782d1282a3f8c85290a79d62070c25e84b302a142961d980cf032614dc0d381d10d8201ec22390a50f96432a852c3b3019e069c0e886c100f611b41ef4fe39fc6429420e90a6a13f06b40d4909ea8570a0c165542987ce0ffa7aec57b1eb9509e0f68274868f07141a384dd0f8505f62a8817d097950960138250a847163c0e954218bca03ac250541f899a13d23c1c0fd0f05507601c806aa83702c406284a0a82b3ac432f81670aa2058425e835f038604260848156a77f006c9df434585ee0e0219fc345067e02aa168c65f05a203a42aa45778aee3d7208ac1db05020452890c0ef22414efe01883fea6330ffc867c0330062433a890c1a9031e010442c81d2a19f0c141f246c9956a1424558467580fe0a0495842d180c2197ca0a855106e60b44042867507161ecc36693be85a3197ca0a83b30a6e433c0d381d30d921be42aa855126323ac40ac9121085e0dcc23883b30942174c17382d121b5433e32f941526323ac40ac912106e6433a98cc65f282a15542a8931906e6507405553198cbe1554a0d8550a24306a41d9853703a61b1498c9120a83b07149d251218cbe505409a8555277e04941b9855108e20184a0d80ab038a3d1436687630a6a130c09e80f52241506e238842f28330b9c2505417a2fa0cb48de5415802615529dfc37302c51a5e2fc8696a4b32bfc579851915e1490632b85548edb070c920474781ba1d1a082c105277d013e0279258889710643b641838896060aa09cfa104c905de2e08176a823056ca04c0fd02a54ffe0a48164927f04ac19245f1927e17bc2f8493f927e18d2967c38b259d123e231848e9ebb017c1134f5582223ac24e7c4ed139d3ca60978ee0966b18543274b319e52194a596ced5280a1dcc1c987911eb92b8624283f1154317547aa856e8d4f34741ce8cac8b7f2b8435393ff0b7e2cd42d78b330c8e192c5978aa105b2174c2d485c495430dd41e583931e061efc55085a9165916fe9ff8b2f0d4e16fc5998b3128122c12a07d22b260a46c2a04cbe10f4a1eac3c3867d15173d7c22885d48b7f17042df8a8b165a2cc4a04940d8f4a2f829ffc59d27fd502e9828650a8131e1ca0492b2a7ff2ccc2cf8b350c26165c5968be10f4a1eac3c3867d16622c149fbcef92612113c2ea530587264c129e1c3a501554bc61c982290695418633787be9eb70e1c9fb4aa18ab2199c337867d0ade3ce42ea84130b662bca353cae11eb61e943d587a30ee619f491386a70b3e0dd432c8b2f0b522cb42d78b331e063b542eb839305820f2c1c4940a8d4f2b3459a922b15c241845968f5b0f4a1bfc1ce8ab727862a844c185a516660bc459a8ff7073e1e8c91387ab0cfa20bc85186a70baa4fbc8d846a78e2217548d88467058e0a049e7838525e203c435353c3870e086c9fb506195c22cd43098f5b0f46489c3d5867d27fe2ccc9e18a8b20c22a841b486510bae0e4c16080aaa7872b847ad87ab07120b649e18b30a80f0d74055540383724fba9ffcf5b0f4a1dcc2d8859d15e62cbc2ac8f6716093d6e9ff8b3317c22cd42cf83750b5216cc5978b2d15e61564a0182c104c2175c3c887930ee61adc2b78f3907da105c2098f5b205e11cc273540397c22cd42cf8b2f0b522cb42ac865906ea500ca0594070ae20e1c3bd8acd15421a644c1540b951607dc550838707a54ffe2d793fea81309ac56654078b3e0dd432c8b2f0796) (q (ReplayFast.packedGroup 6 0x3cd60fb8fca857315c479a82b88daf39ec0b58b4481271b5c9b0809302e915a62b4827ca0c315647f990611e71518e32f8eae8f1f1e3c2ea546189ca03f4992430f86c22de215cc2f1061d08ee13282b90475517e32c945e8307077c0c1545f870e0db4a2ec31d0a93180431f43178bfe181418b863e82b711240af414f895e3ac425d805d07fe00c41f383e309be13940e1815b2712053c2a4800b1ef150fe1c9943ea8b70bdc35e50a98ab21eec3de87730d6e42a2a2cc6b71e711a5e02283f30d2e0242185c1f70ee61bfc1858570912f225c93f5457a4da0de47a35455872e0be26f4cde91baa13b46de419b821a066a16bc2d70cba4daaa27c2e507a54ece15e81c5289e4ecc1c59393a726068a9d9c2bd2765514e50b85091425000e2328002a8a306a40e6544f9e5e0eb2997d4350ad6498c00e81328a970bc42a546e3a65e1b8aa26c46d0a82131c20390a509e9512e1ca839d1a9551260cf80550339511e13591fe9ffb040c7fe48d786de04ac25e860d096212cc46b48e38b72238c1bf544598ca08849e55443871a08849bc505b80aa416aa20cc4f18c51f2624287c8a7f3121c2ea4359870e3d6c02d93f8824f0bec1ac8127064150fe133837ea4630e440ce41498c2e185430c86130c2238ec6558e6f14a6052491884e4a87b0bec1ac928ca87716747374ebd871a3af2955d2ab0bad50e61c682130ded50de58f85111bf51c9e23e854e877b0b141de87270bad50d6018801f026550ce28b8e52a86338d428d8e56a85f396c9618e78a85b141c28585bea48f06fc9234589880a1622a13c65f07160f32550c559154150669d383aca797170c2be53bd87ee12ea5ffc38f17fd4e56135875ca7230714299537b843e04c419145fd8c1617f41a5537188ce06e41ef51cf81b64d024eac9d5239e0e641ce89ec8da7063c369536b87160f3a9b1c2b10bbe0baa3c5c0dd0f15495e1c393f88df7106c92b468f83b200f492b82010d171774345400d88ca06a420c84cd0d1e003437d468f88321a3a9aec92901551a3e0d484cd0d1d4d5e0d583b503a508b6196822ca58f0354035468f8d1e101a3b5c4130ed54b0606c9390a57307040ab4107820e4e52954c1c50a694a1603f93409dcf0f9477352678386054292bc0d900d5174615b84770ba137f623a93a29a63495c118458d8bb612820c9c13b076a06ac0c9429985324c522c5c58d0b15337625e926d1d9133162858dfc98d3170416e90c2868f0d1c69883951989315e65e8d89072a34a25c3cb8718d20e7466e4b8787320e5c62a4b57868e0e641cb8c5696ab2d545ab8b67073a2e1a5aacb5516ca0e545bb51cf93aa4d8c50849d593aa27aa87bd35726f54366633839d19b526c64d785071361138e0a684e2a0bf292c2848a2c8da303b4368448f889e123a39ac0d9084a1cd424846fb8df61a3c78ec011080d27569e589d49ad32f745af81f71959314e1cb839918a5343607493ec927b0e648e7493b9a1a327c1ca8d689223187494248d7a5a20c82468cc730a222aba456d0d91a81226e25790f6909f1a749dd481f903e213a00cc0190056089c9548f1c90ef0b14168482da442499c90d481f903e235c46888cf115a0236135808c8237020c043889a811b02240418087010a023483e905f087a05ac45f40218042020c016801900563cf443b811b105924364888509127921e643c890d0a0e241a43cc5090a1a24ea43bc8790a1221da954c01900564aa278ec3911e394ad630684bc9e47037c08a4947871e04bc7914837927a142c41b483f928e142c41f52a985ba089a953c3ed0e39489604180870c8e1924153516384d60b4278ec083010e3c728afc2f1254d0e9e05c80b71e8a0e9a89dc65d1d5d448605c80b707593d2e1358f4aa1ff06240e649fb805a00641ff4979871227ea431c86312f209ac46050f584264892760c5c11d81437e30b8d0fa1fe3da2566cacd1a1e143c5654acd8a16141c56650dd9656143c72f4fbf8b860ff47df50cb854e432607192f4a1870e3410982a082270bd4089830ca1533b542c281f304520992853c61926d641a2185c5f506154296974875e8cd319a4492509f88de128259bd2c10add16fe2df8b36a13b1194246505da5d21cb2811c23b04c9108606c8420a04314a42a848279e7a209a624c6191891404e0b0826302c53e362938f8ca0234ad49ae8a5e870b0bc41358384a0174b1c3284ef58abe3bd27ffc37513f53fc61ca921b0772099c82e4feb8ab618d43d287a31fd33be47f2c3ed12b13f8e2888a2a9fc307dc2f84743803a1d0a7e3c0d726e13f0e87a830e896f12dc01a4f0fa55215ca292c0d703b600f414082cb0a4a07f266fc0d901aa44ea635c0d7038d1b4e1da86d2951314245804957a7520f8c0054783895e3ac425d805d0f052266758878d80ba12ea3aec39d05ee0dfa3aac11525651c3e23c81d08127144404946f786ae1e32361c19b058606722f0c31f0c8a183a1e4d40514f90d1e6c88cdf073a31aa19ec2b704f90b4690d83950e1d09ee44c85d884eb00f403541d1857a17320c9c1d102fb163c37b406d819e0b441e4866d0b024a6c06782d1032605f403683b30a6e075436286c326c20f24336875d0eaa0cf432f85550aa211c4360937f0d9a0d1c2c0805d1d5e3dd413a88f1026626340178f5d011641d413d900b083a) (ReplayFast.packedGroup 6 0x10d41f684511d8522460b0923e90e721542d585a9202d215642a80010c2a1f7c31a87a3244e22bc9a2890090ab16ac42a8873108315fc06080bf12da173c7d788410a2a3bdc495487390aa00042d885a511e5215642a887291070e548ce921a90e7000443988830b6223b2441c509128921ce00088e50b62246242ad06f0f4a1dcc2ac856d0c6215fc03085d30ade0fb42da843508fa21521d7c0c1015e128a0b0c3af06c60582420c0630de6232c26384cb21f9204e1c882a0901b185477941618002058447688e48faf3d7c878416190261f5c1d7836f06f2018c03081610222203442085111239203630c86350f4a1bfc934880d0a2221ca409c3af06de204c1d7837911f9204e3eb85a10b562244441881310f9224630c86350f4a1bfc03192690222404a409c203100b0fb48b447eb8722170c801470b80c61c2c481432da2660cb486947d7902601840318ef0875f438480c8891100a257c3f58807075e4d0c3eb47cf8fce14443e7495f8e3a42c479383ed12be1ff2870c06300c2059244ec89d0406227a44ac2031105204e4098511112925260d681cc91fb24742848948875f1f7c05f80bd064e0e641d788fca15304bc1c784bf0c1a0c7a80cc06300c2059491f48fd80c643b487084cd238522469a185af0b5222442d987df00c2406430f800111fa23cc7fd87bf0cfa175c160859f215223da876c06500c643b280cc5b3203122462d988909da31564202856f1da23ce2876d41721d943be2e093e69197018c90684d3220d206e7af90ee8fbf1f7c40d851111951f7e03180611de21f7a0d0c05d03410dae09592b506d5467e2868ce682b73b8c0ad4c2f8c4e488a2dbc5b70ba930b661694a1185d419603d808120c9436e9178ec8896f18b4272832b0c0a183425b507d8c2e52223f7c07f00f6020483e44b78fde12da7afcf5f09a6132c8f84f5fa3e613348fd4f4da1c20ed486d4ef5898e438a1f4c3e9233d32563b987871ed211547af4b338c2a3bd2521c50d0b7f14442df480b89de290a24dc49b0bd909be73f8e490a363a5a0efc1df04dd0ace1c68f4c845b0acc405834a836b2ccc586850f1c1d04fe0da832d027e08b246ec08711b906ce03e81b295af31dc657840519292ab605880c509490cbe1978aad15ad5286620851d184d44368868e82a93b146428b8dbc8b6f113c2db5229a44248a47fd4f7b9ef62a0654091fe95eb368c2888af4a91f133449253fb80764feaa3cc0eb09494d568e58a22a6030d5c770528b8c1a12c425992d117fd1b863708f028d9b3c6436684bc97e3131c26590ec965306fc23a929500624a823c1c50916511b5e1c886d70f0643cc1c88649071a12bca474ac18c4a51e2553c59f21e51e0e1c8878311bf143c553478395821e0c1788f550dae0e4494381490a16237a5edc50b1b7d2b7e49e8cf4958707b414f4ac18dae0e441c690c6954f141c2868b0291bf1424582478387222b3436bcf5511be2b7c560839505ee52743c18391071a2b0c553830d0dfa489c9bb83450dae187c9aa4ac391be2b7c560864907220e345618619072a18d43d287a30aa21c449138515068a4214554816b18752b0e30c94a09583237c324878315be0e441c68f55158231442a8851525152b0669c8bf1155749a454ac6fd0aa2489c98048df95be0e34a4e83910f062aac56188df0a2a2a547aa926b1582142c654478387a218941c8838d095e1e0a54acbdb0a162a52a50c2f7250d138e29484e2a93f020c14f549d8f8a52729dac3bb276a2f82a4ec391071a526a553cc390a162a9aa4dc62d11323ac409980fd1dd9269ea4d89a6a92b14245884c519a36142c56b4adf87120e4456dcc5115be142456d4c518a1614446a74aab98a2142c5554ac39956142c561432f955a0cba10ac207042a00d20e9c0db059605f40e94aada92a2bac1ce8aaca937142c52954998a1635da599c50d0a222ccaa4bc395068952561cb83951585524e0e48f76a92309249e3829ea91f189420687838f06139281dd03b14b149ae935908498af061c7bb4b87970e315aa46c39712b9522e30086070c1a494a17cc39d05f149de1ce9276a91318643098c9ea90f185c3098e3aa85704640948034a1ff069c87f400d81ba0032856c61d21590346068942a9fff0e247ff4c6b80fe31aa16fc38b05bd1dae232876aa6f70e349bd536381d64d8a87ac36f21e9013e0ac804e8aef079c2bb4cdf81ae337aa0ec0cd283905de17081769263131c49853c386be4f0a399c6310e654ebe2e093ae913312bc44c4ec5805a3b129cbc303272d521630b9098a76f19149db470d80361c32399c6130e654ebe1c493ae9b5f36bc6e5851b1b7d49f602d927ca1ff033c87f478186f20f420d7c1af0f0105760ae8d0c92670a0c499548384c246b2a40c05907c60ffa800c0d1200151fe0de8ee8878f0f0c1e3864c856f0adc5c147c78bfe1f1a829d05323a551f6096811d0d5940ee81d8a0aa8f704ac7585479829e1032a3bc5c1247514ce9248471016214caa3ac3911d8151ce09483fb097d51c632b863e82830424780814102a10426084876909793b5e32f838b1dae509aa37c3f509753bce7798634a8db11e42e6546b82224b2aa34c2392049519e30d878ea8cb15647b350578b860e2416c90569f9718547e58202a42b122c90a4fcb87da41bc3d289590f45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ff44c24539864624f433d8adf0f4a1c4429c8bdb05ee0d140b488a90c3230449438fe1022248c45ca4bdb95be1e943888c8317aa45cc7fb895d16b204440b492308a7324f49158cf48647405c48e8f5f064614e41ce88f48a7323d45ed88910a7131269e68ed897b7186431987b70f4a1c441a284fb084e2bc247acaff0a16372a191d017123a3d7c49e88f5203224f4191812b17c23b643d28711068a13ec50b4323927a0c8a29cced90a722f6c92c4323897a130430683ed0c322f8477d87a50f5e07cc3888ed70d3a0c8c1a28c4911060e340c58a82a0334064812c7a515bd23d647a88d714354066388834515fe352c0c58c48a02f24744684f5f99ce312c30c8f5f19dd3ff632f936a9fcf2f847e8c7a3244e18643284fcb86d20aca7afc12f10e613040f98f5e9f7b4d4c9254fb98892059a427c2c5109d23b640888ed11b122464488ed895bf18d45f08619190524f649e8c5f127a512c669493d95be0e5449e8c829f6314446ce4aed884e2bb27cdc5591f953e062878a189dcf09ac9594afb9dce2bea7afc3ed1df522ee25788ba9e5719fc25e4aed95e214245764f21958e143c6764ef79de214442878da09de32bcc2868aec843f0e3425f8161096612c410f820d0069339e563851119cd3ba616982db01913b9e2888da895fb36ac2888afc9daf2b64762c5111a753b0e25e84c109620ffc6edc0590345369696c936a9b474a547974d9f9b5614246e44c659b4a14246e14b919b8e14246d44b2d87da17dc672470b8e16368a4c4cc770a1a31ca4c2d19f19d925ee2f5817e92ef34ec2868d4092ab04bc25e8873098212c44aa4975a63212ea4b9d2011811041e0838dce92db36ac2868dd292d330244b1c50d180519ee6778ddd1bb6350c63c867b1815257e073807692ab017c1ff4945825e4c02496c6090b2124ae0de819c923b251c0978901097924668b0926d024a13042aa855100b23c64361423f85ca08fa487c0e3013d00060008f9a91bb000446e44b7800212da481c00124f92406000928a842b000410a48ff800250aa47ec00128f923ce000947e91db000476b48d78002235a474c001288523960009444918700047fe46ad80021ab245dc00125a90b5e00082d6914f000498d489f80023b9a44ec00118c908fe000823e912b00048874887800241fa43ec00126e52156000938c908300049be483380024de2414c001270d201e00093389003000496847fd80023ee23f9c0011d891f9e0008ee88ec700043b1476f80021dba147c001051d1f8e000923c81930004064477f800248b201ac001006919fe000921e8aa71e1c3bf4173a836154a04dc2f7292e0e5433f86bb077603d40c581730136144a33dc3950c320bc494386cf0cf604440b482c524622e423e7c43d1d851c2e2848dc0884f14442858d9e875f1e4493d41078a1a3692060c00125f502f61b980aa80c73c84319402581fa054200bc10702a100063858001002e4cd47f3870b11b2000200bc001018202f400b871d120614d446c4017802e000421688cb0e15005e0008063075e197c1c58017004a0304a108554875f1fcc80b801700020b9c42a82c110021f8c7e884f10bb21e4c3d3927f100d018e42a87ce80c30f5c1f9401780c2005c21685b1075e000406080bd11b2008e38e8534802f000400b838b00c20094213401780c6018401180170fce04cc758890311d21fde21684c08fcf3e0445d90e080c7018c000838706d202fe32f83d280c700041b480610fe63ef421690a9105101863f38063017e0184472406584420aa2030c00100ca01841b485ab04ca21040f98001115e018421a83ed1df6243c28888328fcf018c472800100c21fcc21a83ed0b5616c42d0836b10021fdc3fe87e7090e2a82420c6111f62186430a85a1113d018e05f88e500c6018421a83ed0b56168444a887c80c702fc4728841000201940318061110e0d748128265072616ac0f985f1245625b2443c061086a0fb42d585a11139210605f88e50b5601842d085b1086a0fb430c86350f4a1dcc4208f6920aa25ca420c84112c502fe472806111e610d44b485a112ea156400080bf06ba229c476888707da41543b8877b0d32230c0bf88f9a12623de08884a9097923ce2d588e4817f030405f806500c6018413285b10b5616840f9896912ea3b543b8922711ee229c4c485cf11e63c0a47bc00100ca018c47b48ed8b6216ac2d088ed12d123de8128393280a2622476c97511da2612479d0eb078123b6000838706d22554032806104ca07cc000865f165a2622474c0610002505491f48e5a4320004465c65f0aa922ee0008023002e3caa45ad2b5063d22be32f838b07a5224628a88d882c305841914451825e1142439c12f256a2ffa0eac51b23c9073e95a8322814b075405281ce90ab0004031806111e11f7e232840688a32ffc0b0c60d097d02be2e1923a8003000406080af08a221540b088f710e612843ef416188a205842d087fc90e7167c2d088fe8fbf0004228889110e61f7c45788b50b422402457c5a111d11f7e3ef892d1dee14544bb8ed9072e22ea448c5970b5623da439c87311f211442d0897290e7185c2288161247e018421a83ed1df216844b1485588a200042ce85b111ed114642a88af112216c44c2887312d22474228897a915f16cc448445180c232543c885d508fa) (ReplayFast.packedGroup 6 0x4eea69ac2c507724be469a4989872e4a622dcc6190c661eac33e87a50f0e48cc2ad929925e616e41ce8988a72f1e443dd940b0bad4e361b483870c1a12cc9c3c4b101814df64548acca6f32c1c7b49373a5fa2c942848b0aa5fb142c2888e00902b243479e883b25fa20529b6c3fb203f0fd46768f2a931b45bca4b901f031626322b3c0290acd4dae43c84bb098212c46765353816602c41d8936aa6874f4407f8f2ea673049491846b18d62194257ed1512221295657e8a54a5bf4b7c52a46a78a1e3a0c35386509a3b2954287899e959f2b3c2878d1c8d871b0c8b4523f940e3fec5344f7f8c8e192415046c387f63dfc77181090d86070c2a74225825e114425f8225247d4c060a99409096612f295cc16526024ae299acabf167e2a44574833915a92c1e5838cc58a223312582c507160947ce8f98c18a64f0e2416c80bea63704447e9530182ce03f40b24e558cfe3952419c21f07f60fd41098832a5f7409c43e52dd8cfe3954099803507ea000272ace550979409e1fa88949cab51bc47f4c55a04e395231bcc550d321ebc31b92d58c32185465b4c55930641a462a4b57803a081c9b6434796ae0d1a64cc615193138fea1885191c7d36266c48cbca5a349bc90c52bf87f60fd442a528f824a059a945cba30a1a2ef293ecd230a1a341a17fc60d05fe4c92644c1c50382138216bc0b3016202d41d882d6956f322455b526b99aa4e546ab4ab79562143455b4c998c2e186464c510d8a12143472b49a1a21a268292ccabb0a22323292ac50f195d492e2d28168a47f084433f4c1f8166307a91ec75d22711f8e0978f9f10e612f425987e282b70dcc0ad52399d6250d469f504b8c6205a26c2d01f030e412a586cd85161a14245934d858a22142c7014d259ab214445744bc19d2632ec5e08d2522de361260fc3b11ff92a9660f8511154943be1fb82fd19d9056e1c5926f024a068c0ad819c9e7743bc6348f3b001548b69d48eb4a4472a742848a9ea43f14442858c869913143c64445bf89e216fc5154c898a22322290cc629095e4806a308eb0a33f467c4cf51f38a1230c2837d06f1a39467e2888a2ca33b2ae42888c8a9f670e6497c8fb30ca1464e1d48b87238536266c48e95178a34a48b7c26b1059459607e9266a2c30fdc43e515f80ae016c0d1515387fa0fdc896c8291ef212bc870889c9c6b37c42848e34a21f37c42888b16a21b144451751058cbe48e287ec21b0ded43e616c88aea1e3170c7ba50ed843a082c01a47b78cfe1eda875c3cd0aa21dbc2aa40658b86019284dcced11d1413e28585111bfd2bfe25784e28883404484d904f220a110489646cf8d9e2bfa870c62d27bd434e4d081c914ad42c62878d7a912f49fc3d7869d0f4a1c441cb889722ca4eea854c5091cdd41fe32d8918947f13b451f506f8a1a33f2824c23510f9409600d930aa0330e2c8c94e55a21a395280bd449201f4c2c7974fe7a2a637427e8c0b1251d3106611850d188115a615a85689ebf1b5c15347f3803e1fca790c2fb0676054407e831e8acf18242b384bd19db04c467647b791fe12f23c6c12102bd14f63c684bc877749fc3d7869d077614f43db4ef1897a12eca1a90fa9bd3291c2768a5e963b143c58e4c3da5ba30f23bfc77f0aa936fe28e90849b4f142c5274d4186aa3ca2664c3fb199134fe44c83ff0e3912de0a584b699db047c01a4b07964214245834ae395c631e62858d6c82870c0c0a142e993060ba49dd4c77825a21f263ac075024a4952624c50d1c2d2bf62868a2c95f34e5c9cf41278432049a393c5150e4d2b7e6d3851115f1286e8b78dd093af3cdc28f49899e461752448c2d91ffa0e4c44840bf86e602fa456c629029d19ee87c8eb0884f07cc5ff432382d225b40b48afd02d20c8c32d8919144505a6213832302d219ec4568989158e3bc41ce865d189126260b488f4915b05a4468467b82d20c8c49e88d111ea262433d8f21115a275c9da81c914364e843889024943705ac6df49d795e64ed42a08ed88cf749fc3db867b0f4a1ebc388869d068a49640b58d3f292636fa4c4c93d0cb63122367c50f1ba919ee6698ac7201e33b20b4c16907160c8c33d86cf1312049476149898a0e285a367cced1b9a1b3c6048f9b0b3a373a367c36b143119ee0b483230d9e19ec44846d98e8612ea367c65d131119ee1c982e71ff905a649e83230cf605a44eb86cf0db235044e78d3d24de280236cd2290db249bc76c8a159b5e146428e8db09357251c48046d9a6aa3ac4088812f14322704935854122bd1b3e33d89d7064624f40b483a90cb62464500865b14361b3c48e837b1f3a51dc36c8eb10222154428a926b13811b664e089ab142a07dc36c84cb257d275e191893d0cf605a44eb8ced139e33a493789ee93af196c48c89ee82d333d46ef89d702d237a49378a2482d348843d28711144a0d140928169033a48c41c78b95209230424ebc65b1313246451246cf8cb64f3476e467b927a0c8c641867b18ee273c4eb926f18e919ee32d891913ad14e61358fc886470c8c6e4932706470c8c67388d115be23d2191c3230a7219ec367898917b62b7e1ce8fd115bd2f6e6d685091b9526266418bdb07262f548b98b5905b23ff44c44bdba456320a367c38b1bbe31e4605839d0d9e51ac7fb467b99de312c5f48cf522e62da47f382d90726)) (q (ReplayFast.packedGroup 6 0x18bc0b083f707fa15d4474885509720c743078263069905861c68f61119204c40b049ad8c620c242da49a7933e411c503494fa8ca28c224dc65b093524ce1c4933c8897033449942bd81ba112a001c0d50005089615e894704491f8e4a387e2927f19647ff493780fa4192496c6450c860c4a480c03d258123d61bc816291d33c5c474478b835a1e2a0c9c0db032523960868cdc91b713bc86f444b88ca112a464cf1711c918863108fdc8613168418448419fc226da2fac9a9067226f2184c59d0b2e18c419185f51082232418488db1976325c30b80631915236e2fa86310646210446483090c721e8c913923e861318e43d286ff0ee61e8c2ad8f691e364c8444783ed061217dc28f8617190923264208631064617d47e989e10c721e9479f8fd30ee64c8462648418c620c8c4208115107d210631c87a50ee617d49908115104517d62cb8a63022a210431883230bea30747f089b70222230e1c88ec29183142473a48bf8a1229322facc1d0c721e9437f87731fa60c3465c85f51ece323a420c5a1108122b6242921c914b2f7c9908bd6911f18e43d286ff0ee6156c5968f6890e72a649148aa8908f4b4c7b448418d4e21042cb86310646211c5c3929914d1210608a85970c620c8c4208c1c90c70fb440048478ab618e43d287730dfe4c847b483ed0bee339490f8ab090832f6431987a50ee62a8c41dd321107520fe6218bdf24522fea41dca9d104f142c60a482397ea2f5c9148c22857b251c4204115822a0af440ac36f071a084c49f46a7946214444d142bd822a0af42d0834f85b23f2c1b4838d0262208c9e3927121850c4e15482a705a609f215ec11506263b34a1c82bd05ff180417f42bd822a50e483e8313056604c410982bd0b2e1684318859d0646205441182c1069e13bc35389db1f662812411cecd042609947d080771e9e02cca454815822a50e418982b304260af42d09491278e092482d90c30c8e20542aa91ca902b15549ef43138b2e16844568312900339647b48afc8fff4bf45854313822a084c126859728721684318832320fa18d43d2877310e6200418984bb26f64de458387ff0c1219fc1f8881509de289a40ac1f104ce41f431a87a50f0e1dcc9bc8b0707e24acc40a434fa0fa18cc3d7869d069e05a49798d24902b38a453f8c8e90030fb4456907d0c6a1e943b993788fff20544868f3d07e2208a189c60d062612fa08ac59702291fee30684b3096220041904797a6da12ea387cd570a222b9a353c6a711e91c362778a048d4f13bc52343a7a33a0e9c2b3cab3157a2ac41f890de874f14444ec434f93aa0ee2163c16916aa0cbc288926a82d35264575414380f6400208ac59d02d20dac08a814302d104560b4836b02d204541b788d7010e236c45288c110c60e9c1ca91a082d304540b4862b05f608e41ab834f058e0e1c7ad870d05f618ac1ab823906960d3c0e083871e42251441f86a6858f05a417d862b06ae08e41a5834f0382506416384b582a2159c57c42c78b420b1a0b4d2190e1e045466781690c661e9438884b50ff604bc6d387968ff70da44f98d12896b3d149c684b50a1e49d43cbcad5167e2afc5489395168505a6318880b0b4205a2387c115199e18c431a87a50ee648642d0832310162f043cb8947025e240425f83ed1ed21c3c6634797999e18d43d287111b4e4cd2387ca7f1d4d12d65dd8e8919663a349ca8d20857b0e3c4a74115822a0af41b5814386ae18ac11c82fb069644841ab82fb0c5608e41a5834f0382050c09386ad0e36164215ec11505f618ac1ab8239069e168425a82bd070e3d6c3868f5b03e60bec315835704720d2c1a781c1070e3c8430983930d4e1ffc80587fa8d4f3d6c104835924ae230c1ac82fb0c560d5c11c834b0d5a3d8c3879044858f0bec315835704720d2c1a781c128324f043a283ad058e02e417c44b585f618ac1ab823906960d3c0e082bd070e12d479045b98a16525225ad279134d0af617d862b06ae08e41a5834f038250649e08745075a02e415e82c705f23c84496831b09790be617d862b06ae08e41a7814b096a2002163c3571d5a4fb413241158b4218c419182c705f20dac2dc86a7022a0ea409588d7010a020c4a388bf111e1e5c41d46a789de235c4a388268b730dac2dc83a90256235c0428083128e211c464888f0f2d16e6277893711ad0be616385a105f218c419185b9135a1a9c1c383690cbe2ce2569cad30a22340259cd299260a4bca353d07d0c661ebc34e81150d4e29fe9148a0a935b41f42dc89ad14ee29a491981f324ba27ce3039302935b41f44f5863313762ce4508916f13fd16e62778a4713e6276c4d68a3d14820bdc1ce826b0ab6238a17cc5a1058e472c53f82f907663d149c684bd025e16e217cd07d0c661e8c913811513ca48a46be8d6505f2338253fca7f1e8a4e3425e812f21a129fe83e86331b1229fc6658b399b2e1ebc34e8d35137529fe91981f310e64ea2163d47b2431045693f87a50f0e184c94c92f3170e2d5495982c724660b1413581148d4f31649d08b608b7342bc56686a721a249fc2dc87a514fe1e1c77346a7a26e186491087a326fa489c3538b38a7bf434455b922921c9159e0178566a76b086402e8324a753439456690af0c721e94388898d156d2d7e6768801064929fe53f850f16bd4e8663692f9858a) (q (ReplayFast.packedGroup 6 0x18c433e842b06f606dc179832d16ba49ec2d28c9c85e7326410b85a5101a0cb464e41b78c620dec64c86330f4a1dcc1d381b707da3da41968c96836f157c3d187010f5619bc3d286ff0bee1af417a82f30ace101426a858709ae06dc96445678ee6325c9908c84874f1dcc4524155844a03b40f48309193218cc3d5867d0cd631b464d8155074e2d8493d85a5198d0e9e45083a70b4a0fb46639369191d055664c81550c6508960768309193218cc3d28773044a326431987ab0cfa16946608f4919190e9e2e18217279624bc91a856318ed089665f8cb7264232320aac7a50ee6232465c40ed8612326431987a50f0e03b40aa82251a8e2de46a2944719a5089618481e901da055448e8c990c66287450f904b0b4a157c3d5867d0f4a1bfc3d18179169249ec607415581da0c2464c863302aa282c50482251416157c64c9098844b1e943c38b7d288e335a0aac2250b4a10ac0aa83a70abe03b418494850abe326431987ab0f4a1bfc3d181790cfa19bc615927b0c6d08962158155074e157c0768309193218cc3d187a50dfe08940bc89ca844b18cc3d28711044910ae48e81e8874f055407681e90612326448e83a70b4a18cc3d5867d14da26d490e8485145d0e9e31987a50e222984112c88f0be9055607681e9061232643198631123a0dec60e884102aa08942d28a62844b1eac33e8225065b10148ea42259756393c4568df282ab3a3c2d2832d1d361f2470e40ed81da07a41848c990c6618c450f924b0f5619bc64c86312096085c112837b143a203451040ed8612326431987a50ee603b450581550b4a28242af90991ac64c846a641558c620c2464c863303d203b4505891d06f61eac33783a70c4205546b343a7861203b4504415398524c8460940ed8612326431987a50f5619bc3d181e901da247437f81530abe196c0bcc8f924d105562af86330f5619f433785d5101a160c03181f3042e104c77d8dee82a70c249148a7081db07a41c88309193218cc3d286ff0c6203b42e082dd123a0dec60e906903e604de15082a9076e504a076c1e9072206141848c990c661e8c91387ab0cfa19ac3d286ff0c620e9c1bd8c1d20d249a4088804714d6159c2028153026e045c5188a7301da121434485d91f8e10aa0a9d0e302a605e40aa456784ba39421d3c7ab0cd60c244d5812f042612fc11283ed14d6080c70a8e4726d23a4a0f4c30903d2326431987ab0cde1a3c55e88e9155d07a62b3851103d2280a166cbf70c422ff20f4c56703d2142c50b41e98c5e159c16683a70612326435385a50c6614443d7869d0f5619bc4ed81e88cb718844e241e9939a29b44da8fd3032306440f446378c422d322b3c993132a159c1848c990c66268c16687ab0b4a19f431b865b161918de4de8a8e8acf0e9c2b389a2874f0c241d386370d1f326431987ab0cde4f942888c73190a18846464637874e0c245598abb157a4a4c55743a7859a0c2464c86330d1e18dc77b83a7131a278a1d3c6371dee264c31b868f074e0b341848c990c661eac4e9865b0b4a06d231bc68f074e0b341848c990c6618dc4db8ec5061232644f1c6330f5619bc2888d550c4235324dbc7ab0cfa14442d2898d171249ec6d4498d8f4a14443d5866f0e2226344db8a2e93b7188451349b78c4233da31bc68f059a0c2464c86330f4a1c4431b8ad915060ce4563468f874e086c2b68309193218cc3d7869d136e40ec2d2849d0d1e43940f481b48c6f26dc1848c990c6e2b949228adc8c6f0b341d389b70612326431989d30b4a18cc31b87aa93a71e943888a8f06722b424decb3b115a2c224dbca0b134614dc1848c990c661ebc34e87a50e221444285809b1a0126b62878fe2929f2c1458143a78c5e0e9c82548e99566188455d48c9a8ca323a317c2cd061218bc82588e9119231e464c86330f4a1dcc9908a0291d3326431987a511921444388898d13e1232664c904b0c661e943b9899f2642265a31bc6370cb719f4337862124f62a1a31bc6330f4a1c4499a462f8612326431987a50ee629ac50f894f14c50cb674d82c5178d0b3631785a5059a0c2464c86330f4a1dcc3188323065a279445289d313c23e6c4f1432d8c6218bc19182cd06f60c2464c832d0ace196c0f992330c6e272a32dc6330f4a1c4432d8fd3111e27e46c28a068cb718cc28882dd0f5619bc4e6855f0cb608a41328fa1053e099c5fa882d1379196e2c384051825159e4c7888f133d0cb631987a50ee6298c4a78a6a859b18bc16e8309193218cc3d28787060e084c634838d04ce0edc166843f065a159c8ff92548acf2ae42b38aae865b18bc21f8213071a3d840a98309193218cc634826705ba0c1c1db82cd065a2a04319432d8f46489c32d90b121a60cb47c7465b965e2cf458b914f15c910fe2e0821305ba0e34154865b1d6a0ea40058f3b26bd0b362e082a91f42174c13f843f207644bc89e9133200e3c1c06b82cc887f170475a843f0752092a317c6310c5e0dec4d682170612326431987ab0cde23244749259101a279a474c8e91b4e2ba49148b4291d3085c31987ab0cde2684406c55f16662034133858505820a7c1149412919332643198c1d13ca3f4c0888a4114d624bc1f68a3114e61eac335936915bd18be4d683090c6218ba347d12f22ae451c12682632266401c347841b22a918be10b8f17071a) (ReplayFast.packedGroup 6 0x2c440a9c5091595045e08b84d70599045e00a82cd0ada061467d80f5a14e186431a87a50dfe49a402382ef0f461c24388916f072a525c416833501ea076c10086d1022d0056166806502a619ec1d386c3160e019416681530cf60e9c36186190c6a1e943b987a3002a1c3417b86368dbb144441346c38c3218d43d5867d024a1b0c39e84c120960fb42778ef91c9249ec5d443a78dba18641d3467b8e1e19ec16692291b1119ee387867b00ca2c1c39ec1250d861142387c619059a18d43d286ff0ab61c3c91493168cf719ec57e4637952e142c5f641538c6e1cf458386190c6a1e943b980150b62301c27781528e7b2c1c30c86350f4a1dcc44785b11076301a387d26911ee339236ec6dd002a431a36ecfa70a2238242768dee8c6f186431b46c9a0de45bc5ce467b911e305a31bc06520fe0e9e31a87a50ee6218c8b442cd8c6e19ec38786370cf616ac2cb86190c6a1e943d58ed70cde0b341d382ef09de1cf428886c91aaa12a436e473d8c422b92387c0650256058440f88d68d931bfc25e86c9022214449348a988d9312f4088926917e919ee364863700ca04ac26086190cf51b2631b86c88e1b156c4eb856e8d9318641108111098219ee1f68ef915c5088630c86350f4a1bfc9348a990a162fe20b0cf170442058475e8f9f07fa215231bcd5109a301941a6c34d095b192448c44518722068c04b8f7124d90d36092819d1dc6404a076c1f307da1142032c065117e28c2032c06513b214244ee4065844a0d34032861901da1f8c25686350f4a1eac37f867d09a216e475881110b4a49a44e889a9138622b44e045b9a8a613bc5138509147113463f18eb9022249a432d44ad8fc618644df82ef095a2804297870c895b135475c434d844a03b448e905f002a196a089cfb115dd0196089838d0b721864256834d0b86088478b81cf02c243bc18e825f0c6a019415087a50f46416c1338711244e153c4ea85150ca6284490d89fe869b13442888a2d0c320d3417b850b13e913462dc8619133e0d3417b8990895b044c1c685b90c6212b42e182211e2e05841fb83fd2136215418e81150b4a097c330852d16ae19341d580b512ad12b62dc861901da12b425791091a3912b64d6899d09da2662179cda10a222bca089c5b905e603b200ac6190c6a1e9437f9269214e011c17787870ab62b1477c81f50cf61af408985110a160f6c2688015095a17e427783f285e70bcc30c86350f4a1dcc177928702223ac426083ed1ed2467c75c86370a221a3e51384ef142518de4cc84ef132916e648e86370b7119ee02386350f4a1e1c2ad8ac51df207d435e80f307b61cf402446378c3218d43d7869d0f4a1c4437f87730c6e196e4e38509138518de1c8906924d207cc08884c107da3da482f85c31fe217d64f8850913e916e64f688a9142114be75884d582224a1a1a6c6350f4a156c77c8f370d790b1e096811d1139046e2cb82170b8616ac09b40ed8236279408d81dd01da49e41a6863106f603b416385970acd0ede8df918e869b03b408d86390f4a1dcc38e85a507da16747b48cb7197a1cdc65142c78c721e943b9871d07da3da48c94169a5e64a6485194030ba9046e08d8169245229da0b4c11b0e1e05a408d81151b161f8c8f792ef1b0505a630c811b0c661e9437f80ed0cf6307208dc11b0c32135431987ab0cfa1a3c0b48b0d245216e432d41698236186431987a50e221a3c0b482c72531046e1db85c30c6e046c07686d70c32135431987af0d3a1e8c91387a50e22086c08a868f0c6205841fe83f71ec22154060825f04c60d349f380652186198446a82670a9e14542fa8ff10a5e31422fac6190c661e943c391ff0be91a3e1db87e30c6d196e93d8bb68c6f13541db85970a5a18c41bd91e68c5f122c2ea45f59b220d1c94c45678a5a479a26ac5a5076f0edc07692210f4a1dcc26a871d07da3da458344d7a452434226ad27901d9133e2458e08876f0edc0764445a6b23da21dbc6190c661e9437f87731d621c7408883ed24d23da441f430985ba170409b4155876e099207bd27b172d03b607685ab02aa279407b815503bb487c36440f7923a18c41bd815501da0c2464c86330f4a4c0487385b101ee18cc3d5867d0f4a1e1c65b8c8b151632ea07bc4110f0e1dcc78d855b1ed22b1402583ed097612a425883eb0d7a47740ee80f707b21114396845507e5055607685ab02a910ae5f7850d17d505560aa83090c6224741bd8c990c661e8c3d286ff0ee610ac98090e709aa135c1f68f6923aa29844e584cf0abe424a26bc4bb098212c408883eb24d247744e1843d138d135626a83ed1ed228f226ac4bb098212c408883eb24d24774609843d184910ae60e92690222130453583ed0406298a0aac0ed0b5605521d3cadd0a223532112c2250a22142c5144225933614244cb41b7836e14442858dea836f2a2458941558612055411281b685e7263c28889c2844b467c64c86330f4a1dcc7b483ed0abe12ec254945b03d327d42858990836f298c0aa85590612326431987a504060fb425d84a928b62b4a0aac309134103b60f48309193218cc3d5867d0cde18c4076815518be31ec63e904b0fc60dec0db8b5924f6169463f41b7842e16944068c7e82ab03b41848c990c661eac337822502aa06dc3108c62836f03b411281550612326431987ab0cde)))) (q (q (ReplayFast.packedGroup 6 0x4de050831d265621e495f40a1826e028440680e90a9e02d4058825b063a3d84306860106134c9429a42ff8ee21dcc91387910ca628444dd921d14f502860508369075202144ea87dd0fa23cb43f842b389421b720e7c1cf1479095e2968015049743dc8e340a1826e028410981c90cae51720e4c369054d028645a8137023e072425d813104ae0da405085af054d0286050824b054e171480142a7802a4c4212bd0ef17cd07263069386826f04dc3f487f4826f072476682130c020c2417e82b302620ef412b859f0c7e191c09b82d3219209f41534257893a0bfc19241c986d207242d7823a84970ea41259425055a095c0c4832e8477005487941c990c6082410c85530062082410c867f06d20ea44ea823b03921894413852b2022127442a486386d20c747b0860d0c0208ea1dec60d21de12ea11dc9d50752209c24e823b264a14ac43141c993aa00544dc89a514f2297450781c90779218e80891f68613084c2ce83089083410c53343258e7a0c944204855847647da061c0c301620baa429d03d082e47c241dc2eb2045208e717851116891d067b2800a870f2c3c2858e0486d30da43a0838711691e6e3cd84e08e833d143a0820906d201b41c3938d023e51bc5af45179c7e39bc28b8e4c8fe738fc743474186d2496c7a2806d257e4caa364c1b521e64bcc8684681a4a60a7a136c71d07ca34fa128c1a70352094411e826c8bcb15542a880eb0bca178e23884a089d313a401883ea890f1d8c340436d8c3e1e3a036c91d00d903066f38dab090e374a036c36900d901c68b8800b25da4a7c833406d86d60e1c036880d015a4e3425e811f00e200cc17e80c080e30dac1c3806d101a02c417280ad015601c4059855307620e1c1b5806d101a0b941e980ad271a0db425d83f70c823eb417d87f30b690d3e9da808907c6154a192c52b04764044908427184e21d0211dc85314b61214515406d870e0d3c2f1865f00da3d6c92d83251e8a181c17e94630d9243bc11d85c48d9301b4364421190764052036cfad070e208c02f8f4504220d3c2f1882300be0e1c3f692f50b8a518c12b806d0559208e25d8f4527191b0e5228a510a3a29f22f1c3870d86496c3038823227619742f183d290470e1c361925b064a3d1442a90ef28be208c87948558d921b0e7d688550d86086c2da4855822a2a9a39ec73d26a9084610883f70aa50d3e1b5834e8aa721542a948538906122c519473da3961cf2420d04b144520fe6f08db50a3a370a3a0d1d50e8240c2345c68b1e0d20ee8be841b23010db61c3836d280108ee173859d0475208647d88e71162214c410808d11dd20ce06792e0850b456c83b828522e91e563ca84a0904f3e044ca48238c6204542da428d851a154240fca151b5e52746ea423b84760f2a40ac4710aa1203677f807702620c923f6c65f289d1b7682986dd214240ba39eca5d09d62912138c271205e10648164271883a09c2361c36b06da1964361863e8e1f1c3c39e47e58a36475a2a9cced063d073e0e789b314c227e42a994468f97120c71547c9893a478239ece431d1a1474a17470fa58650cca1746dd9fb6104c81546d1818e4dba361c5fb0d851b26995925a8d870db432c863f0bfe517c25d8eaf0af60d3c2e2469f913a20a47bc467b8fda13bc3f24637a15618d2268caed059a13442288fdd0c5f37ac2858b008ac31e849a592e30a9d135e8868dff0a0e382a268c5090a222c4c7ee8b2288a3413c584444d822e110e4a7850f0a1637ea1d3c62f0c4237b21a6c55f1fe6131c2c14335866a14443e54335950a142c5cc4153866a14440a9433599f2142c56442cd8c2e05242858a888443049422841cf8c4229820c6c617259a05220c1c5130d3e110a09ad48d18ae05fa032c1f30515005600a8065026a0774937834c82c307cc2f84135802a0eda07ac39d1e05005600a80f526e5048e2848b2481eb019407a926f09a103d600a8e588137021c04182a6802b0054032947b002a03d400a809b1d62044411040f58c3218d43d192270f4a1bfc758811124d23fec98b409b80ca49bc00ac09b026a019400a80f5024604ac75c8aed09de06da091c0150c32058403240f582460e3c0d180f5033905860959101030504d60328015026a04ac0b04135802a0e3430c80650256073c0c181f31df903b6562844d12fd026e00a82cd00ca026c30c812b09820fb477c818302c20d3407686190c6a1e8c38482f7072a0cd409a901281db03b4288850b19f103b60a980ec83072c1c0958947071e25540d1819d106603d6224932881db2b248b78a848137005404d87e327bd026e166801500ca04ac04d80ed102a2b3c8b78a8d177103b630c86350f4a156c68783ed097e2b34254945a81371864166801501361b2403290f50029026e68780ed2465005607a809b002a01940c1834d0401060e0c189732322431a0c1c4f109de309a07ac015013603d430c86350f4a1bfc934811105de12f4254818d1d722bb42778597221d045e28885090a1a2c7a07ac2cd00ca0d3430c86350f4a1bfc93490a7008e0bbc3d187090e2249b42548cfb031a1af4a4b921b27e2158407881828137019404d80f5069a045a100c6dd2445045e4398511104503d660b809b802a15b430c82cd0c6a1ebc34e87a50e22019408b8537069a03d4288850b013633e207ad22901ea) (ReplayFast.packedGroup 6 0x86410481f9042619fc25e84bb062e16e205dc369042600140e4863105f63ab437b811f0c920bfc0ff80b7017614d413442ff846a030c9cf85b504ca17fc99d41ff8c6207240028ead03fe0c5c2da42fd947e295a153c11f026200d41f281fe84d3154443c4213800a072479482fb06d204ac19081f3098212f41f687fb106e15cc3b9879115b62c3493d833483e3501497883c08187030c15593c10bfa07c20fcc11503920014109836903e63ca40fc8b06845b08b487241fd906e3b540fe4213800a0724794836905f63ab437b86490c8a084a116d0d113122b32109c6310dde084c3168f79045a2c3456d8335058a1b2438e8aff07ca41d42b593c1046a0d2a109c6310e6618cc3d58b0d15b60cd433e82c5243a4cc436440018ff600042f09263054d07f641c850b128107e60fc863324661e943d787730d3a3b5474e8e9b1a562f1c97c8d8a83f317bc2a641c986ae00120b3c0590aa5001600285a506d2059c0508371002a43da0b3c16706d2001421f81c906d202841b881f91a723a645e982ff1d5238bc38a8677103239ea0fcc1c901420dbc1b889e90c3e145a0e4c3690029059e1b4816701420dc41b781f914ba07e4050836f14be0da4050836f000a0724634826703f207f4109861313be4c8c90d421381420dbc4fb41fd9b02336c633861326461d720fcc0a106e207e40e4800518d2099c050837106d20dbc0fe84f1064616c400241fd9aa20eec893882d13fd059e0b383c918a643620b3c1670a1a15220fcc50d0a0e38120e4c91d01420dc41b4800506de16c42ce90f3246e072431a87a50f5e43940a98ab709ae0cd4388869d110642520e4c9a710822e1c4f08eef15c50016050836f06e20da400a8a79039216ac0e487e306d202841b8801510460c1c0e4856d06d20ea410d80a106e2005487b83090a5a45b41b781fd04fe001436592f70b8607e41098f030f761c443c3825f049a430c8c4826723fe120490d8d3283f300546388d490c3e07e20fec01521ee0cbc17e82691e061f0434e83b9058a07f2184c59703910bf600a8c710672187c7b942d19bc636ac21e8dc884d3005466182fd17920e647da4213802a29ba0fec1fd179107e63c784851ab507261b480a106e20e3400a90f703923a9474f8ccd1d5634dc2af90c10c363c0c3dd945b09fa39da0e4c36901420dc400a90f707520e3429681c908220c1c0fc827f042645b413482d11b3509a61c68369002a02841b883a921ee14b40e481f9042645b413f8411060e09a4168c25f049a098c8d79189207e0b2401e868b00d509a61b88369060e36546c78d870c363f2412f8263235e149481f41f9802a07e20fec9e904ba1efc33e927b137107e6208830703f207f448e8b4083fb142c73b41f9a1ee07f469c8ea313163a645e98d9b19a2156416292ad0c460b441dc82690e461dcc388945b1daa41541a283db03f2116c07d926083fb43dc1ca8309071e129c30d8f030ab250143dd87bd0f7e1e3c3b986b70cfa41542c2858324f6012c22d81d900c207f42ee8730894f330c5e482f7058a4eec7dd87230e220e0427d8e6c871f34bc5ba8f03094e49ea184c3091a4e0e3c5e143959b1e361c6388b8519c63c0ca0282f70f761efc388867d23320dfa1c7c84f0f810e362d081c8867300546ca8c71170a4e54671432f802a2f4c69c8eab1b3633449c78876862f0fd467641c981420dc42da80a104c607220e7ce191cc907261b483a901420dc41b7801521ee486419181cf07da29d45338a7d13d21b0c3714167a4fa14346ae83951921028605081670391028605081c90256169418b812b09810c5e4fd85cc854f227c19041c9814216bc0e442578e3a1cf20b3c0750256059a050c2a706d202842d9825685ff00545e980151d5234e46cd833919a10a9e2d080a083ff04c444a40a186d20ea40ff80a1127a0e3a0e7c7970b9e214a050c1cf0436028418d81ff0c9216d411dcf470979073e2e2823b054e07fc18b85a906d202841c683d107da1924095863f0c2227540e7832f0aaa154423e851505fd073e0e78a62865f3da482a8a6a862f0a9c0508649065e028418b82a68f2f47ac81b841d23d91b769c587c2862f1924325831709750a9e0ff836904af0ea412b41ff854e028418d8369071a167c2e68015017202ec0ff453981d21282153c0a10476167c1b482a70b8a19240958538854f0054153816726210a9e09582a68b9f108c20a90388b9b1fec25e45498a920e741cc8cd48a9331341cb8c60871f14b48e3432f8a920c8211dc32f06d208ec2cf852d0752471a197c0a106d20e3c19790e521a2143c62945c5a56a0c8211dc36901420e3c11d455383464c2c05892948a7334342aa451794ea27f45338a7d0a7226e20ffc5cd03fd0816063904083ff021c1d4897d10ca231487b8ede800b07fc00282048793348c6c0839519690ef605980b50b9d028648e80a0864b24eca20839d189e335a18fc5170fe50c7686582a08613349c6c38e99268a3a4217ec0151d46363c7fd8cc28183485c06040a1814204ac45a413794de0f2453340a1814204dc104821905fa0c7c183802106110c5662a90cc8613409c67642fd8c1a0c5425e413781420c747b0860d0c020bf419281370f2e02dc05d922506121542192c31d05fa18340508369026e12ec3cb80ad0172125c2d084311075)) (q (ReplayFast.packedGroup 6 0xb640af81ef022e18c42d2833904360aac1a793d704ae0ff41fb882910fa0924806411782be0ecc116811704310c861fe83f70d3d045e0af822d022e086a116c58103df057c10d83210716169419785c305420aa4043809705fe0fdc43e8371045a472c257862d03de2eb21b8d3c3024a2394918432f8716057c10d8631069e0cbc9eb91cb04ae3ac41fe83f7023a1a7c321864127624a6c0058077074a103ca27434f86be04947dc9018864300040af83210436526c2dc432182be086c1a781178f8a045a0dac1b509da13c46de41b5864237520afc15f05b206d42cb86390f4a1e1c72c84d719f6157c41882f886df04b40d141b5836a16940af821b045a0d74172942706b60e941b4d2d9064b4094192435b8716405a19cc8d9119603ac2f141b582be160416086310d920b9c0afc597043606d41c5815f0b860a8415493c706ba09947d093c3024a4ff40ce90052759057e0da821b065e0ce41ad864710f2057c9ea857c82bf057c1fb83fd10520da42248077016609e48ae811d006a08d4806436987fa0fdc824826482bf0e2c09281a30892057a1adc339036a086c197838b07960e4c94c9138836b06d410d80012936018e39985a500c62c321abc65f0aaa125415341b58b4a086c1d9834f0f8a1ccc31987ab0f4619bc33e9227036a42bc77b90d114860e9c6f890ad1c150d3e9e187c5068f23641a2d3a511950cfe25790e102650ce61ae821a86630d74132432f86ba22ba192d3431b45057e1ae8265067e057a08bc11704d10c862778e4485bf14ac8f291d523c240c420d881e82370e4482b82d902364d7499c41ff83fe49bc90189c88437086c16f83b686372f5c2868bdc84370b7c10d801520ae099c30c86350f4a1c4491e8cfa84370b7c10d80150716000430c8c170c6a40243d28e5919f6044438882f925960e1217cd2c5175d0b7e10d85a505f2170c00a8f7505be2364465860308e20cc49e543179f7e458217cc21b002a2364465847105f2190c32f838b0b4a16ac2f2941b183e1282184c8c11c510bfe9e582c7125d0bf67e08c1085f3441430193b10afa002c9db929f0f410ace07382a8854f197c2a892a9015509b62e182a8845b165c2e18f7527621d0210dc5a50002086c2d5822d04020774134861905de14ba116c20103ba1444284861905de14bc11641238a22048a134c62f09de2bb2116caf109de2c4a10dcb0d0b2e16ac000821a844b2a2c57b421ba46e018c75881dd26360802031caed00c61ffc22892930c5d08662df8ef68427202c51041d3876a074a104c325127a10141a341ff83fe13c44b141ff984e13bc60441f9a66248720efc62d0c1e139419d800a83930c740d280b304f907065d1927b1ab9027e04f8f970009059e6a791b31a9904c61f280ba805b00ac016856a823f4adc9a781de8177493c3cf402187de03b2002c90f0f6a17b2000c0010b3e00141ab82fb000208e401080bb0c520d2c1b4912100020bec1b4862906ae08e41a59079029a50640a58131117500861b48001017618a400282fb06ae08e41a59079029a5064a1c80211dc23ab417c884310ca2314436897c822b068c0b3819c817700042cf8005128a008405d8f3311ad02ee0028369000218ac17d81c904720d2c83c81c1283212d2050c241022a01da000c91d0001023624284ce800307240008021011a16cc799871d0b56028425784bd0b6650e418b82090b6202ea046c001095e072405082fb011a16a420686410a7a3de4a14871c811b0724050800106d250e417d8021011a047c2da81f921e5047e25790fd03fe1914759400183920284109862700020bec08f812b273e090c0e480a104261bdc324835a84270084000812b262100060e480a105f60da49418ead0c8a082410d82190426189c121834b22420002109c1c901420084a1c808d0b9907fe10d85630aca33b4756408d92fa210c4628865124202344a640b7870e14443c14021804250e40024021816e001410d83571d5a04ac05b821b000a0d5c87e864b004248d42be85ab0b4a3ab417d879d0ac604c408f81fe804302dc10d800506ae3ab409580b7043600141ab8ead00ba43f4322864905f61e741b48307023e0fe401085a51ef2084c8e5822c8427154497185e30aa907fe6769251015a208403b82b28043008444e41fd807a1bea061d15923364144883876123f902de05b859d018504563a2834a818700140e48115018507e6316871d15fe16c48b8826d024f50640054115a8f63ca411240c383fa02dc00281150186125c2dc40c3816e00140fe81152396030c104821926d621e480f40c386d2072405b800503fa04547948de905fa4b7c39981270bfe12ec1f690550ee2030c7a04127800a1bdc32281c91d5a047c05b81fd022a0bec0fc939e822b049c09584bd0962045426041fd8392001439981fd0c661eac3378f29016e16c426886a683fb00140e4812b1d5a07cc79486330f4a1dcc0fe88d683f3001411a81c905f602dc75682a70b6219ea0f4c52b088104562d883fe818707a41cb8ada816f045400282fb016e18c40e480bb0412030c01680890ad61d047bc40c3895e12f418d8209023e18b417d871d069e1d0444f40bb895e0bec1b486f70c8a3de425d83e70ad608d406185b50862099205bc213000a0bec0e48369017607e401480b72242090c36a41f98176) (q (ReplayFast.packedGroup 6 0x5865f087a30e121e943888613073a3fac0ee40b997c21e943b987a30c2605940b0801f02d207240e080b90e1a066c85a40b98382051c2b681ef18ea02e468f92d11f363a120f7c8c3022204947fb89f68383051c4e48c7503fd05a600f816117c21e8c91387ab0cfa059413f83b30392070448581688383058400f8165038207240cd8be10f461c243d2871104fe32c468f839d03bb3e6c7de8758839346ec70741c1803e2f744548bee83372f843d5867d0f4a1e1c30993f682cf14642868c1482cb007c60b8fe105f1007e0a3865f02ce0b647fe8165003e15420b2c16705b205840a38ffd0da205940e283b1016612844654167828e059c172835b02e606fc46c416782ce051c32f8ffd0aa2232c0e28499015d059e0b0833902cd05ce1ad83252529059e0a381611ffa05940e283b1016602ba0b2c6d10cbe3adc0b9879482c3051c32e82e702c21704a3b90590336002a0b0c1670382058430c8c4102ca3f847f58b7682c305845f241c18b6215b40b3904b039222a45f087a50dfe0c6c0e0898283932f843d28773085645cc5b8932116d507062b6831b1ad214348b98b5a82cf051c173865d1ffa059ca3b819b87561b442ce939882cf051c1738ffd10220b5c1ad81bd015d05967f08bce82c33f845b2415586e601d416c8389054216840aa414780020804091c161017f018c05f8b06822f072418940bf800202fc08b8b110a16381a08bc0bf000a2f843d7869d0f4a1c4437f87a30c26048c285811682472c2c54e8ac90ab63fa208bcadb040204d467c40bf800202fa076c2f501d902fe100850902a602fc9b981491df102fe1f682f10e3a0b3426a84c0800b00141d98a43088502f62ac918c804705940a38346800b018c583800506ba197c76780bd00463f845d185111525008e0028f5b004502f60028f5b040100160028063017a0dcc46588d908e24fa4a0a86dd02221c741f68b07264e045c2bc8334817b02fc0318117243241f405e41178002080205fc00100c648dc10080bd8c6a1e943d18773160e07749b982ef0e19008e5f087a5066a0c2c100401f8cbe07142aa84590926008a002c59d000a4ebc32f801f0bb6155200fc3890b820b9c7d1849b25ea007c05e83ab1d6902f624a83890b8248b2002c00100c6070400285db11950016031800500020702002c0bd07260b9c32e800100c6045c1b980bf0c961b44002849b0aa20d5c28a81c51db21f9c758871d02220fb410081231d2a2f147a58d288247059c2bc877b1f262dda08bc5b1246e000403181170c661e943b9904b024629a40cd830b179651945d1419b8002066c6234123866a2c1c8b98200822f48e42dc40bd83de0b9c08b80bd0cba16c409185510a5216e2091c5b100c6412c91b80010c661e943b99021066a048c534816706160fc4611411785ce02f408b81ef8002018c0e0d0d121aa0cd48b990c683370004611946520e5059e7b490551d39045e17385b10cba000403183cf0c9617b424a8117247214d208bc65d0aa102e652c84ed148102be1b4835a80c7165c2d580630c62086c05c85a50a5a059c8e5825727ae12bc31683f722a64e6c48440638c62045c03180b90b4a198493781250e6618d43d5866f0cfa02bc0b38d6105f249ec1c640af8b860e4405793b100164e9c49583ac82cf02e408b8d512272262467d40b98b56086c03185a50336045c05c85c30722026c17f83ed03821ccc31a87a50f561e8c3c3866b0cde19f491387010426059c0f78219071e0e1a10cce511bca3a749b48e2882cf045c39986350f5619bc3d192270e02084c33e81670d1e08643288f49072e27ba0b3c7330c6a1e8c91387ab0cfa018c1c885c3022e08b485192f305820a841338f7b107e3d240b3832f1be108b631a87a30e021eac33e82c684271ccc109834d263e09a411685091b8e39ac7ee8e36845b393c7388dbf1b2507061fb83fd095e18b457f939b21c20dc205cc0630b4a066c08b8537030a000405c87330c6a1e943d587a30f0e19bc33e922705d60e340e087330c6a1e8c38087ab0cfa19bc3d28787058e08bc2ea8467061208b47a4883e86132a2c2af87cd0b060f740c1c4f90305070618481c1071f2a2c85442c79b8a3d24163438d869a14246e38e371cd63f7473842eb8e66084c996927b043102e610d80630b4a066c08b862d0e3a2bfc758889922e204741b880ad01720eb403b82eb1dda002c1c685751ef10e3619b834304c90dc61fb81270d3d066e8c8926f024a49b425984c107fa066c2b083712671066e0cd915d283615521b8d295283606fc2a7434d9bea38946d48fdd1c3d04860908dda84d3342c6968cf126ea345a112c8150aa9086699982191a7a351c1a68d44839301540e44063889a045c2d2821b00020aac39986350f5619f41c685a500c6000410d82ab04d21ccc31a87ab0cfa19bc3d28787071e14441b88f4904490e3e56f851109de2c62031c5ab00c50e361fc84bb0c124f2c2be8647066a2c340fc8ada870f37e471186211b59018e000821b0556018a1b8cb3f15f62c6c7ee8b3a869f39047f3432f99fe36fc6ff41238e6618cc3d187010f5619bc09184d1058e2bb2091c4d102450b1e70e8e0126ea37ca155c7c5293508662778218845b2e7c67f8c1b112e355210ccd671e9235320f7ca4709de28920afc609058e12fa08bc5ab03de) (ReplayFast.packedGroup 6 0x509ca3c406f86e60b94173806f08e208fca1384a2847f20443b7406f80de0dcc16a82e728da098481a40a58ec6020c9d9408988924062037c08906e606141d9827900de1a242c7823f014a0a048ed854723b90a061b9827900de1a242c783b3030a08fc05285370396069c34293610d064ba41408925098614aa140c37323a6019c0c28eeb0a8e425c9ce9128847f0dcc044914306e60a0413c806f0d0a4d840c2829d1dd60b5c23c823f010641aa16bc37322950a761b991448503019c1b982d905ca06fc0e1878d201d09e606a80d9228902261c582d905ca022423a823f037e405a133c03510524c3212bce211fe638ba09ac1c50fcd03ce0798278822709dc85340f381e636cc2d280f31b6616a40898db91b7a36ec12b8db517c21e8c91387ab0cfa48ac1c98911026a34f4779833905823ff46d84135826a36f20bbc21700c504d66748257122203cc6d982f1072e3fd432881f30f761f04388869d026a4d949dd8aef04ce0b041408b8b0b86204a079c2571b6a36f44888ce902ee03cc14e8db881e70e5c17885591e061b84a3387bb0f8215143b986ff0e221af409a856f02fe523407983db08b613fc2818512853b36f46748177051e16bc6dd428f872e48aa0bbcce905e2095c2b68dbd122236d44758d3d051e36ec1918635268e45cc3d287ab03e62e2c1ae87110cfa0e2414e8db9211e50fc0bb429d9f5e175491582f923610a3e14e85af1b720dd41478db6853b33a412b8db507122e2c0fb89830e06199c76a428f84ae36d46de865912224e5c64a8d9c851b0c2c1d742798002301213bc1f300c5095e2cf8dbb04ae09dc2cb8db284ef36dc2ad8f991b79095e2cf8dbb1b6e07cc0318db30ab636f43098be10f4a1eac77c87870cfa16746dc85b71b39092630f86b1066504d634e86990d3604d2121c63517c218546f04237a7b22fca111c223041e00d2119c0fd07ca240a08ac4bd098212cc08a423191fa12fa10cc01f0029078e0f18001044d084e12b8ff283d30dcc76741a3824a12b40d141c99f9e1dea09bc62928c1015e02b82c3269a0a74921410588c6113c21c40ffa60e4ba4269846d1e3a1aca068cbf10fad016e0598776802f207c8f4400586ba016c32f801711da0344002810d0a7a04cc07e8349074603fa002c05b002e08dc32f800501ff0e943bf400586ba23b4068865f12f208d410985b3000a02da068c4bd098217fc25983fb03824b7202dc35d002e016c068810d26750346127805b802e16840688017026e0d7408684bd00b60e9407f844c80b70d7417282d90692041407e805b071604b496b405b8b6643cc099805b000904de12480d1802e16cc1ae80d104ca07cca0383a50726043425e8111004a0c9c295813721d21ccc31a8fef185904362ff82d681a308d400b810d01a211320a8cfe118810436a03835d074a05441c5819d021a12f20a8c35d07664b6c1c340d1825a4bea00bc0d10392005c32f83a3051a1552068c35d01a2005c32f81c9074a05441e190ea82a30d7432f8ecf0c56070411c8265044e3d7400d805b02a103460e4801706c20e941d1835d01a2197c17f85b524ca0d2a0a8c1510f8e12fa0e4c0170cbe0d841ae80ab05ce0b542aa8551051e070ca3485b481a30b9c2da409fa2fa11b48c2401786c20d741d9873d002e06141c5809f074a03442da823903923e840d1812d00ee0b9412d93e083930d741c58327063a1a42068c38b06ba33aa04fc35d0462423c2da401786c21cf41ae83b3064e005c7d0908d013e0e8c8a380cf03d215fc31582390382460c068827f05b207248d640d186ba0ecc1938277234608cc9c286f501a2520a0f4c73d1f4216d4173873904f2420c4dc825b0009027e1ae873d046216d417380aa802f0d8439e835d07660c9c81880170b6a174c32e82e7235a02ac1d18ecf05fe09e48d1809f1e2a420c8c189b90486001200bc35d064e18ac11c8231074a07a48d18569002e1a420f4c231074a0d7411c918320620c9c95b92f70d06451c9fd90bb04320094764813300aa07a2118c35d0472460c31581c10afe0ecc19391c328d202ac118810505b24f1436d911d06fa468a1c3c52b202240cc8a4911f0de242f218ec10506390dc625d83f711fd0dbe3048fbf0cfd0da610a829e86b71edc33f93bc86af145492f434d9f1a03221a5c0c9092a121c7ef43478c4e51c219cc5d50a763fca197cddf0a323702192c4831c2d0c76012819c821b48bc086431b890a519a184d0631da90bfe323864b07a503fe1c582d905ca0bfc08692d901fe33248fa41a1825a068425f42ff85b20b943c283c685f30e7c9f742eb87160e941e642d78c12183457c42cd8a7a4bea10cc30301fa0862163c4851e1d09a65ca81f71821095e9ad90548183030474587cb1bcd08b60f6831c843712b44594219847241e2109c05b044d07fea2c879283df41740304097812e0dba0eed3ad278e0d2a0e4cd310595021e043949e838300bc1808235273d066e3dd81838dfe1c4405c416587b2060a00fc001003d02be46c88cb08e212641ad81bf015e05920b4c65d28ed059e3a5930882cb08fc1e7416187160dcc1e940b982fe51ac4ae401f803e44e40b2827f028e15b405c816709e2412c63a850d138627640b089f082cf05940b3827f017214342838c8702c233e20b3c0b90a1a2f5c5f581671db9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e00681850a6e001c8bd8045202a44c4029918101220334a0e805b0d1246142c7894880a7014c8899131008a40540069183010a03340c28537000645f420e941d0d0a1a249b0858f039a248c0d5918522f211c4479876f22ea112c8bb4053a262011480a800d0a6e43fc362937f283a091c8c14045a26202a48c0800d000e45ec02280032306061429b917d0832119406590d702b2014a065c1a928a2133406586c08153001c8bd81250025001e0038045819e44c2003d18307da3dac02290d70152039c80a8159000d039e889800d0a6e108ca0e86890b1e039687f91308153011486b80fd03764a52022c045099a45f2022c00d11da0614054873b008a45f2054c185001a14dc2c79451226101161eb8415008a14dc493840b080e24948c0857f015245fc8c391310ece09fc9b19177050617448ba40cba5d24c1c20380110279016e06e941d0d0a4d847758394809f069483b400da2fa460c0279181001a039c02d400da306013c8c090d7001a44c202dc05b0986460c02791810832032c50c84f502b2166c798901480b7460c02791810832032c079805b024a44c42a382f28197460c02780cb01ca45f421a810b021b133402d815921ad042e8be80e522f610448c1804f23021dac085873a81cb032c2089183009e460400184b907ea10c480a917d007241dc0d2913124da151c02d8a3a80735074346866301ca131c8c29131057a114c01c40cb8822460c02791810006130c257917d019649b438e8053202a3cc4085c59b09ea039e2a391308197013c8be84c30822460c8c08003034a41dc065917b07ea10c480a80e59e6202b42cd917f09ea14fc926918481971dac022845d03dd016e26384cd230a459486b404f8006016c8bd80cb22fe0f640279383230a45f48c180e3882a5134898404f80b645ec065917f07b2000c208918301c604ac09281a520ee011422b83f30e5a17e4974868d283a4054027917d291e435a071c05b0e3a14ac8089184819711bc02d93a30975016e216805a816b429427b405b800645f48c1805d1ed64a2402d849d093e4e0c45385d308c246148bf84c70bce17a4161917720ee02b480a80b104b644c486b915b0352050a058c159002502b620e866928390246212918280c3117434b400789761c7408691a48007018483b80e1202a001c8c2913101ca4604233800306fe032c05893eb0d06042c0d99112800f4b8c07291810122001c00186010c1a13940018341253d001e0039130807349348bf4007a2f2460c01c901501ce45dc1da81ab000e41dc07291810a8e01ec41940398356001c83b807b06fe032c01c803da5fe4b1a003c0e523020384071901522ee44c41da81ab048a460a001c37f01ca46040659183000e4054030907701c645dc89885470122000c01e92c722f21a241da81ab28450246232917c807b02d48c18007202a44c407291810a8e07f47b580030e6a174c8c38765095e162a001c0b5098602448bd9131000e40540fe80e5230202b47b5803b007a42cc8ad917d0006435c26e84db046502d68c38007202a44c41bf93eb01ca46040309077230644c42a380e322ee07f406586890b1e02d49ab9178816b02d405893910aaa197c38d409180c241dc1c381fc80c344c40039015007207f41bf80e523024b1c342936100c245ec1cf809080c3001c80a803906fe4b1c342936101ca4604058845d0eae3c240ba4007a2fa038483b918303fa03948c0806122f6001c1cfc4530729001e072918108ca44c4070907723060dfc05882bd0ea21d3c99f93611e1242cc1cf8007080e130c26690d702b200921cfc0e120ee02448984061a262038483b837f01ca460422e8045057a1d443978060872b481c8bf4091819602c4784817501210e3e2618924870f038480a80e5230245f4232837f019602d4059803f081201ac2bf86830d1a4dfc33183870ba6172c8c3438781ca4604974876b098644c4071917708ca0dfc065848f092245fc29b9247222601f40d391ce83fb03948c0918503fa14fc8c141fda30a07f483b913100f603948c0846706fe032c05a878b0e9a1234229934922fd07f68be8387230e45fc070901501ca46048c2837f071e07f48bd438f88ce00fc7a841fda2fe0f7489881ad01ca4604233837f019607f48ba9285267e101c1c6c4c7230507f602c917f01c240540729181071a07f4149857b03c507f680a81fd22b50e36072918108ce0dfc06586830d1a4ba433192bb092215fc2e983bc870f02d49a4437f81ca0df68c09183069310648be417586fa42ca072c0e501d241dc80a81750ef90ade0f19174848f10748be41758d0a4d8407490152262039483b80eb22ee02cc0ba90b3031e091c3dc844b0692456a0bac68526c2461c074901501ca41dc01c913101d645dc06580b106fa023c0ba844b04fe0ada1bec18503120d467649112869705ec88942b7a2b60adc8ba4349a2ea09fc5c1433984d60dfc471869b0bde1f0432843338b3e16bc7b2893e836306ac0d8910a855b20a41a8425184a20ab2191d3710e310c4e10b8312863b258494a421f825e087a17cc35d1d9d0b9673685091c410b5e30e919485ab035439f40d181a2206a14ec00118390a06009812511a909e6026829b0586490a11fc5c110250226610850d187d01be03782d9011101be1b982e700de10441388471047e) (ReplayFast.packedGroup 6 0x489c7818aa11fe60974a0185d6809b40841a6404583e602fa021d0cf21f500fe05e92730ba900f63d286ff0622080201dc929054900c60008be2804b0fdc87640138c2a18dc2c240118dae09b2006c029005e12da001c0032261001e23c93988007000c00981ad000e460400880dd0a8641dc006917b111a06140e686c5000e46048be80250832460a012c03122fe0f7499f8007230200ec3ef400d800e004483b80132302150c018917f08d606b4227800d202a015c06e848d0ea6163c01281cc80770e3400940078086001c01d9015230600c48bf801308d606b4040854105a900ee00991830a82001c018917f08d606b4040826122ee036c39f403980764b1c9c08f24800f001c8598185031e235483b4013806245fc009846922f9004e01e837d230e460c01e8247202a013401c917903564614018917f0102001c001804522f6004c0b181c311ba45d442f86f904b609848ad87b122ed00f601c9179035600c48bf8081000e42cc01e9187007e01368c284791ed6037406780db230241dc8bb85df04f23c4201fd185230e11e401c9179035600c48bf8081000e42cc00193cf10be0f7c9b086f90d82013c83b8083009a00fc0c281870132444c13f81bf01920ac409d9176807f06ac018917f01020f7c360803f00b5013e0d580072166063c00887b9007e072c13f917707664d8a01ed0150076035401e4045800e4b4a01cc0390087001c2604039a30a010c01c9015085e000c238858d230d00e68c1824701aa001c859803b230a0714001804308e21f9c8ba92c70d0a4d8401c9077031e023c225828504aa45da01cc0030071010e8c28003002241dc01cc0830089004600390b3031e0042018c06120ee00e4026800325ea01a48c2918322fa131c01c80072166014c88980f1030a00c48bd8043088e46041a48054807301a48c280532226018483b9183086e4054027806b01ae46048bb877522fa107404581850071022e26388d5017e45ec05a893080d337f400384bc80a7018483b800300a64614034818502f6006c97a406980d246048c18053230a11d47ca917b000e42cc11e90d701de012435292e9124e45f2029c0692302460c29f808b226206b406e81cd0d8a1aa41a480528117018483b843700d24604012806ba02a036402740699652461423791831f2a4a848bd917d07aa038a030c00700c2111c2604061800e42cc0ca801080b709848bb404fa30645fc00390b3202a00ec0279181084a01ac344859b00a714fc8be84c709e9013e8c180072166405401d80690d064ba4223917b126245f2020c7431e550046027917700824054029801100be15ec10886bf04fe0a0c15b404f84aa0042020c25b002300448ad80072166016c0789113010a4604020800304c245dc14391832262151c3b386d3035a45e48c280458ec6461a008c0110b924052008c045202a001c859805b01de435c0789113037600448c080d30082022c00182850ffa01a4341868525d24d84775917f009e11d48be9185071a1f7a02dd18108be46040698007216601043744053a30245ec0298057883e460a029d18122f6001c85987570d261a84069804900220182027c411000608442f4909e808b40548ad931d22ed010e0038eb0807f036c18c4039800e42cc078844722f600c64988671009100960c280f8801b10841948104800f45f4012917b2306001c0068537082a12ec081803121ae1334a0f875f260e03fc0d7834b230900c600680250976040c38e917b07ae460c20a80070a6e000c3d99131222651348c2926702b2405401f80d500d61a242c790ff009d00968c18007001a14dc8be80252302235483b803122fe00e40219015283a02b434484c7099a163c8c290d7038644c487f8350808700e48be803122fe11a400380252302235483b9183001a14dc21780b121ae44c426680cf019603cc0c484e10a520d4201cd17d000e00948c088d520ee460c0068537083a4054058825b04c2435c898915b22ee06a4021828703a61d9c8bc8189222606f47644031804a111c8c04025a2fa460c20c8465000e003429b8003004a00c41f1917f111a41dc0698453008a123480a875100ae4cfc1c74025a2fa014c02b901523061064012803920ed015e8be91830832043402ac43101e5014e8be9183083211f40068537098613d43af92e9124a45fc926854e808b460c212941d0d1a198c344858f019a001c0068537091a119c8c2817b01ca444a012c003034a001e8c1800d000e41dc012917b008a460489881972226069c29b818501ba0734362937f0842405499f917d0ed6130c0864045804a45ec00390772262065c88981a7001a061429b8045202a00fc06a81cd0d8a4dfc7ac806a808b45f4012917b07ae460c20a800720ee44c40cb9113034e066402a8185001a000c7b5930b0b8e011414d9243289a4612022c537000645dc06d81cd0d8a4cfc498918508e210cc2504025800e41dc89881972226069c0c2800d004a01141409014808b45f429b80d5039a1b142c7937f008a456c13a841d2305011698a8f6b05320a4c02b917722ea027c6354025800e41dc89881972226069c0c2800d0a6e460406e81cd0d8a4dfc012901504224faa012d18122fa119400390772262065c88981a7001a14dc0c280dd039a1b1435491830a9e106406590d702b2070c01284c309e9)) (q (ReplayFast.packedGroup 6 0x46f41da9140802f0dd42d7800100b2005c32d4059802e0dac07c8c16802f03fc2d78059002e039c32c840d0b6616a43858e49080a299403480f91cfe09bc9058fd124920c9490240698cb2103472484eb01f239fa02cc3ed002e01641b080690b5e01ac2bc8b6280d71964767406985de039c2ac83ed00b23f34186401781ce016407f83ed0122005c0e49054802f196420680690b52005c18a8e3311da142c58a401780d601a42d480170a3a292a034c0cb01ce005c7f987bf0cfa024432c840d0b6616a40348f491bdd032e07380171fe61ef435b86b50122174c32c863f0c22167c2d985a900d2162420282291e7217cc26c941723b21d948eb40918b66005c07f83ed01ce032c07e821301222a8207ec06b06c216a44f040cb8b52005c07f83ed01ce19642cf840d06c2032a035c06b002e03fc1f685d301ce19642cf840d06c216cc2d480f90197032c2ac905504262a843b886651e7214ec56b40cb8116325c8c58cac80d7039c00b86590c7e184407f83ed0b5201ac13080ab072619443dd877320aa05842e980f921a901ae2d485b301fe01ac06580e705820fb42e9849d0bae1e44138877320aa01a2035c65901fe16a42d980cb01ce005c1f6863f0c2202ac1c986510f761dcca339055011a1c2a00bc5b30206005c52f8659081a005ca2980e7148e101427591d4802f040c00b8ec70d9d005e32c801704c2040c03582ef01ce016431f85fb01fa0bfc7658bbd0b52041207ec0fd0cb218fc2ff840d09d649b458e40178206174c32c840d0b3e0d8436e92b90f8602ac0628aad09ce09c400b40fd8206196420685d306c203f43e18aad05bd03f6130859f0ba60d8407e91e6820b3a0c0fb83088197196420683610dba032a081c5d301f2196431f85ff060e16a44768ef080d716a432c840d06c2327c07f83ed01ce32f42ac856f0ef219e42d98c8300d632d4275921480d7039c1b08cbd0ab203fc1f686590ade1dc4332863f0c22103464f85b3190610142c382290ba6040c1b0806b13d5040e1b08cbd020607cc0fb826505b22d92081c36101ce32f42ac80590572317207fc6590fb103f605586d10e5101ae465806b0195039e073859f09ad039e2d780e701f303e432c88cb11e208949f440e78cb218fc2ff88ed01ce0c1c2d985a91de1039e00080e681f3196431f85ff097a10341b087690386032a073c59f01c616bc6228c470cb218fc30880e6819719642a840bd89d64792048c51508fa3ada02cc1110cb208ea01ec03d0c7101060008c348043024405e80210a1201642b680cb22d212b410d812507da0484101804101f2185c77c85a11c3903e607c8df2819701640108509019602f207ccef90c2637e2065ca31144e185c31a8ef90f4a0fb437f84c123de044432d817f0be901660108509017a024402c868f22d2068c256821b24da0494090867f0082018c10780ac80b3008428480bd00b2018c3f191911d7207cc088865b06221a643d78be10c6a185c6fc4059804214246f786170c6a1e8c91382d71c35008607c8091017a052431a87a50ee61e8c02c8a4d0e1a3be478d82ed084e18d43d287730f461c343b98f1b00960fb42ad87870196196c514895905ea115401040598ada05248b481a3043604941f680590082080c77c85a11cd103e604880bd01f245a40d1821b24da12c425980fd00c6088c05640fd812202f407c907f029218d43d192270f5619f47318e6721461c9c2ea40f99496052431a87a50dfe018c3f181f301f23ae408883110cb503e6031867b041608748b08894817b03e40db86170c6a1e943b980bd26e503e60db84ef15da16ac58340e78cbe232c23e83570aa10246226809101ce46e48c891691cb206341f68ef9222103be0bf8cfa81cf143428384ed1bd5024622686310e7a0d3c0da81250982039c278809081cf184c1f68ef92222018c3f180e583e6305c9a38cfa81c7000460b40d9895e518206bc98319f5035678d8c1c81a7251c10f40cf85ca073c82a8771244e095c28482131cf5033618587230f220efa065cf1b000207dc32d40c980020dea05ec0451e3502d61f882c681630ccc765405b80b63c0a047c5af1721006e5f091b10f56143c91586f30a2219f404785d4801b006c00640978722025a050c051014102b602c8560812313b4079408b8e16022c2d480991b3e02b40bb8090815b367c056806303e64d1c67340ad8b4a05dc05885970b4a2e440568242816305dc5c8838b0cbe0d74a078090815b1e9437f809f19ea334c5b480a9858a46c204fc277130502664b685a502ee02442cb8be10f5619f43d2878717221bcc2ea853b19f6373c6e89447171d024667a8b951bca165c1358b331bc1022e3858c83011631ca047c0df08ce0c8a045c5a919022f843d5867d0b4a2e442cb8c7b24563ebc0dc889300c617540f98217091211fc9a38b59038e49ec1d0406980d2350c193904b1bba19640458515065e15446e6408b95ea01a46a1806d1816377c1c58cef073a066c93b406b88e24fa2034ccef1bbe0e5c034922b1bb901a66ef83971bb200042cf8c0b1bae0bc430d93450abe43043de86b909fa3702030ccaf1d0e0e646bd405b8ab21eec3de87bf0ee61adc33e90551e72104c2ea40578c460e649724055873a0ce2029c4af0599009625780631d6212ec08c8024809f41543b987910ee2) (q (ReplayFast.packedGroup 6 0xec097802d000e017c86783f70c5216d202fc0071e8a004425784bb007604bc08e86d70342003401a805f03da415c021405f8076003402f90f11a7d017e02e86290a5a12bc36b8011034204740038f45006a12ec006926f00a600b402f82a3155a45c43a1820f00c60304907904d241201a4909405f80ba18a429684af0dae00440d0811d000e3d1401a84bb001a49bc029802d00be031455692a119121d0c107806302360304126920f209a030c9048069883a0b4202fc00700be1b443cd405f8c52138402e852d095e1b5c00881a1023a001c7a28035126612ec006926f00a600b426192490a6211843a1820f00c60b6408d80c1049a44ac826910323f2465c66f8fd480bb12bc36b800d24de00440d08053007600b4003816901920054a2983a921ee470c81484250bce4702029c07701c2067a01dd26f000e12bc2fd9460805b49bc00384af0c4a4802008d26f000e12bc9dc80110c4a1392008ceb1025e065c08e812d010a49bc0068007095e014c00886290d5a00b44af809d11360c140f281ed1ebe170c4ba402d8dae001c758819700a600440168015075200ec87b8f9c80770214758812d023a1ab4314812f032e001c257889b060a0794561402d81560bfc01d40118e3a00b400685b500223ac4016811d24de001c042800d07ee088c03182e514f229f451a82d928a6275418d40119d6200b40cb926f000e4ee4042800d0b6a0cac008820f062d014e937800701923ac40cb82d900a6096414f4053a4de001c0648eb1032e0b6436b8929079e191c12c8fd8805b0b7475885c1032e1b5c08e8053054a00b4003872500ba49bc32a80c90e4a005419e824a80bb48ec18e800a805b19741708da48053312473f40198dae00347eb8ac0801b001c00c92190b66001c0068029003e00b47084029805a00a2029d3db055100b6006866d0e39003636b800d005a168c2d98019000e032438e85370822130c00a85670a5a13cc3af92e922e2477c49291d8805b001c00a80290b66000438e83ed000e0b9404490550ef63ac434c811102fe49a462d40298b661c741fc8001000e12bc7408c3d0052143496a8cad05de4a44943402999164a4480d40198e3a49bc226801924de00a4758926f003212bc00686d70196191c22c4029817e189405b4019800e003400c84af28e600a49278e54805349bc01481450232043c36684e08053001c006801907ea085200cc3f507f20fb4257802b00520ddc78f8019005a3d1400a4019895e0062016c625124225ac4a687cf12f9006605d80010609003600386430e3a45c400583a9001a49bc0aa9171001601c46448eda801b001c38e917100161b4425784bd026e4e641d54007895e026c00387c5001a1c7402f83f5005a12f41f5800b0b420004103833f00a600647b2402d801a02cc04d80070e3a18b425785a10261003604d806b001a0174016806902d216d2034c64105f100b60038259000e026c25790c50c5a02cc3e2804d249e00340988f79005a225202ec00105550136050809c801b026c25780b301fa001c3e284af0c5a1c74776800d04b603e2003c7c5013602cc31684af01fe001c0158083005a24b4307400780ba01a438e83f5095e3324758811d006a08d42578f630c5a12bc272805d00d21c742578cc907ea001c0a68103055a097c257805d000e01a40a680b300d6026c75892790e3a0fd407f8cc9023a00d43169207024e07b408881031ef2155c28a83ed06d208fc7bf80950a5a0afc02680cf01ce135c101915082070cec9e0933b04c9001e758800700ba02cc07f809b1ef200b47ad932f00a607ac38e843105b20cc2003c0ff0c5a12bc25d91710016137c00383aa81ff168402e4091a75a3dfa02eceb10122017404d84af0166190c07ecee51a7d024604d805d00d617042da405d80ba18b4776405d8dae026c059862d095e052c38e805d01224a8c07cc0f907c64e6a065c0cb022d03e604e93890015026e44c80b301f23de42b186d70b86085c04d912c81f33c9c3018fbf016612bc25d9171001612bc3e280f9013a4a7403b40f98c06077a035c7c50e3a02cc03586410c061034257917103bd01ae1b2806a81cf305c67d817f0e061bf433392270ade39f47f98e8280d702cc316871d07ca3de475884af0a7a1b5c000833f023a005c206806b1166191c0f381ed03d60ab4150887b055e05341d640cb803a08b2059c71d0196226418083030166020c01a83f50f8a3e8430383210c5a12bc26f84e5029e1db413894528197226418083030166020c01a83f50f8a3e84303832105f6182c176862d095e138c77684df1de2053c1a185270b8e02541e88807094209c438585b50b220ac413281f3180e3d4c6e240b385f612bc05984e31f160aaa059c62d095e2264180830301f200d427283370686032c17d83f50f8a039c1f6860701fa03fc03b80b304b61a0207fc49d04e2099438581f312d2152c4c240fd8c5a12bc44c8301060603e401a84e5066e0d040a680cb07ea127426f87c501ce221c1f682c106060b6c77482d300ee118423c948b04e2471c94a87ef17221c2c0d891e3206a240437240f981ce0bec18188990dae27ec7a188b327e9039e18086d70b860c4a065c6d70b82181c31684af05ba0a9426f84e524a60534063853081233e84159807680d700d4459813280d30004a4d4059a352) (ReplayFast.packedGroup 6 0x425491587ab090219bc33e93851e72175423280df00f1020e30682ed1f85020604080210c7102065f0800d17c2142c2848b1124de28da028c5a506be4ffc47680bf04820144a1e928d03ca089a026cb69000233cc3858cf522e62fa200dc607009a3d5a004c009003501fe004926080fb00240b8407b801219ca03cc0091e1501de004934080e30024139406b80124aba034c009059d019600492b080bf0dbc1b884bc809f167c6194049986e2ecc7f08e62805b2b2c2888cf8804b30542888a9e801b003473d80250b66372a006c049001a2edc0168fe11ccd00b60128dcb07f217ac13b80251b960c4434c87af0c6a18542ca8e6e801b01ac0128dcb0be20034a4386350f4a1e1c3b987a303f609fc7038e750042343c38683ef08aa0bc40764025809e39ec01285a91ccd00960278e7b0b3e00940278e7b14a632ac7808e5f000230ec03283ed22d201a2012ce6f14a6013c73d83790002009402f832d1c761e0401690dc80d3143c595404f809e39e4a1d804f1cf2009431c87a50ee6169473394651c0d013e529804f064e000461d80690b2e399c03283f11c0d01a601286390f5619f40348d7700e22edc90e84851c0d01c60bb85d30c6210442da404f800230ec3188a531956013c85382771ccd01a65298025000230ec31c87a50dfe01a40f980631cce07dc5db9327227101a60008069187501ae0bb8e6680d3260c68d402594a601a473380250b5239ea012c0691cce254c27780251c7501a6529806b00d232aa035c0711cf63c0472f84eb00d501c6277806b8f8a38ea034c0011876013c0008c3b0b3e39bc2ac806920aa0fb425d84c10952044439540699cde1dc43bd869902f1017e61d804f176e07dc83687030cce3b5402f404f882215b473d81471fc2013a032ccab00ca39ec7f08bb7000e38ec46d8e7480cb10446178f0106ce19543e28e5f1cf238ec24584eb0f91017e2cf8e6e809f08845db4049800230ea01cc00100d500d630f8f7c804f044408a4019809e002600489150a12250a004c00900322b143c486af1ed20fb43d386390e3a008200cc0090032009c03e807f13022f843d28711070622f2013c009004e1e243d38034804f00e448980270b2e25ba01cc08100fe157c2de40198012006401ac6350012184c03b80350012184c46340358012184c30b80691eaa24d200cc019006a1e940248009003e25940048177007101263c3808100fe16ea01cc03910961e94388807f10ce1d7442640398092000401c40498f4a1aac03f807b051607cc38889870012007c03188b68073002400f87a50d5601ec03f887f00ca018c004403580121e943c38039158a00d47f0829c806b1e9400c80390e2201243d28773007200d43c38ac50e22017a035c0070009017e02f8c1c806b02cc03c807d010201ec1ac835505f63d6c92b820d03e63b542b889130aae18ac3078035223642240cb90da806b18ac08083e9006901262b6807d00f601fc426898710920d641aa8f5b24ae078c83d91151f22065c952403980021e9401c8049183a1e94388805f930e22f2024c00900fe2ccc2cb891280731c440008ed310fd006600480190f4a2f8447040278012020403f8f8517c100663888001004d002604180190072002200cc0490032002402f850f10b5017e024801900d6017c430406b809200643ea8049003201c4780884b0b66167c43385a910a2244c1cc805b10b9012603d807f010a002402480710a1e16bc4ad404980e20124035807b00fe021614486950f3249ea035c06b011201ec03f81e080d701ac2d788a280d716bc7808802809300040388049000201c443580010b3e16bc444891300ae2212024cc171e02196a004c00900d60024042804910790216004807b0106207400c880900fe0a243739377130e205a024c01900122024038807b00fe16942cc8835122621a40fb85590fa61baa00cc009003225442858844804f21bc4c388aa803300642858511120900660048085105e00643438048803301c432b80091056009c03e80810a0a006441240498e2e0122042c0090a1e141c415407780022222035c001101d017e2d7807080930024041807d00fe205c1c1881c8073144446640098012252c035800980123c1402f4009830a020c0518009014e01f4040807f0a6e195c0428391016651d48018077052e02ec88b8197216e44d40508555082200e40e6901d0d8a10bc3508049234d01de03b87ef0177195c05d40778cae154403d808100ee24dc1c880b320060a54148908104fe14dc0c280c12122064c83840c19e320ad439286270d0101de1c88077033d02ee9f190b8816706049d580b3275a09f400580c7269102ce0c0823d010201fc7868f830d8e2ca47c440858106000404240a18cae490411286ec810b16cc042886f10e2212443a80a10b5e2212050c07b00fe121414482c51d7e176204dc65703f1021632b8919010902262d785a912cd021603d807f0fc21f543ed89870e2a075c43482890ff216944014083802e01c203bcba70639009e013818080e3252c035c509123d01a6684898680bf24e4284890a80bb00040a8800122e6305a029c0ef182d00ee0088007002a02da008c4af097a017436b800d24de004425781a100a600b4003803b019200541d490f72052470ca298a7914fa27a4212836c8077017425784bb001a)))) (q (q (ReplayFast.packedGroup 6 0x124058808b01322dfc006828f16d9026601680571fc202646b6408b81660034024802d236200b404087a50dfe02c44c1830700922db4162808a816709dc01640b1809200b402b800117f22d3c04cc2c523620032024c049000230da024c02d060e012413b802d01021e9437f89831a2d022e02b8bf91306336202bc05701322bf404582d900ae02646888001186200b4006802507163ff41c980b08117015c04c8d11000230c4016800d004a0e2c0458bb08163060ca06408b8116398204cc02d004a0e2c00f835d0132197c87c87ed05d605ca04cc001182e33ec02b802d01021e943b987a3001a184c72c80991001026e9fe803880af015c016802502ee15b4000800d0716169461b8bb31ce201ec045cbe10f4a1c447fb946b0709015e016800d0002015c072806280af00b400680250716197c7e040558b620022016c00d004a00b40088e390c3a000461c8d1905e201547328e730ab6015c37e817f02224a44260805f89520fb459b405780aa399401680251ce6156c0088e390c3a000461c8d1905e24fcc254929102fe1c0c333870c80ab39cc02a85a51ced0156016859705ca009470280110b5638e4004862124e63d22016c025176a34640068e73000230e4178833900aa0e4c1cb8ca91aea0d74a138e10804b00b405b805f00ae3c040128ab50a22321a012c05700be195c012809b001a2a549348111097a0de42ff947080bf266c2888a28805b051c0008201029200b459080630b4a07cc59386350f4a1eac37f866b062204447588eb909822c4c2cb800907da13bc5919369160500b6662802d017e083c2888a29120e017a016c5a5005a02fc0f980810f4a1ebc37f869d0622022c28883350322353a04dc02d15b501ae06d806a8133156c7f2408f8b52292a045c5111c0501fe2d9800880f7345c03cc5a51a2100b60128017016e003405f81f3268e00b2012c0010049015e46f9436809b1694618404b828e2c1a00cc41f0013002400c8c648013167c00440358a5a18142fd8f651f52002c7e28fb706ea0de4274820880332f6c00c807b00ae01340048001169216bc04d8b910e1602c45f9823700f1006600c807b00022fa200cc07b00ae013400c80f5006a1eec3e080010e221a745a480991eee085c7f8818b07222a6a00cc0090e1616bc2ac839d00ae186c5c880f5280a1004a3380350f7608aca2d801907b603ec025807e80f701ec04580f50f761dcc37f817f0222002426085a907da4154385408b80ae2da403d8ce7011e0c9c2bf89850722013400490030a5a0ccc49e8fb680f701ec0478b9080f7015c004807b16b20c3c02b807b16d20e5c03c808a80f7174c2bf804d001201ec05983910c9a14b47db8fa906ca0024199893c816723447b7800880f7002432b8ef70012196432b8649130a02ec4bb40798ab23c0c37092ab28ce1eec3de87bf01b601e42a287730d6e1b7c82a8f390cc6116c84e405780f6015c004808b1e6a07dc17682f11896189c1b281f080f700040478b9100ae186c0048bd517d201ec1b08bf280f70b148da405780ae026c385800100124a5c03d407f88b601fa047c5af0011015e0048057011d026e2d4800881330024000807b802e2fca026c099009a192c321800901723b042e18b910e1600045f98be918223074601809b01662f5403d908a816702cc004407b85920e5c30f82f71ff600d47e482490f761aec0ed8787192a01ec21d9308813702e42e18099000230440268bf317d20e5c004870b280a026a05cc099001200045f48b49182216bc026809900022fcc1cb800917220b141dc8721244e4d1404dc59f18190266026809b1a960264045864b0c860264385804d0136351c3238fd716f20bbc02a8cd28137192c32180990e16191c7eb8b8d0136192c32180990e1600248db8b91058a422c045409b8c96002432180990e1646dc5c886471fae2e546f282c50136458c67a409b81160266004808f013202e45ca804d1a960024066830b1baa1e4404d40b9809a02e469d8009011e02e404c828d171102ee1cb819b268902e6004808f0172143404c800901760d941468009068e2e3a05dc099171a0b140fb82e90e92312a05cc099009a191c0048b7903ee167c7b78d45127a5012059c6270c8e3db204cc56d28a60884576400f81be003a026c0170013367c000809900121c2c04087a50ee6013406a8c11183a07cc7b4804b01021e943b98f6907da1e8c91387ab0cfa1e1c38e80f301662e44a29907f017d01366cf80090e16048c026822128a502ce7b485d505ae059a026cd9f00121c2c05986131fc202043d287730f462e4c7b4855b07da256402640b38e1617c40f980bf0e1602043d287731bca3da41f6855b000217c413486ff0f4600442fb80f30c2e4fcc67a40099b3e0264004856d0226022a004c5a5172200040598a9b00123042059c0010b4a2e44059865f07160bf2059c00102ee2d242d28b9117e60b148d88c10813302cc04c870a8167367c10c8001143625a40598b910b3a041c7cd89848167367c04087a50ee63da41f6855b000225a43d5867d0f460174059800701e6185c4ac898481672e3c9fc8b88814f0e5c05c40a387164e4c7974045808a260a050c01f21a901be037816081130bbc445408581ae305a03cc61b0ab2199c3378ed509021612009c559064e02040098faf2362) (ReplayFast.packedGroup 6 0x16740068605097e1cdc0888cff02fe306a020cd03009a30d201bcdf5139e383a014c0810f4a1c4437f8d01183a355c0538e28802733fc4c18c1a801f00dc00f800f002600a4000835d01021e9437f93dd183a01145b840298002004c04087a506163072009c03701021e943b98f1b03e6003c009805d017e4b3c4d84013801e00dc173801f06ba02043d287731e3607cc45780be801f010404087a50ee61e8c000800f186a2f4430980130ab63da41f6895916e5004e0208bcd001f02043d5867d0baa003c02080810f4a1bfc3b9804f02fe04440098847179d004e0078037003e02043d286ff130607ec020817f06ba1c443b987a3064e15b4309805700b6004c014405b81021e943c386f300ab4c2427c800c809f00dc02080810f4a1e1c3b983b316ee2dc478d92b31e4646c2009c2390006047c5d280f100f9003e01b801f06ba00040208b5300262d4411c8003168e307400f80810f5619f43d28787064e0ecc2ea92b3001e46c2020c0810f4a0c2c0208037000202043d5867d0bae175406f87a506161e1c3b983b3183a03547738754809b523484284fb001900de026803700aa0172026cfe1006f00dc01f8b7a806f013c02a804d009e051c01b89ba80af157438f93f2809b013404087a3244e1e9438886ff009e051c02b8b73236202043d192270c26193c915804d009e051c10c80810f4a1bfc38887a3244e015c5b982c900262dbc11c87ab0cfa0c9c1cd85d508ce01c400183630be9015e05390850c924f32027c099251501360a3804f009a0032027c05b00ba0c2c027404d809a142402b8ba3051e2daa02dc7a50101015e0278fe116ce16747cd8b8080ab051c027c037123a196a026c507173500de9379169015a068a005c00b0c82098c767400b813a0134005934908ee00da026c6410c8609fc1d980a3078a094404a82bb07561a8c0528353009a174c82c806908d60b8a026c3b303a2118403240498cbe0b647fe80110aa207141a2403d807e3532014cbc7179a2efc0098bce802b0124014857b002a01240f9800109821c740888021007900560148177002a056c000865b0052044c024801503e6013c088804d076d013e18886990f5e2f844f5404d8716457c32f93d126161dd49a9404980c600a201fc509001900a60148014805b147400640298052007c82f40298052056c01f4029805a0284016801f219a00b400f8029259e2952014c02d093a007c0148009005a0b6400f827f011a012482187ac809306141d98373015645148d5839301b63b640d681cb02fa0b2a016c03f112200fc016801f0012012474b8e1b003e32f430c86350f4a0e24242827b05823ff41c981831a51012674a85c70e723eac00686d12692386c21e826305c500fe016801f017e07cc853919c805b01b400f91f2804b141c006c02d0b52013402a8009004a00b4006847d248235ac24585af1ae500360268025001a01246b9400d809a00946b6800d00ae35ba006c00d009a01540048025007e2a849538d5e809b005c016403587ee0ff441440258002009401680350b5230c201ac001004a00b40278025005a16bc61b800d006a016c03f4035804a0e5c5f64025805a013400680790732187c1778035004a017ca2b865724da12a403d8b310ab6396203dc02524de00b42cf831e80bf013400680790c3e0bbc01a80250ab249b402f916880f300b42d7802d0b6600b401a80791e0201ec1b38025001249bc72d852b1c6e1c3c05e407b806a01e4026802d06ce3c04006802524de45a429583ed0b66167c004808b00f62a84768853b1c61022e71a8e571c7e02f203cc04d006a00b403c859f194901e603c8ca1001a009403d851b24de324a03dc805042501e6016800d2482100c2d7859f08fa145465383e119490136012802d006a013403c864928ad01e6012802d024a49bc0ce8ee311e9015e2cf802c80ab16cc016403580aa00d44d781f7145200b40248a4f058a02d403f4055811e00b201ac27f145226bc01685af004a00b42868a4900aa013452585a70fd6164c01a4055949a293c016855b15c201fa026c04d15fa16a4016404da62600b2024c5af005b00340168055009245cc02640498092169402a808b00f209ac01680571ada00047fc8c3080f301e402440558092174c02a807b00aa00940588391005a02043d287110dfe015c026898303e6018c0538d6c809b0154000804d00910156000808b005a02043d28773009202cc05c8055182902e6045802d01021e943b98f6907da156c3d1861312b102ce045802d01021e943b9804919f20156990805481632db402b8b7f051e00b2045c08b0b4a0122045ce61005a01242ce80810f4a1dcc0458e011cd2519424b80088117022c0168099851e33ea045c0571ae10126016804902ee022c04c800118610266016800d0c26022c04087ab0cfa1e943c38099000230dc9fb8c1481330a74045c02500920e4413f802d00ae02043d287870e221bfc3b987a3001a184c0458d731ce2398c2f8855b1ed207ec1f68e030bee029c1f7845501da147a045c08b1a2a015c016800d011633648d882c91a220124016800d0c2602043d192270ca21eac33e85d5214606e4233827f0f4a1e1c2f881f502724aca045c02d001a184c02b802500920e4404087ab0cfa1e943c387110dfe029c6b68d7127ee353a024c02d00ae)) (q (ReplayFast.packedGroup 6 0x140258566800b037400283272352459c24093850126421ca4091d108c601dc0d6852b23ad0076022801d23a9011602580452061021e8a3804b2281020e002849c809f00bc3e14017802e013a030c01700c100161a3800481030504002407f802e275203ed241000901ee1e8800480f318f400240758cae0012038c63b000901be2d6800480db005c6bd403d802e00f2035c017075101a600b8a0680cb005c5064063802e284202fc0171801017600b8a0880b7005c6c64057802e31ba02ac63f0009012600b8d7e807f005c6cc403b802e364201cce4b0a3238f2017c379000900b600b8033182e35e488c8c671af6418430f82ef0ab2131423d402b800a167c00285af0a5a478a014c3650009009e2d98004804316a40024017802e001200fd1e723d2132c77a4015802a007c81c803b23e1007e01c8049207900568f69037008247aa009c05900724d9a008c59f0009002e005800f8b5e0012005c0050cae4904a0d805a800b000400f80130056001c00782f1005a004430e83970016001432887bb0e220e04006851d0a0200a2002c011003e004c006800f072e009c01082f1000a001c005855b0a12005430e84ab166100b601f8014804f001c02b800c801f00fc0074011807e0042009c03f0025008e30e802d0ca50086000802a803f0154010401b8cf21c12003c007004e001c937802e800f3ac431280070036036200ec0372059006e00385a90c4a234c38e81290b6619040009318800f006c2d48007003a04b4013401d800e006c1fe8eba800f12bc25e8007023a009a003c00700360074000813300421c7457f83f70046007c34f40238c8219149738f86803f008c00f401da4de009a00dc0010036007402e85b306ca167c29691e7093a478c02591d880bb16b432a8ac0803b4bac00dc0071d620014088871d07da0034284801d0af2006a02dc551044a14d2014d0bf0051015e28e85090029015600b802711b2197c0378017005d01461cc80d0809f4c3c10284a4801310a4004404d88260022025c4190011012620b8008808b106c0044041883a002201dc423001100e620a8008806f10940044035880a0022019c4eb001100a62cb8028800b00140e7402f800a4c42015c0051cb900a600282e4804f001405b4023800a4f4a010c0051c21007e0028920803b00145d0401b800a308200ac0051bed004e0028d5a80230014717400f800a3412005ce27000b003c04087a50dfe00140008201013e054a002c0050b4a003a002c00d0016004448681770a12001404087ab0cfa233c48d927b10ad0046006800f003e018c10e820b0cfe07cc0bb8011002a02043d286ff000214241ad801d003618ac010809f0026340439b8d06804300140008c3517ea2d2c0548c228037006c307401d80c607cc0bb8011002a02043d286ff000a000401a80830e3a30d460e801d17e9006e0f98015000a096400d401f80c605dc000857702bd007604087ab0cfa19bc0048597003a188407b401d81021e9437f8001002500462d5800f801a001404087a3244e1e94388800b000214246a98cfd1832013470d4005800a003c008838b01021e9437f8001004e014a008c00d001e0ecca16400f8cbe1554008835d11da02043d286ff000202fc0f9800f00220d7447680bf003a197c0028225003e094c29c8051054d007e9ff8022803b00441ae88ed0b56012a008c0151e8a00442d5865f000a012c1c580ae802300542d5800b15f900160058177000a00440248a548023002c0bb8b06800b001400a817700164c9c1b98075251e4352002c01103e602fc16c801103e600149e181770056401499c4011800a4c9c04087a50dfe0004042400582ee001c000800b004200440f98005117222049a38970800b0d7400380011f4a0012008c35d07120b640008087000a190c2fd8607054207040ee400f8bea260c32d400b807e003c2b68011003e02043d287730dfe051c6a0800b003a00a401581f30ae63c6c38380d507da245c3158083006d00ae16c800b010e00e49fe809103d100a600e8147002202043d28773001e12c425982d90052021c04b867e805307cc10a8f1b122d0076008801f028e003c2b680290bfe00cc017802b003a002c01c835d04ce08f499c40298056004400781470016007c2b6803918ea1b62008c147043202043d287730022183417682fb0052111460e402981021e9437f92bc802301040088081008a000429b87a50f0e1dcc0078391030a18c401d802100523da43d6822f2612119c0b240458f46489c3d28787001e18c401d8021008a01541174045808a355a020c041001e0e440008028808302043d287731e3607cc5ff8c2301021e943b98f6907da341c04087a50dfe25ea01bc2310c1d0046020800f028e004401b859d009e35746a68d5517c21e8c913800d0a3a2cd2027c00b02d100de0078147002201042b6891b1ab238b400f800b009200dc1c982d90135010602780411a0d013e020804f1c5a16747cd8e22809f01040008c2280830ecc5f087a3244e1e943b98631001e00ec02080450ab63da478d83ed03e602fc0698cfb0c26256460b40459be63834a2a8d0080830ecc5f087af0d3a1e8c9138631001e00ec13f80411be634048428f772776148c290806a80832f843d192270f4a1c4437f8773001e3da478d83ed03e602fc06980410b8e) (q (ReplayFast.packedGroup 5 0x4603584c1004e000e0018014801b01f4071807d19f601ac18393510036003400e801f02d605b40b780110a3a008c8fd914d23ee1eec37f808500a6011c42c8746803f448c892895d0a3a132426587130eb632d200ec0071dc6034200dc0070a55000e0ae800280335044001401780f2000a009c071000500462838e12801300bc00140058052000e01380030056003c04180070012000c0158011001e00f40098aad27920014036803b00660752002c0030056003c0098aad001200f40088021000200d400280e9094a11cc00c920c8027000c015800f283602040028003005603a4004803d001e12842398471003d0016004803d000a000c01080110f8601740348063006a15640ff85d48013003c004929f000600ac36884a0801300240078003005601ec24e4009800600ac00b80e9001e178c001802b002e03a4008800900b24d9c00980050042003c000801b094a00b40158473003a0032016c4cd0066131c01a9119182e2b5c0308088803b38d48f48aa10071005e001802b001e005c36e804f00362ab200bc009000a4c0400b401b80ea154200bd3670006004402c80410026008400b84cd1e9a3fb200bce35154228f2004c0030056003c075849d094201d41124005800600ac0078009155a005c0028011000e042400d8cc1193a00b4659401b800600ac0078aad27920074008801b07324464729802d806600d48ea401d801e470c89f80d1238a1504721401b9c6a01447504009800a0044007800100ea01542ff80091d42311466082ef097a2a54940400980ea01542ff8003005601ec0028021001e12ec25e8551044a0fb40888009197600c464e8579006a2d8c4f3926d0dba2354039825b04c20a7c09a8058801301d402a85ff097a044403d8005001e0004004803518562aac729400980ea01542ff800f0002002432d926d1549002603a80550bfe12f408884bb07da154403d80050006003c9348703152a19ac53d800900ce1b72002c0030022003c000805b00ae017c002807500f6015401e85ff006a01942a884bb097a1b741f6811100ce49a400d8008800b003c01f801100b6000c0158aad0092001c01e93c9006a1f92001c007004e001423e80210022003c000807d0006012c01b902d04c2006402c86d10e52476200cc02d0079000e0088019010e03740028021001e4754232804504c2096c12791ad22d6479c00181d9277e007439487a923864d9c8d181ab0ce9007606284790da2055c8f291c321ce134c09f401980320072002c027000a013400cc01900964722026c005004e00768e6804d23a900160088027000e0074127800304b60984010800f010e) (ReplayFast.packedGroup 2 0x280250002002403f4001804e01ac006800700160004001400b80161302006c07d000f001c0068009147500360358007001a0044007801300321fda009c00700de3c4c068400f801a001c008806b00124c04007853301a10046008800b800e10b40054001885a0004009806b002e089499b80210085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35146 : (runProg 6 (evenMask 217) (s35146,get4 s35146 0) p35146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h12 h23 h28 h30 h46 h55 h64 h80 h84 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4038 u12 12),(R Z6772 u99 99),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z4826 u12 12),(R (R Z7799 u99 99) u108 108),(R Z887 u20 20)⟩,⟨Z1770,Z5349,Z1770,Z1770⟩,⟨(R u121 Z2957 121),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4292,Z6986,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4923 u93 93),Z1077,Z1077⟩,⟨Z2036,Z5452,Z2036,Z2036⟩,⟨Z3341,Z5841,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4510 u127 127),Z7284,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5003 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2304 46),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3566,Z6160,Z3566,Z3566⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4719 u117 117) u127 127),(R Z7592 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5242,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2633,(R Z5637 u127 127),Z2633,Z2633⟩,⟨Z3787,(R Z6468 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4076,(R Z6832 u99 99),(R u65 Z24 65)⟩,⟨Z908,(R Z4846 u12 12),Z908,Z908⟩,⟨Z1831,(R Z5371 u102 102),Z1831,Z1831⟩,⟨(R u57 Z3032 57),(R Z5745 u102 102),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4356 u117 117),Z7056,(R Z298 u102 102)⟩,⟨Z1124,Z4945,Z1124,Z1124⟩,⟨(R Z2079 u102 102),(R Z5481 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3388,(R Z5867 u127 127),Z3388,Z3388⟩⟩,⟨⟨Z477,(R Z4548 u102 102),(R (R Z7361 u28 28) u55 55),Z477⟩,⟨(R Z1338 u122 122),(R Z5030 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2418,(R Z5569 u93 93),Z2418,Z2418⟩,⟨Z3614,Z6240,Z3614,Z3614⟩⟩,⟨⟨(R Z703 u110 110),(R Z4746 u12 12),(R Z7643 u28 28),(R Z703 u110 110)⟩,⟨(R Z1574 u23 23),(R Z5266 u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5656 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3854,(R Z6548 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R Z6862 u55 55),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),(R (R Z4872 u12 12) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,(R Z5402 u127 127),Z1888,Z1888⟩,⟨(R u126 Z3195 126),(R Z5798 u117 117),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4412 u93 93),Z7147,(R u71 Z329 71)⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5500,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3469,Z5996,Z3469,Z3469⟩⟩,⟨⟨(R Z519 u3 3),(R Z4632 u109 109),(R (R (R Z7446 u28 28) u80 80) u99 99),(R Z519 u3 3)⟩,⟨Z1379,Z5054,Z1379,Z1379⟩,⟨Z2461,Z5591,Z2461,Z2461⟩,⟨Z3653,(R Z6308 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),(R Z4787 u12 12),(R Z7736 u28 28),(R u71 Z748 71)⟩,⟨Z1633,Z5300,Z1633,Z1633⟩,⟨(R u126 Z2813 126),(R Z5681 u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3886,(R Z6636 u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4243,Z6923,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4889 u12 12),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1977,(R Z5432 u102 102),Z1977,Z1977⟩,⟨(R Z3315 u127 127),(R (R Z5824 u109 109) u117 117),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4467 u127 127),(R Z7248 u28 28),(R u71 Z361 71)⟩,⟨Z1223,Z4984,Z1223,Z1223⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5517 u93 93) u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3519,Z6068,Z3519,Z3519⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4672 u127 127),(R Z7508 u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1427,(R Z5218 u117 117),Z1427,Z1427⟩,⟨(R u57 Z2524 57),Z5618,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3727,Z6384,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z840 65),(R Z4807 u12 12),(R (R Z7759 u28 28) u108 108),(R u65 Z840 65)⟩,⟨(R u1 Z1678 1),(R Z5323 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2916 116),(R Z5701 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z3999 u12 12),Z6731,(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4055,Z6794,(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z4833 u12 12),(R (R Z7826 u55 55) u99 99),(R u84 Z892 84)⟩,⟨(R Z1788 u3 3),Z5356,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2961 121),(R Z5732 u102 102),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u127 127),(R Z6995 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4929 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2046,(R Z5457 u102 102),Z2046,Z2046⟩,⟨Z3355,(R Z5847 u117 117),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z4526 u102 102),(R Z7295 u80 80),(R u65 Z428 65)⟩,⟨Z1296,(R Z5007 u102 102),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5551 u93 93) u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3572,Z6180,Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z4730 u127 127),(R Z7604 u55 55),Z654⟩,⟨(R u126 Z1541 126),(R Z5247 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z5642 u127 127),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3805,Z6484,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4090 u109 109),(R Z6839 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z4851 u12 12) u102 102) u109 109),Z917,Z917⟩,⟨(R Z1841 u52 52),Z5384,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u121 Z3058 121),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4368 u127 127),Z7065,(R u7 Z315 7)⟩,⟨Z1128,(R Z4951 u127 127),Z1128,Z1128⟩,⟨Z2083,(R Z5486 u109 109),Z2083,Z2083⟩,⟨Z3415,(R (R Z5871 u117 117) u127 127),Z3415,Z3415⟩⟩,⟨⟨(R u106 Z481 106),Z4595,(R (R Z7379 u99 99) u108 108),(R u106 Z481 106)⟩,⟨Z1353,(R Z5034 u109 109),Z1353,Z1353⟩,⟨Z2434,(R (R Z5576 u93 93) u127 127),Z2434,Z2434⟩,⟨Z3619,(R Z6256 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),(R Z4768 u12 12),(R (R Z7690 u28 28) u99 99),(R u7 Z710 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5279,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5660 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3861,(R (R Z6568 u28 28) u55 55),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4191,(R Z6874 u108 108),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4876 u12 12) u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5418 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z5804,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4420 u93 93) u127 127),(R Z7159 u108 108),(R u71 Z333 71)⟩,⟨Z1202,(R (R Z4968 u93 93) u102 102),Z1202,Z1202⟩,⟨Z2195,(R Z5504 u117 117),Z2195,Z2195⟩,⟨Z3473,(R Z6016 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z529,(R Z4642 u109 109),(R (R Z7450 u28 28) u80 80),Z529⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨(R Z2479 u64 64),Z5596,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3663,(R Z6328 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z774,(R Z4792 u12 12),(R (R Z7741 u28 28) u99 99),Z774⟩,⟨(R Z1653 u80 80),Z5305,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5685 u109 109),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3947,(R Z6660 u108 108),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z4252 u127 127),(R Z6934 u80 80),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1028,(R (R Z4893 u12 12) u127 127),Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z5437,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3320,(R (R Z5828 u109 109) u117 117),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z367 71),Z4478,(R Z7254 u28 28),(R u71 Z367 71)⟩,⟨Z1228,Z4988,Z1228,Z1228⟩,⟨(R Z2241 u99 99),(R Z5523 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3528,Z6092,Z3528,Z3528⟩⟩,⟨⟨Z599,Z4686,(R Z7526 u28 28),Z599⟩,⟨(R u84 Z1431 84),(R Z5223 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),(R Z5624 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,Z6408,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R Z4811 u12 12),(R (R Z7767 u28 28) u55 55),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5328 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2923 116),(R Z5707 u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4008 u12 12) u102 102),(R Z6744 u108 108),(R (R Z4008 u12 12) u102 102),(R (R Z4008 u12 12) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R Z6805 u55 55),(R u1 Z16 1)⟩,⟨Z899,(R (R Z4837 u12 12) u127 127),(R Z7843 u108 108),Z899⟩,⟨Z1818,(R Z5362 u127 127),Z1818,Z1818⟩,⟨Z3018,(R Z5736 u102 102),Z3018,Z3018⟩⟩,⟨⟨Z269,Z4322,Z7003,Z269⟩,⟨Z1106,Z4934,Z1106,Z1106⟩,⟨Z2055,(R (R Z5463 u102 102) u127 127),Z2055,Z2055⟩,⟨Z3373,Z5855,Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4532 u102 102),(R (R Z7303 u80 80) u108 108),Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5011 u102 102) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5560 u93 93) u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3591,(R Z6196 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4737 u12 12) u93 93),(R (R Z7614 u99 99) u108 108),(R u46 Z665 46)⟩,⟨(R u126 Z1546 126),Z5252,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2665 u99 99),(R Z5646 u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3827,(R Z6508 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R (R Z6844 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z4855 u12 12) u102 102) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1860 116),(R Z5391 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3071,(R Z5789 u109 109),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R Z4376 u93 93),Z7090,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z4955 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5490 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3425,Z5964,Z3425,Z3425⟩⟩,⟨⟨(R u106 Z486 106),Z4614,(R (R Z7413 u28 28) u80 80),(R u106 Z486 106)⟩,⟨Z1361,(R Z5038 u117 117),Z1361,Z1361⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5580 u93 93) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3639,Z6272,Z3639,Z3639⟩⟩,⟨⟨(R u7 Z719 7),(R Z4777 u12 12),(R Z7708 u108 108),(R u7 Z719 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5286 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5673,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3866,Z6584,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4207,(R (R Z6880 u55 55) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R (R Z4881 u12 12) u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1926 46),(R (R Z5423 u93 93) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R Z5813 u117 117) u127 127),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4440 u109 109),(R (R Z7195 u80 80) u99 99),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z4974 u93 93),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2206,(R Z5508 u127 127),Z2206,Z2206⟩,⟨Z3493,Z6036,Z3493,Z3493⟩⟩,⟨⟨Z541,(R (R Z4647 u109 109) u127 127),(R (R Z7461 u80 80) u99 99),Z541⟩,⟨Z1392,Z5203,Z1392,Z1392⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5601 u102 102),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3691,Z6352,Z3691,Z3691⟩⟩,⟨⟨Z782,(R Z4796 u12 12),(R (R Z7748 u28 28) u99 99),Z782⟩,⟨(R Z1657 u80 80),(R Z5311 u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5689 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z3976 u12 12),Z6680,(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4267,(R Z6940 u80 80),(R u84 Z179 84)⟩,⟨(R Z1047 u23 23),(R (R Z4897 u12 12) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u71 Z2012 71),Z5441,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3324,(R (R Z5832 u109 109) u117 117),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),Z4486,Z7262,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z4994 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z5529 u93 93),Z2259,Z2259⟩,⟨Z3545,Z6116,Z3545,Z3545⟩⟩,⟨⟨Z620,(R Z4692 u127 127),(R (R Z7548 u99 99) u108 108),Z620⟩,⟨(R u84 Z1435 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5628 u109 109) u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z6428,Z3775,Z3775⟩⟩,⟨⟨Z859,(R (R (R Z4815 u12 12) u93 93) u102 102),(R (R Z7778 u99 99) u108 108),Z859⟩,⟨Z1724,(R Z5338 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2941 57),(R Z5720 u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4020 u12 12) u109 109),Z6753,(R (R Z4020 u12 12) u109 109),(R (R Z4020 u12 12) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u93 93),(R Z6814 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R Z4842 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R Z5367 u102 102),Z1823,Z1823⟩,⟨(R u57 Z3022 57),(R Z5741 u102 102),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z4342,(R Z7019 u99 99),Z294⟩,⟨Z1114,Z4939,Z1114,Z1114⟩,⟨Z2074,Z5476,Z2074,Z2074⟩,⟨Z3382,(R Z5862 u127 127),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z470 106),(R Z4542 u102 102),(R Z7353 u28 28),(R u106 Z470 106)⟩,⟨Z1328,(R Z5025 u117 117),Z1328,Z1328⟩,⟨Z2404,(R (R Z5564 u93 93) u109 109),Z2404,Z2404⟩,⟨Z3596,Z6216,Z3596,Z3596⟩⟩,⟨⟨Z695,(R Z4742 u12 12),(R Z7627 u108 108),Z695⟩,⟨Z1560,(R (R Z5260 u102 102) u109 109),Z1560,Z1560⟩,⟨(R u116 Z2697 116),(R Z5651 u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3832,Z6524,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4104,(R Z6849 u99 99),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R (R Z4868 u12 12) u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1873,(R Z5395 u109 109),Z1873,Z1873⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5794 u109 109),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4400 u93 93),Z7123,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z4960,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2171 106),(R Z5495 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3441,Z5980,Z3441,Z3441⟩⟩,⟨⟨Z512,(R Z4623 u109 109),(R (R Z7437 u80 80) u99 99),Z512⟩,⟨Z1372,(R Z5046 u127 127),Z1372,Z1372⟩,⟨(R u46 Z2455 46),(R (R Z5586 u93 93) u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3645,(R Z6292 u55 55),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z4782 u12 12),(R Z7723 u108 108),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z5677,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3881,(R Z6604 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4224 u109 109),Z6896,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4885 u12 12) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u46 Z1933 46),(R (R Z5427 u93 93) u117 117),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3303 126),(R (R Z5819 u109 109) u117 117),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4458,(R Z7223 u108 108),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z4979,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2215,(R (R Z5513 u93 93) u109 109),Z2215,Z2215⟩,⟨Z3501,Z6052,Z3501,Z3501⟩⟩,⟨⟨Z574,Z4662,(R (R (R Z7485 u55 55) u80 80) u108 108),Z574⟩,⟨Z1423,Z5210,Z1423,Z1423⟩,⟨(R u57 Z2509 57),(R Z5605 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3703,Z6368,Z3703,Z3703⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u12 12) u102 102),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5318,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5694 u117 117),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z3994 u12 12) u93 93),Z6714,(R (R Z3994 u12 12) u93 93),(R (R Z3994 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R Z4284 u109 109),(R Z6964 u99 99),Z194⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4901 u12 12),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5448,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R (R Z5836 u109 109) u127 127),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z404 1),(R Z4498 u117 117),(R (R Z7274 u99 99) u108 108),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),(R Z4998 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2297 46),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3550,Z6136,Z3550,Z3550⟩⟩,⟨⟨Z626,(R Z4712 u117 117),(R Z7588 u28 28),Z626⟩,⟨(R u84 Z1440 84),Z5235,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2598 116),Z5632,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3782,(R Z6448 u55 55),Z3782,Z3782⟩⟩,⟨⟨Z883,(R (R Z4820 u12 12) u93 93),(R Z7790 u55 55),Z883⟩,⟨(R u106 Z1752 106),(R Z5344 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5724 u102 102) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4027 u12 12),Z6759,(R Z4027 u12 12),(R Z4027 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4039 u12 12),(R (R Z6786 u80 80) u99 99),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R (R Z4827 u12 12) u102 102),(R Z7808 u108 108),(R Z888 u20 20)⟩,⟨Z1771,(R Z5352 u102 102),Z1771,Z1771⟩,⟨(R u121 Z2958 121),(R (R Z5729 u102 102) u109 109),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4294,(R Z6988 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4925,Z1079,Z1079⟩,⟨Z2041,(R Z5453 u127 127),Z2041,Z2041⟩,⟨Z3351,(R Z5842 u127 127),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R Z4518 u102 102),(R Z7286 u55 55),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5004 u102 102) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R (R Z5539 u93 93) u102 102),Z2310,Z2310⟩,⟨Z3568,(R Z6168 u55 55),Z3568,Z3568⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4720 u117 117) u127 127),(R (R Z7593 u28 28) u108 108),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z5639 u117 117),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3789,Z6472,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4080 u102 102),Z6833,(R u65 Z25 65)⟩,⟨Z909,(R Z4847 u12 12),Z909,Z909⟩,⟨Z1833,(R (R Z5372 u102 102) u127 127),Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R (R Z5746 u102 102) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4359,Z7059,(R u7 Z302 7)⟩,⟨Z1125,Z4946,Z1125,Z1125⟩,⟨(R Z2080 u102 102),(R Z5482 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3390,(R Z5868 u127 127),Z3390,Z3390⟩⟩,⟨⟨Z478,(R (R Z4550 u102 102) u127 127),(R Z7366 u108 108),Z478⟩,⟨(R Z1339 u122 122),(R Z5031 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2420,(R (R Z5571 u93 93) u127 127),Z2420,Z2420⟩,⟨Z3615,Z6244,Z3615,Z3615⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4747 u12 12) u117 117),(R (R Z7648 u28 28) u108 108),(R (R Z704 u80 80) u110 110)⟩,⟨Z1584,(R (R Z5267 u102 102) u127 127),Z1584,Z1584⟩,⟨(R u116 Z2703 116),(R Z5657 u102 102),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3858,(R Z6552 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R Z6864 u99 99),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4873 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1893,(R Z5407 u127 127),Z1893,Z1893⟩,⟨(R u126 Z3197 126),Z5799,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4414 u93 93),(R Z7152 u99 99),(R u71 Z330 71)⟩,⟨Z1196,(R Z4965 u127 127),Z1196,Z1196⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨Z3470,(R Z6004 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z522,(R (R Z4635 u109 109) u117 117),(R (R Z7447 u28 28) u80 80),Z522⟩,⟨Z1381,(R Z5055 u127 127),Z1381,Z1381⟩,⟨Z2463,Z5592,Z2463,Z2463⟩,⟨Z3656,(R (R Z6312 u28 28) u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4788 u12 12) u102 102),(R (R Z7737 u28 28) u108 108),(R u71 Z749 71)⟩,⟨Z1634,Z5301,Z1634,Z1634⟩,⟨(R u126 Z2816 126),(R Z5682 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3895 u12 12),(R Z6644 u99 99),(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4244,(R Z6925 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4890 u12 12) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1981 7),Z5434,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z5825 u109 109),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R Z4468 u127 127),(R (R Z7250 u28 28) u99 99),(R u71 Z363 71)⟩,⟨Z1224,Z4985,Z1224,Z1224⟩,⟨(R Z2238 u108 108),(R Z5519 u93 93),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3521,(R Z6076 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4674,(R Z7515 u99 99),(R (R Z595 u80 80) u108 108)⟩,⟨(R u84 Z1428 84),Z5219,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2541 121),Z5619,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3729,Z6392,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z843 65),(R Z4808 u12 12),(R (R Z7762 u28 28) u55 55),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5324,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2917 116),(R Z5703 u117 117),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4002 u12 12),Z6732,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,Z6795,(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R (R Z4834 u12 12) u117 117),(R (R Z7827 u99 99) u108 108),(R u84 Z894 84)⟩,⟨(R Z1789 u3 3),Z5357,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u121 Z2962 121),(R Z5733 u102 102),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,(R Z4312 u127 127),(R Z6996 u28 28),Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z4930,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2047,(R Z5458 u102 102),Z2047,Z2047⟩,⟨Z3357,Z5850,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4527 u102 102),(R (R Z7297 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5008 u102 102) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5556 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3575,Z6184,Z3575,Z3575⟩⟩,⟨⟨(R u46 Z656 46),(R Z4731 u127 127),(R Z7605 u99 99),(R u46 Z656 46)⟩,⟨(R u126 Z1542 126),Z5249,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2640 116),(R Z5643 u117 117),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3806,(R Z6492 u55 55),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4091 u109 109),(R Z6840 u28 28),(R u65 Z29 65)⟩,⟨Z932,(R (R Z4852 u12 12) u102 102),Z932,Z932⟩,⟨(R Z1843 u52 52),Z5387,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z3059 121),(R Z5750 u102 102),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4371 u93 93),(R Z7070 u80 80),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u71 Z1158 71),(R Z4952 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5487 u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R Z5872 u127 127),Z3417,Z3417⟩⟩,⟨⟨(R u106 Z482 106),Z4598,(R Z7391 u55 55),(R u106 Z482 106)⟩,⟨Z1355,(R (R Z5035 u109 109) u127 127),Z1355,Z1355⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5577 u93 93) u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3620,Z6260,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),(R Z4772 u12 12),(R Z7692 u28 28),(R u7 Z713 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5281 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5661 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3862,Z6572,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4195,Z6875,(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R (R Z4877 u12 12) u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5419 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),(R Z5806 u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z334,(R Z4426 u102 102),Z7160,Z334⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z4971 u93 93) u109 109),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2196,(R (R Z5505 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3488,Z6020,Z3488,Z3488⟩⟩,⟨⟨Z535,(R Z4643 u109 109),(R (R (R Z7452 u28 28) u55 55) u80 80),Z535⟩,⟨Z1389,(R Z5197 u102 102),Z1389,Z1389⟩,⟨Z2488,(R Z5597 u127 127),Z2488,Z2488⟩,⟨Z3665,(R Z6332 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R Z779 u12 12),(R Z4793 u12 12),(R Z7743 u28 28),(R Z779 u12 12)⟩,⟨Z1654,(R Z5306 u127 127),Z1654,Z1654⟩,⟨(R Z2874 u117 117),(R (R Z5686 u109 109) u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3967,Z6664,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4255,(R (R Z6936 u28 28) u80 80),(R (R Z163 u3 3) u12 12)⟩,⟨Z1032,(R (R Z4894 u12 12) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R Z5829 u109 109),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z370 71),Z4479,(R (R Z7256 u28 28) u55 55),(R u71 Z370 71)⟩,⟨Z1232,(R Z4990 u127 127),Z1232,Z1232⟩,⟨Z2247,(R (R Z5524 u93 93) u109 109),Z2247,Z2247⟩,⟨Z3530,(R Z6100 u55 55),Z3530,Z3530⟩⟩,⟨⟨Z609,Z4688,(R (R Z7527 u28 28) u108 108),Z609⟩,⟨Z1432,(R (R Z5224 u93 93) u102 102),Z1432,Z1432⟩,⟨(R Z2556 u117 117),(R Z5625 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,(R Z6412 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4812 u12 12) u127 127),(R Z7769 u99 99),(R u65 Z853 65)⟩,⟨(R Z1706 u99 99),(R (R Z5329 u93 93) u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2924,(R (R Z5717 u102 102) u109 109),Z2924,Z2924⟩,⟨(R Z4014 u12 12),Z6748,(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,Z6807,(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R (R Z4838 u12 12) u102 102),(R (R Z7845 u55 55) u108 108),(R u84 Z901 84)⟩,⟨Z1819,(R Z5364 u102 102),Z1819,Z1819⟩,⟨(R u57 Z3019 57),(R (R Z5737 u102 102) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,Z4323,(R Z7005 u108 108),Z270⟩,⟨Z1108,(R Z4936 u127 127),Z1108,Z1108⟩,⟨Z2061,(R Z5473 u109 109),Z2061,Z2061⟩,⟨Z3375,(R Z5857 u117 117),Z3375,Z3375⟩⟩,⟨⟨Z446,(R Z4535 u102 102),(R Z7322 u28 28),Z446⟩,⟨Z1317,(R Z5021 u109 109),Z1317,Z1317⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5561 u93 93) u109 109),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3593,Z6200,Z3593,Z3593⟩⟩,⟨⟨(R u46 Z667 46),(R Z4738 u12 12),(R Z7615 u99 99),(R u46 Z667 46)⟩,⟨Z1553,(R Z5254 u117 117),Z1553,Z1553⟩,⟨(R u116 Z2694 116),(R Z5647 u117 117),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3828,Z6512,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4098,(R Z6845 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z4856 u12 12) u102 102),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u116 Z1863 116),(R Z5392 u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5790 u109 109),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4392 u93 93) u109 109),(R Z7097 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z4957,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5491,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3427,Z5968,Z3427,Z3427⟩⟩,⟨⟨Z487,(R Z4618 u127 127),(R (R Z7419 u80 80) u108 108),Z487⟩,⟨(R Z1363 u28 28),Z5039,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2452 u127 127),(R (R Z5582 u93 93) u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,Z6276,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R Z4778 u12 12),(R Z7713 u99 99),(R u7 Z720 7)⟩,⟨Z1606,(R Z5289 u109 109),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5674,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3868,(R Z6588 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,Z6889,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z4882 u12 12) u109 109) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,(R Z5424 u93 93),Z1928,Z1928⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5815 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4444,(R (R Z7198 u80 80) u108 108),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R (R Z4975 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,(R Z5509 u93 93),Z2207,Z2207⟩,⟨Z3495,Z6040,Z3495,Z3495⟩⟩,⟨⟨Z543,(R (R Z4648 u109 109) u127 127),(R (R Z7464 u80 80) u108 108),Z543⟩,⟨Z1393,(R Z5207 u127 127),Z1393,Z1393⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5602 u102 102),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3692,Z6356,Z3692,Z3692⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4799 u12 12) u93 93),(R (R Z7749 u28 28) u99 99),(R Z783 u12 12)⟩,⟨(R Z1658 u80 80),(R Z5312 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2878,Z5691,Z2878,Z2878⟩,⟨(R Z3982 u12 12),(R Z6688 u55 55),(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4270 u102 102),(R (R Z6942 u80 80) u108 108),(R u84 Z184 84)⟩,⟨(R Z1049 u23 23),(R (R Z4898 u12 12) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2013 71),(R Z5443 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,(R (R Z5833 u109 109) u117 117),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z396 1),Z4490,(R Z7265 u99 99),(R u1 Z396 1)⟩,⟨(R u57 Z1244 57),Z4995,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2263 u42 42),(R Z5530 u93 93),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3546,Z6120,Z3546,Z3546⟩⟩,⟨⟨Z621,(R Z4694 u117 117),(R Z7557 u108 108),Z621⟩,⟨(R u84 Z1437 84),(R Z5232 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5629 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z6432,Z3776,Z3776⟩⟩,⟨⟨Z864,(R (R Z4817 u12 12) u93 93),(R Z7779 u99 99),Z864⟩,⟨(R Z1734 u42 42),Z5340,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2945 57),(R (R Z5721 u102 102) u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4022 u12 12),(R Z6754 u28 28),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,Z6818,(R u65 Z21 65)⟩,⟨(R u84 Z905 84),(R Z4843 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R Z5368 u102 102),Z1825,Z1825⟩,⟨(R u57 Z3029 57),(R (R Z5742 u102 102) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4344,(R Z7031 u108 108),(R Z295 u102 102)⟩,⟨Z1118,Z4940,Z1118,Z1118⟩,⟨Z2076,(R Z5477 u117 117),Z2076,Z2076⟩,⟨Z3384,(R Z5863 u117 117),Z3384,Z3384⟩⟩,⟨⟨Z472,(R Z4544 u102 102),(R Z7356 u28 28),Z472⟩,⟨Z1331,Z5026,Z1331,Z1331⟩,⟨Z2407,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2407,Z2407⟩,⟨Z3609,Z6224,Z3609,Z3609⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4743 u12 12) u109 109),(R (R Z7629 u55 55) u108 108),(R (R Z700 u80 80) u110 110)⟩,⟨Z1563,(R Z5261 u102 102),Z1563,Z1563⟩,⟨(R u116 Z2698 116),(R Z5652 u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3833,(R Z6532 u55 55),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),Z6851,(R u1 Z37 1)⟩,⟨Z969,(R Z4869 u12 12),Z969,Z969⟩,⟨Z1874,(R (R Z5396 u109 109) u127 127),Z1874,Z1874⟩,⟨(R u116 Z3106 116),(R (R Z5795 u109 109) u127 127),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4402 u93 93),(R (R Z7133 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z4961,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5496,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,Z5984,Z3443,Z3443⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4624 u109 109),(R Z7439 u80 80),(R (R Z514 u3 3) u12 12)⟩,⟨Z1373,Z5048,Z1373,Z1373⟩,⟨(R u46 Z2456 46),(R Z5587 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3647,(R Z6296 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4783 u12 12) u127 127),(R Z7727 u108 108),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5295,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z5678,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3882,Z6620,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R Z6910 u99 99),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4886 u12 12),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u46 Z1935 46),(R Z5429 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3304 126),(R Z5820 u109 109),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4460,(R Z7238 u28 28),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),(R Z4980 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2228,(R Z5514 u93 93),Z2228,Z2228⟩,⟨Z3503,Z6056,Z3503,Z3503⟩⟩,⟨⟨Z575,Z4663,(R Z7491 u28 28),Z575⟩,⟨Z1424,(R Z5211 u102 102),Z1424,Z1424⟩,⟨(R u57 Z2512 57),(R Z5606 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,Z6372,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z817 1),(R Z4804 u12 12),(R Z7754 u28 28),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R Z5319 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2910 116),Z5695,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z3995 u12 12) u93 93),(R Z6716 u80 80),(R (R Z3995 u12 12) u93 93),(R (R Z3995 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4286,(R Z6972 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4902 u12 12) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2024 u99 99),Z5449,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3333,(R (R Z5837 u109 109) u127 127),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z405 1),(R Z4500 u117 117),(R Z7275 u99 99),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z4999,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2299 46),(R (R Z5535 u93 93) u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3551,(R Z6144 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R Z646 u93 93),(R Z4714 u117 117),(R Z7589 u28 28),(R Z646 u93 93)⟩,⟨Z1443,(R Z5236 u102 102),Z1443,Z1443⟩,⟨(R u116 Z2602 116),Z5633,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3783,Z6452,Z3783,Z3783⟩⟩,⟨⟨Z884,(R (R (R Z4822 u12 12) u93 93) u117 117),(R Z7791 u108 108),Z884⟩,⟨(R u106 Z1753 106),Z5346,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2954 121),(R (R Z5725 u102 102) u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4028 u12 12),(R Z6760 u108 108),(R Z4028 u12 12),(R Z4028 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u12 12),(R Z6788 u80 80),(R u1 Z6 1)⟩,⟨(R Z890 u20 20),(R Z4829 u12 12),(R (R Z7823 u99 99) u108 108),(R Z890 u20 20)⟩,⟨Z1773,Z5354,Z1773,Z1773⟩,⟨(R u121 Z2959 121),(R (R Z5730 u102 102) u109 109),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4303,(R Z6992 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z4926 u102 102),Z1082,Z1082⟩,⟨Z2042,(R Z5455 u102 102),Z2042,Z2042⟩,⟨Z3352,(R Z5843 u117 117),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4523 u102 102) u109 109),(R Z7287 u108 108),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R Z5005 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2321 u61 61),(R (R Z5540 u93 93) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3569,Z6172,Z3569,Z3569⟩⟩,⟨⟨Z652,Z4722,(R Z7594 u28 28),Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5245,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2635 u52 52) u55 55),Z5640,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3801,Z6476,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4087,Z6834,(R u65 Z26 65)⟩,⟨Z910,(R (R Z4848 u12 12) u127 127),Z910,Z910⟩,⟨Z1836,(R Z5382 u109 109),Z1836,Z1836⟩,⟨(R u121 Z3047 121),(R (R Z5747 u102 102) u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4360,(R Z7061 u99 99),(R u7 Z304 7)⟩,⟨Z1126,Z4949,Z1126,Z1126⟩,⟨Z2081,(R Z5483 u109 109),Z2081,Z2081⟩,⟨Z3412,(R Z5869 u117 117),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z479 106),(R Z4590 u109 109),Z7367,(R u106 Z479 106)⟩,⟨(R Z1340 u122 122),(R (R Z5032 u109 109) u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2423,(R Z5574 u93 93),Z2423,Z2423⟩,⟨Z3616,Z6248,Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z4749 u12 12),(R Z7659 u55 55),Z705⟩,⟨Z1585,(R Z5277 u109 109),Z1585,Z1585⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5658 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3859,(R (R Z6556 u28 28) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4119 u127 127),(R (R Z6865 u99 99) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),(R Z4874 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,Z5409,Z1897,Z1897⟩,⟨(R u126 Z3199 126),(R Z5801 u127 127),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4416 u93 93),(R Z7153 u99 99),(R u71 Z331 71)⟩,⟨Z1197,(R Z4966 u93 93),Z1197,Z1197⟩,⟨Z2190,(R Z5502 u127 127),Z2190,Z2190⟩,⟨Z3471,Z6008,Z3471,Z3471⟩⟩,⟨⟨Z523,(R Z4638 u109 109),(R (R Z7448 u28 28) u80 80),Z523⟩,⟨Z1384,(R Z5056 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2469 46),Z5593,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3658,(R Z6316 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),(R Z4790 u12 12),(R Z7738 u28 28),(R u71 Z751 71)⟩,⟨Z1637,(R Z5302 u127 127),Z1637,Z1637⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5683 u109 109) u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3923,(R (R Z6652 u55 55) u99 99),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,Z6926,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4891 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),(R Z5435 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z5826 u109 109),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),(R Z4470 u102 102),(R Z7252 u28 28),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z4986,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5520 u93 93) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3524,Z6080,Z3524,Z3524⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4679 u117 117),(R Z7518 u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1429 84),(R Z5221 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),(R Z5621 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,(R Z6400 u55 55),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4809 u12 12) u117 117),(R (R Z7763 u28 28) u108 108),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5326 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2920,(R (R Z5704 u117 117) u127 127),Z2920,Z2920⟩,⟨(R Z4004 u12 12),(R Z6741 u99 99),(R Z4004 u12 12),(R Z4004 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4058,(R Z6799 u99 99),(R u1 Z14 1)⟩,⟨Z895,(R Z4835 u12 12),(R (R (R Z7829 u55 55) u99 99) u108 108),Z895⟩,⟨(R Z1790 u3 3),Z5358,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2963 121),(R (R Z5734 u102 102) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4319,(R (R Z6997 u28 28) u108 108),Z267⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨Z2052,(R Z5459 u102 102),Z2052,Z2052⟩,⟨Z3359,(R Z5851 u127 127),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R Z4528 u102 102),(R Z7298 u80 80),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5009 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5558 u93 93) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3579,Z6188,Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z4734 u12 12),(R Z7608 u108 108),Z657⟩,⟨(R u126 Z1544 126),(R Z5250 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2644 116),Z5644,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3823,(R Z6496 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u109 109),(R (R Z6841 u28 28) u99 99),(R u65 Z30 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z4853 u12 12) u102 102),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1856 116),(R Z5389 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z3060 121),(R (R Z5751 u102 102) u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4372 u93 93),(R Z7073 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2105 u42 42),Z5488,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3418,Z5956,Z3418,Z3418⟩⟩,⟨⟨(R u106 Z484 106),Z4602,(R Z7392 u108 108),(R u106 Z484 106)⟩,⟨Z1358,Z5036,Z1358,Z1358⟩,⟨(R Z2449 u109 109),(R Z5578 u93 93),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3632,Z6264,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z714 7),(R Z4775 u12 12),(R (R Z7693 u28 28) u108 108),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5284 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2709 116),(R (R Z5662 u102 102) u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3863,(R Z6576 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4199 u93 93),(R Z6877 u55 55),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z4879 u12 12) u109 109) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5420 u93 93) u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5810 u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4427 u102 102),(R Z7167 u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z4972 u93 93),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2198,Z5506,Z2198,Z2198⟩,⟨Z3489,(R Z6028 u55 55),Z3489,Z3489⟩⟩,⟨⟨Z538,(R Z4644 u109 109),(R Z7458 u80 80),Z538⟩,⟨Z1390,Z5199,Z1390,Z1390⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5599 u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3689,(R Z6340 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u12 12),(R Z4794 u12 12),(R (R Z7744 u28 28) u108 108),(R Z780 u12 12)⟩,⟨(R Z1655 u80 80),(R Z5307 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2875 u117 117) u127 127),Z5687,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z3971 u127 127),(R Z6672 u55 55),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4256,(R Z6937 u80 80),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1044 u23 23),(R Z4895 u12 12),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1995 7),(R Z5439 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z5830 u109 109),Z3322,Z3322⟩⟩,⟨⟨Z387,(R Z4482 u109 109),(R Z7258 u99 99),Z387⟩,⟨Z1235,(R Z4991 u102 102),Z1235,Z1235⟩,⟨Z2248,(R Z5525 u93 93),Z2248,Z2248⟩,⟨Z3531,Z6104,Z3531,Z3531⟩⟩,⟨⟨Z615,(R Z4690 u127 127),(R Z7538 u55 55),Z615⟩,⟨Z1433,(R (R Z5227 u93 93) u109 109),Z1433,Z1433⟩,⟨Z2560,(R Z5626 u109 109),Z2560,Z2560⟩,⟨Z3762,Z6416,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4813 u12 12) u93 93),(R Z7772 u108 108),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5332 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2928,(R Z5718 u102 102),Z2928,Z2928⟩,⟨(R Z4016 u12 12),(R Z6749 u80 80),(R Z4016 u12 12),(R Z4016 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4064,(R Z6808 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z902 84),(R Z4840 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R (R Z5365 u102 102) u109 109),Z1820,Z1820⟩,⟨(R u57 Z3020 57),(R (R Z5739 u102 102) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4326 u102 102),(R Z7009 u99 99),Z287⟩,⟨Z1109,Z4937,Z1109,Z1109⟩,⟨Z2064,Z5474,Z2064,Z2064⟩,⟨Z3376,(R (R Z5859 u117 117) u127 127),Z3376,Z3376⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4539 u102 102) u117 117),(R Z7333 u28 28),(R Z461 u12 12)⟩,⟨Z1322,Z5023,Z1322,Z1322⟩,⟨Z2401,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2401,Z2401⟩,⟨Z3594,(R Z6208 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u46 Z670 46),(R Z4739 u12 12),(R Z7623 u108 108),(R u46 Z670 46)⟩,⟨Z1554,(R Z5257 u127 127),Z1554,Z1554⟩,⟨(R u116 Z2695 116),(R Z5648 u117 117),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3829,Z6516,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4099,(R (R Z6847 u28 28) u55 55),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),(R (R Z4857 u12 12) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5393 u109 109) u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5791 u109 109),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4394 u93 93),Z7102,(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z4958 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z5493 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3428,(R Z5972 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4619 u127 127),(R Z7428 u80 80),Z493⟩,⟨(R Z1364 u28 28),Z5040,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,(R Z6280 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z4779 u12 12),(R (R Z7714 u99 99) u108 108),(R u7 Z722 7)⟩,⟨Z1614,(R Z5290 u109 109),Z1614,Z1614⟩,⟨(R u116 Z2713 116),Z5675,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3875,Z6592,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4210 u102 102),Z6892,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4883 u12 12),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z1929 46),(R Z5425 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3301 126),(R Z5817 u109 109),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4455 u117 117),(R Z7211 u108 108),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),(R Z4976 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2210,(R (R Z5510 u93 93) u102 102),Z2210,Z2210⟩,⟨Z3498,(R Z6044 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z544,Z4650,(R (R (R Z7470 u80 80) u99 99) u108 108),Z544⟩,⟨Z1421,(R Z5208 u93 93),Z1421,Z1421⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z5603 u102 102),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3696,Z6360,Z3696,Z3696⟩⟩,⟨⟨(R Z784 u12 12),(R Z4800 u12 12),(R (R (R Z7750 u28 28) u99 99) u108 108),(R Z784 u12 12)⟩,⟨Z1659,Z5315,Z1659,Z1659⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z5692 u127 127),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R Z3983 u12 12),(R (R Z6700 u55 55) u108 108),(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4271 u102 102),(R Z6955 u108 108),(R u84 Z187 84)⟩,⟨(R Z1070 u93 93),(R (R Z4899 u12 12) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z5445,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R Z7268 u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z4996,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5531 u93 93) u127 127),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3547,Z6124,Z3547,Z3547⟩⟩,⟨⟨Z623,Z4702,(R Z7568 u28 28),Z623⟩,⟨(R u84 Z1438 84),(R Z5233 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2589 116),(R Z5630 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3778,(R Z6436 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z873,(R (R (R Z4818 u12 12) u93 93) u109 109),(R Z7787 u108 108),Z873⟩,⟨(R u106 Z1740 106),(R Z5341 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2946 57),(R Z5722 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4024 u12 12),Z6756,(R Z4024 u12 12),(R Z4024 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,Z6823,(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R Z4844 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R (R Z5369 u102 102) u117 117),Z1827,Z1827⟩,⟨(R u57 Z3030 57),(R (R Z5743 u102 102) u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4346,Z7037,(R Z296 u102 102)⟩,⟨Z1121,(R Z4941 u102 102),Z1121,Z1121⟩,⟨(R Z2077 u102 102),Z5478,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3385,(R (R Z5865 u117 117) u127 127),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z473 106),(R Z4546 u102 102),(R (R Z7358 u28 28) u108 108),(R u106 Z473 106)⟩,⟨(R Z1336 u122 122),(R Z5028 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2413,(R Z5566 u93 93),Z2413,Z2413⟩,⟨Z3610,(R Z6232 u55 55),Z3610,Z3610⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4744 u12 12),(R Z7633 u28 28),(R (R Z701 u80 80) u110 110)⟩,⟨Z1566,(R Z5262 u102 102),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5654 u102 102),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3835,(R Z6536 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4111,(R Z6852 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z4870 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,Z5397,Z1879,Z1879⟩,⟨(R u116 Z3115 116),Z5796,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4407 u93 93) u117 117),(R Z7134 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z4962 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5498 u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3445,Z5988,Z3445,Z3445⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4628 u109 109),(R (R Z7440 u80 80) u108 108),(R (R Z515 u3 3) u12 12)⟩,⟨Z1374,(R Z5050 u127 127),Z1374,Z1374⟩,⟨(R u46 Z2458 46),Z5589,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,(R Z6300 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4785 u12 12) u93 93),(R (R Z7734 u28 28) u99 99),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5297 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5679 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z6628 u55 55),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,(R Z6913 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),(R Z4887 u12 12),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1937,(R (R Z5430 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u126 Z3305 126),(R Z5821 u109 109),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R Z7241 u99 99),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z4982,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2234,(R Z5515 u93 93),Z2234,Z2234⟩,⟨Z3505,Z6060,Z3505,Z3505⟩⟩,⟨⟨Z586,Z4666,(R Z7502 u28 28),Z586⟩,⟨(R u84 Z1425 84),Z5213,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2515 57),(R (R Z5607 u102 102) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z6376 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4805 u12 12) u109 109),(R (R Z7755 u28 28) u108 108),(R u1 Z819 1)⟩,⟨(R u1 Z1672 1),Z5320,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2911 116),Z5696,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R Z3996 u12 12) u93 93),Z6723,(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4290,Z6976,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4903 u12 12) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2030,(R Z5450 u117 117),Z2030,Z2030⟩,⟨Z3335,Z5838,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),Z4502,(R (R Z7277 u55 55) u99 99),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5000,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2300 46),(R (R Z5536 u93 93) u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3563,Z6148,Z3563,Z3563⟩⟩,⟨⟨(R Z647 u109 109),(R Z4716 u117 117),(R (R Z7590 u28 28) u99 99),(R Z647 u109 109)⟩,⟨Z1461,Z5238,Z1461,Z1461⟩,⟨(R Z2611 u122 122),(R Z5634 u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3784,(R Z6456 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4824 u12 12) u93 93),(R (R Z7793 u55 55) u108 108),(R Z885 u20 20)⟩,⟨(R u106 Z1758 106),Z5347,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2955 121),(R (R Z5726 u102 102) u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4030 u12 12),Z6761,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u12 12) u127 127),(R (R Z6789 u80 80) u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z4832 u12 12),(R Z7824 u99 99),(R u84 Z891 84)⟩,⟨(R Z1787 u3 3),(R Z5355 u109 109),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2960 121),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4306,(R (R Z6994 u28 28) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4928,Z1088,Z1088⟩,⟨Z2044,(R (R Z5456 u102 102) u109 109),Z2044,Z2044⟩,⟨Z3353,(R Z5846 u127 127),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4524 u102 102) u109 109),(R (R Z7289 u55 55) u108 108),(R u65 Z427 65)⟩,⟨Z1288,(R Z5006 u102 102),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3570,(R Z6176 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4726 u127 127),(R (R Z7596 u28 28) u55 55),Z653⟩,⟨(R u126 Z1539 126),(R Z5246 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2637 u52 52),Z5641,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,(R Z6480 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R Z6835 u108 108),(R u65 Z27 65)⟩,⟨Z915,(R (R Z4850 u12 12) u102 102),Z915,Z915⟩,⟨(R Z1839 u52 52),Z5383,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3048 121),(R (R Z5748 u102 102) u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4362,(R Z7064 u108 108),(R u7 Z308 7)⟩,⟨Z1127,Z4950,Z1127,Z1127⟩,⟨(R Z2082 u102 102),(R Z5485 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3413,(R (R Z5870 u117 117) u127 127),Z3413,Z3413⟩⟩,⟨⟨Z480,Z4594,(R Z7369 u55 55),Z480⟩,⟨Z1341,(R Z5033 u109 109),Z1341,Z1341⟩,⟨Z2432,(R Z5575 u93 93),Z2432,Z2432⟩,⟨Z3617,Z6252,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4750 u12 12) u127 127),Z7661,(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),Z5278,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2706 116),(R (R Z5659 u102 102) u117 117),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3860,(R Z6560 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u127 127),(R Z6866 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R (R Z4875 u12 12) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5411 u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3201 126),(R Z5803 u117 117),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4419 u93 93) u127 127),(R (R Z7154 u99 99) u108 108),(R u71 Z332 71)⟩,⟨Z1198,(R Z4967 u93 93),Z1198,Z1198⟩,⟨Z2194,(R Z5503 u117 117),Z2194,Z2194⟩,⟨Z3472,Z6012,Z3472,Z3472⟩⟩,⟨⟨Z525,(R Z4640 u109 109),(R (R (R Z7449 u28 28) u80 80) u108 108),Z525⟩,⟨Z1386,(R Z5194 u93 93),Z1386,Z1386⟩,⟨Z2472,(R Z5594 u117 117),Z2472,Z2472⟩,⟨Z3661,(R (R Z6324 u80 80) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4791 u12 12) u109 109),(R (R Z7740 u28 28) u55 55),(R Z754 u80 80)⟩,⟨Z1641,(R Z5303 u117 117),Z1641,Z1641⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5684 u109 109),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3939,Z6656,Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z141,(R Z4251 u127 127),(R Z6928 u108 108),Z141⟩,⟨Z1023,(R Z4892 u12 12),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5436,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R (R Z5827 u109 109) u127 127),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R Z4472 u102 102),(R (R Z7253 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R Z4987 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5521 u93 93) u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3527,Z6084,Z3527,Z3527⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4683,(R (R Z7524 u28 28) u99 99),(R (R Z598 u80 80) u108 108)⟩,⟨Z1430,(R Z5222 u93 93),Z1430,Z1430⟩,⟨(R u121 Z2547 121),Z5622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3742,Z6404,Z3742,Z3742⟩⟩,⟨⟨(R u65 Z847 65),(R Z4810 u12 12),(R (R (R Z7765 u28 28) u55 55) u108 108),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5327 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2921 116),Z5705,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R (R Z4006 u12 12) u102 102),Z6743,(R (R Z4006 u12 12) u102 102),(R (R Z4006 u12 12) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R Z6802 u108 108),(R u1 Z15 1)⟩,⟨Z897,(R Z4836 u12 12),(R Z7836 u55 55),Z897⟩,⟨(R Z1791 u3 3),Z5360,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5735 u102 102),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z268,Z4320,(R Z7002 u99 99),Z268⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z2053,(R (R Z5460 u102 102) u117 117),Z2053,Z2053⟩,⟨Z3372,(R Z5853 u117 117),Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4530 u102 102),(R (R Z7300 u80 80) u99 99),Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5010 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5559 u93 93) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3589,Z6192,Z3589,Z3589⟩⟩,⟨⟨Z663,(R Z4735 u12 12),(R Z7613 u99 99),Z663⟩,⟨(R u126 Z1545 126),Z5251,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2646 116),Z5645,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3826,Z6500,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4095,(R Z6843 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z4854 u12 12) u102 102),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1857,(R Z5390 u109 109),Z1857,Z1857⟩,⟨(R Z3069 u127 127),(R (R Z5752 u102 102) u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4374 u93 93),(R (R Z7075 u80 80) u99 99),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z4954,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5489,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3422,Z5960,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z485 106),Z4610,(R (R Z7407 u80 80) u108 108),(R u106 Z485 106)⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5579 u93 93),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3635,(R Z6268 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4776 u12 12) u109 109),(R Z7704 u55 55),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),(R Z5285 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5672 u109 109),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3864,Z6580,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R Z6878 u108 108),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4880 u12 12) u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,(R Z5422 u93 93),Z1925,Z1925⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z5811 u117 117),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4428 u102 102),(R Z7178 u28 28),(R u7 Z336 7)⟩,⟨(R Z1206 u23 23),(R Z4973 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2204,(R Z5507 u127 127),Z2204,Z2204⟩,⟨Z3491,Z6032,Z3491,Z3491⟩⟩,⟨⟨Z540,(R (R Z4646 u109 109) u127 127),(R (R Z7460 u55 55) u80 80),Z540⟩,⟨Z1391,(R Z5200 u109 109),Z1391,Z1391⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z5600 u102 102) u109 109),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3690,(R (R Z6348 u55 55) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4795 u12 12) u117 117),(R (R Z7747 u28 28) u55 55),(R Z781 u12 12)⟩,⟨(R Z1656 u80 80),(R (R Z5309 u117 117) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2876 u127 127),Z5688,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z3974 u12 12),(R Z6676 u108 108),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z4263,(R (R Z6939 u80 80) u99 99),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1046 u23 23),(R Z4896 u12 12),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2007 71),Z5440,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R (R Z5831 u109 109) u127 127),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z4484 u109 109),(R Z7261 u108 108),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z4993,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R Z5526 u93 93),Z2250,Z2250⟩,⟨Z3534,(R Z6112 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z618,(R Z4691 u127 127),(R Z7547 u99 99),Z618⟩,⟨(R u84 Z1434 84),(R Z5230 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5627 u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R Z6424 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4814 u12 12) u93 93),(R Z7777 u99 99),(R u65 Z856 65)⟩,⟨Z1718,(R Z5333 u93 93),Z1718,Z1718⟩,⟨(R u57 Z2939 57),(R Z5719 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4018 u12 12) u109 109),Z6750,(R (R Z4018 u12 12) u109 109),(R (R Z4018 u12 12) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u93 93),(R Z6811 u99 99),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R (R Z4841 u12 12) u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R Z5366 u102 102),Z1822,Z1822⟩,⟨(R u57 Z3021 57),(R Z5740 u102 102),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R Z4340 u109 109),(R (R Z7018 u99 99) u108 108),Z290⟩,⟨Z1112,(R Z4938 u93 93),Z1112,Z1112⟩,⟨Z2073,Z5475,Z2073,Z2073⟩,⟨Z3380,(R Z5861 u127 127),Z3380,Z3380⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4540 u102 102) u117 117),Z7337,(R (R Z462 u12 12) u42 42)⟩,⟨Z1326,Z5024,Z1326,Z1326⟩,⟨Z2402,(R (R Z5563 u93 93) u109 109),Z2402,Z2402⟩,⟨Z3595,Z6212,Z3595,Z3595⟩⟩,⟨⟨Z683,(R (R Z4740 u12 12) u102 102),(R Z7626 u55 55),Z683⟩,⟨Z1557,(R Z5259 u102 102),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5649 u117 117) u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3830,(R Z6520 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,Z4100,Z6848,Z35⟩,⟨(R u84 Z948 84),(R (R (R Z4858 u12 12) u102 102) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5394 u109 109),Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5793 u109 109),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u93 93),Z7112,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z4959,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,Z5976,Z3430,Z3430⟩⟩,⟨⟨Z509,(R Z4620 u127 127),(R (R Z7434 u28 28) u80 80),Z509⟩,⟨Z1370,(R Z5041 u127 127),Z1370,Z1370⟩,⟨Z2454,(R Z5584 u93 93),Z2454,Z2454⟩,⟨Z3644,Z6284,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4780 u12 12) u117 117),(R Z7715 u99 99),(R u7 Z723 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5291 u109 109) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5676 u117 117),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3880,(R Z6600 u55 55),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4212 u102 102),(R Z6894 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z4884 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,(R Z5426 u93 93),Z1931,Z1931⟩,⟨(R u126 Z3302 126),(R Z5818 u109 109),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4456 u117 117),(R Z7217 u28 28),(R u7 Z340 7)⟩,⟨Z1217,(R (R Z4978 u93 93) u127 127),Z1217,Z1217⟩,⟨Z2213,(R Z5512 u93 93),Z2213,Z2213⟩,⟨Z3500,Z6048,Z3500,Z3500⟩⟩,⟨⟨Z545,Z4654,(R (R Z7479 u80 80) u108 108),Z545⟩,⟨(R u84 Z1422 84),Z5209,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R (R Z5604 u102 102) u117 117),Z2507,Z2507⟩,⟨Z3697,(R Z6364 u28 28),Z3697,Z3697⟩⟩,⟨⟨Z811,(R Z4801 u12 12),(R (R Z7751 u28 28) u99 99),Z811⟩,⟨(R u1 Z1663 1),(R Z5316 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z5693,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R Z3990 u12 12),(R Z6708 u55 55),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨Z189,(R Z4272 u102 102),(R Z6961 u28 28),Z189⟩,⟨(R Z1072 u117 117),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z5447,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3327,(R Z5835 u109 109),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z401 1),Z4494,(R Z7273 u99 99),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z4997,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5533 u93 93) u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3548,Z6128,Z3548,Z3548⟩⟩,⟨⟨Z625,(R Z4706 u127 127),(R Z7578 u28 28),Z625⟩,⟨Z1439,(R (R Z5234 u93 93) u127 127),Z1439,Z1439⟩,⟨Z2596,(R (R Z5631 u109 109) u127 127),Z2596,Z2596⟩,⟨Z3780,Z6440,Z3780,Z3780⟩⟩,⟨⟨Z882,(R (R Z4819 u12 12) u93 93),Z7788,Z882⟩,⟨(R u106 Z1746 106),Z5343,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2947 57),(R Z5723 u102 102),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4026 u12 12),(R Z6757 u99 99),(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,Z6831,(R u65 Z23 65)⟩,⟨Z907,(R (R Z4845 u12 12) u117 117),Z907,Z907⟩,⟨Z1829,(R Z5370 u102 102),Z1829,Z1829⟩,⟨(R u57 Z3031 57),(R Z5744 u102 102),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4350,Z7050,(R Z297 u102 102)⟩,⟨Z1123,(R Z4944 u109 109),Z1123,Z1123⟩,⟨(R Z2078 u102 102),(R Z5480 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3386,Z5866,Z3386,Z3386⟩⟩,⟨⟨(R u106 Z476 106),(R Z4547 u102 102),(R Z7359 u28 28),(R u106 Z476 106)⟩,⟨(R Z1337 u122 122),(R Z5029 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2415,(R (R Z5568 u93 93) u117 117),Z2415,Z2415⟩,⟨Z3613,(R Z6236 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4745 u12 12),(R Z7639 u108 108),(R (R Z702 u80 80) u110 110)⟩,⟨Z1569,(R Z5263 u102 102),Z1569,Z1569⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5655 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3837,(R (R Z6544 u28 28) u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4112,(R Z6855 u55 55),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z4871 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z5401,Z1885,Z1885⟩,⟨(R (R Z3120 u108 108) u122 122),Z5797,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4408 u93 93) u117 117),(R Z7141 u108 108),(R u71 Z328 71)⟩,⟨Z1177,Z4963,Z1177,Z1177⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5499 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3447,(R Z5992 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4631 u109 109),(R (R Z7444 u28 28) u80 80),(R (R Z518 u3 3) u12 12)⟩,⟨Z1375,(R Z5051 u117 117),Z1375,Z1375⟩,⟨Z2459,(R Z5590 u109 109),Z2459,Z2459⟩,⟨Z3651,(R Z6304 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z4786 u12 12),(R Z7735 u28 28),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R Z5680 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3884,(R Z6632 u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u117 117),Z6920,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4888 u12 12) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u46 Z1939 46),Z5431,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3306 126),(R (R Z5822 u109 109) u127 127),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4466 u127 127),(R Z7244 u108 108),(R u7 Z344 7)⟩,⟨Z1222,(R Z4983 u109 109),Z1222,Z1222⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5516 u93 93),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3506,(R Z6064 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z593 u80 80),(R Z4670 u127 127),(R Z7505 u99 99),(R Z593 u80 80)⟩,⟨Z1426,Z5215,Z1426,Z1426⟩,⟨(R u57 Z2518 57),(R Z5617 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,Z6380,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z823 1),(R Z4806 u12 12),(R (R Z7758 u28 28) u55 55),(R u1 Z823 1)⟩,⟨(R u1 Z1677 1),Z5321,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2914,(R Z5697 u127 127),Z2914,Z2914⟩,⟨(R Z3998 u12 12),(R Z6724 u99 99),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4291,(R Z6978 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4922,Z1076,Z1076⟩,⟨Z2033,Z5451,Z2033,Z2033⟩,⟨Z3339,Z5840,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R Z7283 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5001 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2302 46),(R (R Z5537 u93 93) u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3564,Z6152,Z3564,Z3564⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4718 u117 117) u127 127),(R Z7591 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5239 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,Z5635,Z2613,Z2613⟩,⟨Z3786,Z6460,Z3786,Z3786⟩⟩,⟨⟨(R Z886 u20 20),(R (R (R Z4825 u12 12) u93 93) u127 127),(R Z7795 u55 55),(R Z886 u20 20)⟩,⟨(R Z1761 u102 102),(R Z5348 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2956 121),(R (R Z5727 u102 102) u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4036 u12 12) u117 117),Z6768,(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35146 ok35146)
