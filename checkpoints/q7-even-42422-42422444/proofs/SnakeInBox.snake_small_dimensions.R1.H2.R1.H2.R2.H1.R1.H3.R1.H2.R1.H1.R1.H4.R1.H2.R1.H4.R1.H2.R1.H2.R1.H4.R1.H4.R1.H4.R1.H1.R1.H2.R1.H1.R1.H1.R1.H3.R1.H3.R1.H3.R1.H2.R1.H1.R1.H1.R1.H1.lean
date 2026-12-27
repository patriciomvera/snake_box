import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 7674539165976971395084) (lf 90117)) (node (lf 87046201075363972919820312) (lf 1035944469373550603) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 954875284410613892) (lf 918828889097732140) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 16845283360) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 614411) (lf 954846689523597323) (lf 8781695095570539806740) (lf 614411)) (node (lf 127555161325704) (lf 6346382606463792283672) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793800333) (lf 8486466143189543338036) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 1130517865746268182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 94567328989228) (lf 999917870841004064) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 963853890657894424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 123157516992608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640521278) (lf 1130534359763107882) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619751945) (lf 105557411708935) (lf 8191291225207982391364) (lf 18143619751945)) (node (lf 4094124077) (lf 864776897476165660) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1116998268758130752) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 8191029983444245594120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3539313) (lf 8781415867995595816972) (lf 1204359)) (node (lf 12013887651) (lf 117656804786262) (lf 12013887651) (lf 12013887651)) (node (lf 7047159879) (lf 1008900881645305900) (lf 7047159879) (lf 7047159879)) (node (lf 7584161895) (lf 1130494775062216712) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552835717) (lf 83571944325144) (lf 7305703369191469744150) (lf 112711552835717)) (node (lf 33538393350187) (lf 774702706307989528) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1116991671688314932) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 999883787524096026) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 954862082686615563) (lf 7453376409769309945894) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 954875276826345530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 1130531062570352702) (lf 3178761) (lf 3178761))) (node (node (lf 118757524684936) (lf 9060614202) (lf 8560262142076933308496) (lf 118757524684936)) (node (lf 106115691372719) (lf 9150593952646429409308) (lf 106115691372719) (lf 106115691372719)) (node (lf 1835231) (lf 963886875604074580) (lf 1835231) (lf 1835231)) (node (lf 3506491) (lf 7969849198544423469064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 675621310113693716) (lf 2483134469)) (node (lf 99517413499013) (lf 136347495645195) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 100067638591540) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 1130494775330652172) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187979) (lf 918820090991050763) (lf 909811792090497050) (lf 1187979)) (node (lf 792728653582860428) (lf 963870386016665624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1008911881861857344) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 127551201411104) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283269) (lf 98963563118603) (lf 7305766433879904206896) (lf 117110136283269)) (node (lf 99517749035156) (lf 7527082315773431414812) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120901717) (lf 7822338327135587500096) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 1130522267282505802) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 1008911876090232839) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 810742498443296812) (lf 12953567408) (lf 12953567408)) (node (lf 123709823844560) (lf 117655261102166) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195211) (lf 8560226073697495678984) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 702645106632753163) (lf 972858889278324756) (lf 319495)) (node (lf 8486322024707295297670) (lf 126451354222603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 864790091615698996) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960551) (lf 1130500273425743892) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 8560226083593100328986) (lf 5436219409)) (node (lf 11879702699) (lf 864774698452910104) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 1035944474742407252) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712122600) (lf 1130512369261789222) (lf 16712122600) (lf 16712122600))) (node (node (lf 118209782145171) (lf 117659959124054) (lf 8560199081786545356862) (lf 118209782145171)) (node (lf 8120705077) (lf 1035927980323160092) (lf 8120705077) (lf 8120705077)) (node (lf 136904298930329) (lf 963875880487796800) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195173) (lf 7969624018563054534664) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 1035940071326973963) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 94564040261676) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1117019159478976602) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 7305577262904345001996) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 765688905285763084) (lf 286731)) (node (lf 1335331) (lf 1117009264881107028) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8265096202707324796972) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 138000521404464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 963853892469833752) (lf 855766396733489174) (lf 1663115)) (node (lf 58827831877675) (lf 702645110793535512) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1035926877187555380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 137999044313114) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 7674701308757696561188) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 83569997987864) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610110881991) (lf 126456051925094) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 1130514568956166192) (lf 3195139) (lf 3195139))) (node (node (lf 2214797321) (lf 117653516009483) (lf 7969930297422576746566) (lf 2214797321)) (node (lf 4362575901) (lf 918820093407363100) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9150548943038434689100) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 882780298318970888) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3506547) (lf 8781505939988143390732) (lf 1335435)) (node (lf 1315079681447600162) (lf 123154362794074) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7047094341) (lf 1035922479812231212) (lf 7047094341) (lf 7047094341)) (node (lf 1908967) (lf 1130512367248523272) (lf 1908967) (lf 1908967))) (node (node (lf 7527046280383705464964) (lf 1116976279800709144) (lf 7674728322658879438870) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 7527082313574408159256) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223437) (lf 116560447045690) (lf 6510223437) (lf 6510223437)) (node (lf 2056403) (lf 137999715434528) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 963869285632622644) (lf 8191291208715307974694) (lf 99516339626131)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 1008922871206674490) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1130517868833275972) (lf 3293449) (lf 3293449))) (node (node (lf 50029859676187) (lf 136347495383051) (lf 8781695136252470034526) (lf 50029859676187)) (node (lf 105565935550638) (lf 85769424027676) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018337) (lf 116555749474388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 7305793433487435923464) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 8191029990041315360788) (lf 10000343173)) (node (lf 1368103) (lf 1035951068926492768) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 918833285130829876) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 1130512367516958732) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 963856091224653852) (lf 1071941381091754010) (lf 1433735)) (node (lf 1062946280693858444) (lf 100065759543320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1116998272918945856) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1130496975964553252) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230218758660702340) (lf 12214288391) (lf 8781541988576371720240) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 918839884214009920) (lf 6510288921) (lf 6510288921)) (node (lf 3195163) (lf 1044949470611832912) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1035933476740448320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581232) (lf 918834391085056044) (lf 1581232) (lf 1581232)) (node (lf 1859779) (lf 9150593984532266614870) (lf 1859779) (lf 1859779)) (node (lf 3440973) (lf 8781623031379431981064) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 810731504870522904) (lf 7453367392674450538516) (lf 1368199)) (node (lf 11879637129) (lf 1117019159478976523) (lf 11879637129) (lf 11879637129)) (node (lf 12249124497688531386436) (lf 918833287144243252) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 1130522263658627092) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456905) (lf 810742500255236140) (lf 972874282441244704) (lf 11879456905)) (node (lf 11745452199) (lf 918817892907712536) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217476) (lf 117659958722646) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 892989) (lf 1130525563401519142) (lf 892989) (lf 892989))) (node (node (lf 963870386017198214) (lf 123157516910603) (lf 8560226103384309628990) (lf 963870386017198214)) (node (lf 171531867521048) (lf 864776894657544220) (lf 171531867521048) (lf 171531867521048)) (node (lf 1117015867454570648) (lf 1035933474257322048) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227943) (lf 6272559592575707807752) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 112159515033676) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 94565516656684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 1035951066711900256) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 8191020978444014092300) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 972854491231813644) (lf 548899)) (node (lf 3422904355) (lf 117653784674315) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575395639430) (lf 963864884297777196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 138003608412254) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 24740957888517) (lf 1008889888475185176) (lf 972859988789952534) (lf 24740957888517)) (node (lf 90068884532267570048622602) (lf 819749700382326808) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 8486511179185817124916) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 1130496975293464602) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 98965106671668) (lf 8781623046772594769956) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1008889886529028120) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 136351656640624) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 1130531061630828592) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 123154362794042) (lf 8560262136579375169606) (lf 84122774184073)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 9150593979034708475980) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 999873890375434248) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3424633) (lf 7674755338759085572108) (lf 1597603)) (node (lf 1351843) (lf 126453166162010) (lf 1351843) (lf 1351843)) (node (lf 7046995977) (lf 1116987273641852972) (lf 7046995977) (lf 7046995977)) (node (lf 59930564976683) (lf 1130525561388253192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253969) (lf 810733698323546123) (lf 7674755344256643710998) (lf 253969)) (node (lf 90673421238059478307651596) (lf 8486313005409049673752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 126456051843130) (lf 6510223377) (lf 6510223377)) (node (lf 1728691) (lf 138001460477984) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1008905281637974068) (lf 8781650069469870669862) (lf 99516339658901)) (node (lf 3557187605) (lf 8264916049926136627228) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 7114276922) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 1130514570432561222) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 954868683179196480) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356260897) (lf 7084360466799689891884) (lf 35738356260897) (lf 35738356260897)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 8560172030501967134728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 7453178241490100633620) (lf 11074117765)) (node (lf 1324114368627269638) (lf 123152819290123) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291233317385855918090) (lf 98963563167796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941709) (lf 1130525561656688652) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 1008892087766876188) (lf 8191120065332397817882) (lf 2214731789)) (node (lf 4228259887) (lf 1035911484024504344) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1008918478931624012) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1130514568150859812) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256524826167014998022) (lf 105565331185728) (lf 8781623053369664536624) (lf 10256524826167014998022)) (node (lf 135801968320663) (lf 9150395794262824747036) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 8265096213702441074752) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473693) (lf 1130534363252768862) (lf 3473693) (lf 3473693))) (node (node (lf 10478020867438799912972) (lf 1116998268757737479) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5033746499) (lf 1008906383632629804) (lf 5033746499) (lf 5033746499)) (node (lf 15638225061) (lf 1117010363385987158) (lf 15638225061) (lf 15638225061)) (node (lf 3391829) (lf 5682263784414951669772) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9731907717) (lf 100065758871563) (lf 8191246162823429537812) (lf 9731907717)) (node (lf 15637815461) (lf 9329049706) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 954862083089530932) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 137998775877654) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 94567328596012) (lf 972881979022753824) (lf 1204243)) (node (lf 16040452263) (lf 7896161310237346398232) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 117659958902870) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1941725) (lf 1130507971483648042) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 126456052146278) (lf 8560289153779092930622) (lf 13745439023113)) (node (lf 34638576050203) (lf 85769020981276) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 8486511185782886891584) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7969660047360073564168) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1117004866834595916) (lf 6375596055) (lf 6375596055)) (node (lf 5704818693) (lf 864785692495446060) (lf 5704818693) (lf 5704818693)) (node (lf 108203214782563847118798918) (lf 1117015860944126048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 7010528436916257636364) (lf 1204357)) (node (lf 12013838499) (lf 1035945568885194759) (lf 12013838499) (lf 12013838499)) (node (lf 4765294601) (lf 1035922479141044268) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266164902) (lf 1130485978969063432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 1035911484024225803) (lf 7305649325995941199894) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 7895981166252251250712) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 1035926877456089140) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1130512368456482842) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 864790093830291508) (lf 7305766428382346068006) (lf 46731190542357)) (node (lf 1466419) (lf 9150620972045170425880) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1035933474257109050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 1130514569895690302) (lf 3449251) (lf 3449251))) (node (node (lf 84122707067016) (lf 7114014727) (lf 8781695123058330501190) (lf 84122707067016)) (node (lf 4362592303) (lf 85769021243420) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1117004865827848268) (lf 6376054815) (lf 6376054815)) (node (lf 3309881) (lf 8781397851398063046664) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8560226075896518934540) (lf 1409359877)) (node (lf 1417381) (lf 9329000538) (lf 1417381) (lf 1417381)) (node (lf 7047159817) (lf 963870387895713844) (lf 7047159817) (lf 7047159817)) (node (lf 13355938164705535475786) (lf 1130485979237498892) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385055) (lf 100066028249116) (lf 8191327228716233981974) (lf 385055)) (node (lf 97318390292621) (lf 100065759150104) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329734800) (lf 918839889314283584) (lf 123159329734800) (lf 123159329734800)) (node (lf 958517) (lf 138002668584992) (lf 958517) (lf 958517))) (node (node (lf 117110136316053) (lf 98965107064884) (lf 8781541985277836836906) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 9150359765465805717532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882073) (lf 126451354222650) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 1130531063107223622) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 963875879145439243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575921) (lf 810742496966901804) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 116555749605460) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408201) (lf 8560181037701221892104) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 12214951943) (lf 765693303332274196) (lf 13221798021)) (node (lf 12282355879) (lf 1117015862219309152) (lf 12282355879) (lf 12282355879)) (node (lf 112163810721930) (lf 7896071253637961613364) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929895) (lf 137998641659924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 85771235967004) (lf 8560181047596826542106) (lf 3288473609)) (node (lf 7449468971) (lf 7896071238244798824472) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 1117004869988712524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147481) (lf 1130496976098770982) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256777031044682629126) (lf 116560447463508) (lf 7969885257028256448574) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 954863187030343708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043033) (lf 9150539929242110165056) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244321) (lf 5534653800828964536328) (lf 3244321) (lf 3244321))) (node (node (lf 120956816408724) (lf 963882476215304203) (lf 120956816408724) (lf 120956816408724)) (node (lf 13624713411) (lf 1116992774689718316) (lf 13624713411) (lf 13624713411)) (node (lf 129757943185572) (lf 123152819290202) (lf 129757943185572) (lf 129757943185572)) (node (lf 3539285) (lf 6272559594774731063308) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 864774695634010123) (lf 8560226080294565445652) (lf 1138699)) (node (lf 127555161342116) (lf 136347495825415) (lf 127555161342116) (lf 127555161342116)) (node (lf 130305886871693) (lf 954862084565925940) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1130500273559961622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 954857688062918700) (lf 1044943972181000224) (lf 5570224147)) (node (lf 62125695688749) (lf 954846691403137048) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 12214681690) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 1130517867088445482) (lf 7986733119) (lf 7986733119))) (node (node (lf 48930482233367) (lf 12214730763) (lf 7969885260326791331908) (lf 48930482233367)) (node (lf 11584834534455803985946) (lf 7822284264148849655836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287405265141786) (lf 1035933474928508992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 963886877818667092) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 864785693971841068) (lf 14295867589) (lf 14295867589)) (node (lf 128108608643239) (lf 1117019159479058534) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 693631310576697356) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7969687071156861091852) (lf 155653)) (node (lf 87046201075363972919820304) (lf 116555346771979) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 918828889500385324) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 137999716098084) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 954846693215076376) (lf 693636808134836246) (lf 1155211)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 963869283418030132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 1130522263792844822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 94565516541963) (lf 1044953867785797664) (lf 12013707411)) (node (lf 11216124835161333678124) (lf 9150548914451132366872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511405016791359471638) (lf 123157517041760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014103650366) (lf 1130507971886301232) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214797333) (lf 112155286781963) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 4094124061) (lf 864776897878818844) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 954875278302806092) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 8559964864919107715080) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3359091) (lf 7010555458514021908492) (lf 1335431)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 5973270537) (lf 1008900882047959084) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 1130496974085505032) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 83570400100363) (lf 8781505945485701529622) (lf 112711552966797)) (node (lf 26941055131661) (lf 9150359763266782461976) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1116991671688364084) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 954862086377865268) (lf 8191246172719034187814) (lf 86321931657363)) (node (lf 12148170915) (lf 819749700650762268) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 963882476215304250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 1071961172771455038) (lf 3211529) (lf 3211529))) (node (node (lf 118757524668552) (lf 7516667915) (lf 8781623070961850581072) (lf 118757524668552)) (node (lf 105565935550638) (lf 1035913683316555804) (lf 105565935550638) (lf 105565935550638)) (node (lf 15034212566) (lf 963886876006727764) (lf 15034212566) (lf 15034212566)) (node (lf 3522875) (lf 8191210127429340741640) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 6272568606372032331796) (lf 4630618117)) (node (lf 12148121765) (lf 136348770959450) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 100067638640692) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 1130496974353940492) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 954848891969896476) (lf 936833390257373210) (lf 1187975)) (node (lf 1062946280693907620) (lf 100065759412248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1035933479626129472) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 138004279394336) (lf 974951) (lf 974951))) (node (node (lf 6641530511650192507012) (lf 1116991672695062580) (lf 7969849220534656024624) (lf 6641530511650192507012)) (node (lf 12148048020) (lf 7822230220953321111580) (lf 12148048020) (lf 12148048020)) (node (lf 5973385241) (lf 7896125303430559924288) (lf 5973385241) (lf 5973385241)) (node (lf 3227927) (lf 1130525565817438282) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 1008911876090232843) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 9150395803058917769260) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 1117010363385856086) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 8781587002582412951560) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 702645114081869848) (lf 1071938082556870676) (lf 581639)) (node (lf 11879637157) (lf 126453166243942) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 864790092018352180) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1130507970007253012) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 8191327230915257237530) (lf 9731940489)) (node (lf 11879702695) (lf 864774698855563288) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 116560447225940) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712122584) (lf 1130514568285077542) (lf 16712122584) (lf 16712122584))) (node (node (lf 819738705199775878) (lf 12214550539) (lf 8781560010671462629438) (lf 819738705199775878)) (node (lf 8120606745) (lf 100066027978780) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454570708) (lf 963875880890449984) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309861) (lf 8559919828922833928200) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 1035940073810214988) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1008900880973905964) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7517061210) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 7453151215494289850380) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 855760899175350284) (lf 548875)) (node (lf 2617548835) (lf 1117009263874179083) (lf 2617548835) (lf 2617548835)) (node (lf 117661100425350) (lf 954857686116761644) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805726941351) (lf 138001460928574) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 83568923705355) (lf 882787994900365334) (lf 1155085)) (node (lf 32438747488291) (lf 8264843990133075312664) (lf 32438747488291) (lf 32438747488291)) (node (lf 8707854109071898083468) (lf 98963160776756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488242360368) (lf 1130493676758532122) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 100067638829108) (lf 8781505953182282924068) (lf 14161207443)) (node (lf 11879702701) (lf 83570400641048) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 1117019163639873638) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 1130517867491098672) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233353) (lf 9060433978) (lf 8191291226307494019142) (lf 48930482233353)) (node (lf 4094074925) (lf 9150503880653881835548) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 1008918473160212556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 891787497707929608) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7969876222341210996748) (lf 1597579)) (node (lf 1315075282931302404) (lf 123151745499147) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436383241) (lf 9150620983040286703660) (lf 5436383241) (lf 5436383241)) (node (lf 16712016103) (lf 1130514566271811592) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980976582794) (lf 774704900767711243) (lf 7674737329858134196246) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 7822230218754297856024) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 117659958689850) (lf 7583965261) (lf 7583965261)) (node (lf 2056371) (lf 137999849668640) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 98965106933812) (lf 8560226090190170095654) (lf 117108525670547)) (node (lf 819754100241744018) (lf 7822194192156302082076) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882133) (lf 1117010363385823290) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 1130522266879852612) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 136348770959418) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819284142) (lf 1116978477548830748) (lf 12819284142) (lf 12819284142)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 693635708623208468) (lf 11074084997)) (node (lf 1324083581831888902) (lf 123152416636939) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979607107) (lf 1008905279020417076) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194637) (lf 1130514566540247052) (lf 7584194637) (lf 7584194637))) (node (node (lf 95667176423558) (lf 963856087935844363) (lf 7010510430214329516058) (lf 95667176423558)) (node (lf 1433647) (lf 100065759592472) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 954875283403079756) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 1130500274499485732) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230220957683957892) (lf 12214288395) (lf 7969930285327948841008) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8486313007608072929308) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 918839884616663104) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244315) (lf 1071971068376105040) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799962132) (lf 105560230330375) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 954863188104085548) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1035945569153761366) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 8560289124092278980616) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 810731505138958360) (lf 7674728321559367811092) (lf 1630343)) (node (lf 15637815463) (lf 1117019160754192486) (lf 15637815463) (lf 15637815463)) (node (lf 12249124497688531386380) (lf 918833287546896436) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 110620845065368920025317422) (lf 1130525562193559572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940553) (lf 100067101958188) (lf 999895880608120864) (lf 14026940553)) (node (lf 12819226795) (lf 8265060162915189489688) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217428) (lf 1008923976489762902) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 208914994790460) (lf 1130531060959739942) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 963870385950048390) (lf 123157517262944) (lf 8781587032269226901566) (lf 963870385950048390)) (node (lf 34638710399003) (lf 918820090991296540) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454554264) (lf 105560230543424) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 7231790284410349322248) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 112159246647372) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1116987273641410604) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 1035951067114553440) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490139) (lf 8559955859918876213260) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 7010501415318493364236) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 1008923973335646294) (lf 6644129827) (lf 6644129827)) (node (lf 5436399685) (lf 8265105209906579554348) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266394278) (lf 138004682154094) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 1008889885857349643) (lf 999881586956828694) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 7084324427007554584600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1008905279691817012) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 1130500273828397082) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 98965375107124) (lf 8781695104366632828964) (lf 1220629)) (node (lf 106114751766673) (lf 1008889886931681304) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 918839882200645690) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 1130534360165761072) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507029) (lf 123154631229498) (lf 8781623065464292442182) (lf 119307280507029)) (node (lf 35738356244527) (lf 963856089681149980) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087639) (lf 1035940071998275660) (lf 6376087639) (lf 6376087639)) (node (lf 3211577) (lf 1044909887320227848) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8191264172823892541452) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 7114276871) (lf 11611185315) (lf 11611185315)) (node (lf 7047159889) (lf 864791196093382708) (lf 7047159889) (lf 7047159889)) (node (lf 61030076801099) (lf 1130531058946473992) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385041) (lf 810733704162213916) (lf 7969930271034297679894) (lf 385041)) (node (lf 90673421238057828838834188) (lf 810731502924365848) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965201) (lf 12214681658) (lf 7583965201) (lf 7583965201)) (node (lf 1126035161941164210) (lf 138001863180320) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525703317) (lf 1035926879402246196) (lf 7674701312056231444522) (lf 117108525703317)) (node (lf 4094074917) (lf 8486276978811053899804) (lf 4094074917) (lf 4094074917)) (node (lf 53332287348761) (lf 7516930106) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 1130517868967493702) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 954868679756480523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 7527082324569524437036) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457250336) (lf 1035944469642133588) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 7674737322161552801800) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 7674539170375017906196) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1117015860944044039) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1116991671687921716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941677) (lf 1130534357749841932) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 1035913683047514123) (lf 8781415875692177211418) (lf 3288473613)) (node (lf 7449485359) (lf 1116976278525132824) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 1035940076695896140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 1130525563267301412) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 105565330604043) (lf 7305793463174249873470) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 100066027585564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441764505) (lf 8486457142587358347328) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490077) (lf 1071984262515638376) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1116998268757737483) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 1035927981396901932) (lf 5570650179) (lf 5570650179)) (node (lf 15906709701) (lf 1117010363386036310) (lf 15906709701) (lf 15906709701)) (node (lf 3424597) (lf 666609712812425228) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10268778629) (lf 100065759813656) (lf 8560181044298291658772) (lf 10268778629)) (node (lf 15637717129) (lf 136348502524010) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082829) (lf 8265096207105371308084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958062) (lf 1130493676490096662) (lf 1958062) (lf 1958062))) (node (node (lf 1543675923) (lf 864785690750451719) (lf 999903577189629984) (lf 1543675923)) (node (lf 16040583343) (lf 954846689926742040) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1117010367546851414) (lf 1761367) (lf 1761367)) (node (lf 16779149532) (lf 1130511270018580522) (lf 16779149532) (lf 16779149532))) (node (node (lf 1677910037) (lf 12214681611) (lf 8781650082664010203198) (lf 1677910037)) (node (lf 32439015923739) (lf 85769423634460) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 1008911877164236864) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 675614713043927048) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1117004867103031372) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8265006130714777223212) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1117015860944175200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 7453160222693544607756) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 7305676342096147333132) (lf 1335429)) (node (lf 15235063971) (lf 1035945568885194763) (lf 15235063971) (lf 15235063971)) (node (lf 5973352519) (lf 94565114265644) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 1130488177992351752) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 1035911486507892760) (lf 7305658333195195957270) (lf 112710479126669)) (node (lf 95668988559498) (lf 774702704831594520) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 1035926877858742324) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 918833285130780683) (lf 8191210143922015158310) (lf 46732801155093)) (node (lf 3959857203) (lf 83570400772120) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 105560230330426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 1130517868430622782) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 9060565050) (lf 7969930299621600002122) (lf 972861642219094152)) (node (lf 4228341807) (lf 8486511165991677591580) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 1117004865827897420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 7231979435594699227144) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8781587004781436207116) (lf 2483101701)) (node (lf 12148056197) (lf 7516930055) (lf 12148056197) (lf 12148056197)) (node (lf 12101532535098593296452) (lf 100067638460468) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13355938164705535475754) (lf 1130488178260787212) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647199) (lf 85771235573788) (lf 8781623039076013375510) (lf 647199)) (node (lf 95119232770189) (lf 864791194214334488) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027423888) (lf 954868686333313088) (lf 14027423888) (lf 14027423888)) (node (lf 2023543) (lf 138003205521440) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 98963160465419) (lf 7969903260431649685546) (lf 99516339626117)) (node (lf 99517816152213) (lf 819754098697338908) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 7517061178) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 1071965570817966150) (lf 3178773) (lf 3178773))) (node (node (lf 10470252682) (lf 963875882702389312) (lf 10470252682) (lf 10470252682)) (node (lf 4362575905) (lf 8264952087519248678956) (lf 4362575905) (lf 4362575905)) (node (lf 123709958095064) (lf 1117009263874359380) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 8781541966586139164680) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 123154362793995) (lf 855765297221861396) (lf 1105927)) (node (lf 15503581351) (lf 126450951569419) (lf 15503581351) (lf 15503581351)) (node (lf 13624688778) (lf 864790090541957172) (lf 13624688778) (lf 13624688778)) (node (lf 7584211051) (lf 1130493676355878932) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957257) (lf 85770967580700) (lf 7969903251635556663322) (lf 5435957257)) (node (lf 4228243495) (lf 864774697379168280) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 963886880704348244) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121032793) (lf 1130500274633703462) (lf 8121032793) (lf 8121032793))) (node (node (lf 100615582834835) (lf 116560447045643) (lf 8191246185913173721150) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 963870386285101084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930389) (lf 963875879414054976) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 7231754255613330292744) (lf 3277089) (lf 3277089))) (node (node (lf 120956816408716) (lf 112156226453515) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161584323) (lf 864785690750566444) (lf 14161584323) (lf 14161584323)) (node (lf 127558517031076) (lf 1117015860944044122) (lf 127558517031076) (lf 127558517031076)) (node (lf 3359063) (lf 6493920523659648335884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 864774700667502616) (lf 8191327227616722354196) (lf 106507)) (node (lf 1044931881714614408) (lf 136348502524016) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130306155323589) (lf 9150539922645040398388) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946225) (lf 1130507970141470742) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422773267) (lf 963864887317676076) (lf 1071965570347876384) (lf 3422773267)) (node (lf 62126769446957) (lf 9150539907251877609496) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 12214730842) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449862207) (lf 1130522265135022122) (lf 7449862207) (lf 7449862207))) (node (node (lf 1677910025) (lf 136351656763512) (lf 8560181070686570725444) (lf 1677910025)) (node (lf 11584825526706189451290) (lf 864776896402423836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305045) (lf 9150620994035402981440) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 7305586267904576503816) (lf 3506477) (lf 3506477))) (node (node (lf 53330676293657) (lf 116554273030155) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 9150449846254446313516) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 136347495825514) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 6272586616372495335436) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 8191048000041778364428) (lf 286725)) (node (lf 87046201075363972919787536) (lf 116557293158484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6912925767) (lf 9150503889449974857772) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 137999850315814) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 963853892201398296) (lf 6272586621870053474326) (lf 1269899)) (node (lf 32438747504683) (lf 819740904289173528) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707800064226900869260) (lf 963869283820683316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 1130525562327777302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 94567329038380) (lf 1071975465952673824) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1008889885857890328) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215052822) (lf 1117015865104990304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 1130511270421233712) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 116557292929082) (lf 8560262135479863541828) (lf 1677893641)) (node (lf 4362575925) (lf 9150449837458353291292) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 8265105227498765598796) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 693629111553441800) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3391859) (lf 7453340366678639755276) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1117010363385823243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047012361) (lf 9150593961442522431532) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 1130500272620437512) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 1116976279532273688) (lf 7305793441184017317910) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 819754098428903448) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 105565330604090) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 1130531060154433562) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 963869285364187188) (lf 8560181054193896308774) (lf 99516071190675)) (node (lf 12148170899) (lf 774704901707366428) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 112156226453562) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 1130534361105285182) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 9329049658) (lf 8781650092559614853200) (lf 1269787)) (node (lf 12886466742) (lf 1035913683719208988) (lf 12886466742) (lf 12886466742)) (node (lf 1827030) (lf 9150548947436481200212) (lf 1827030) (lf 1827030)) (node (lf 3244351) (lf 8560145008904202862600) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 7674521155976508391444) (lf 2483200005)) (node (lf 11611185285) (lf 1035951068658057312) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1116992775226589236) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194667) (lf 1130500272888872972) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433745) (lf 954848888546885643) (lf 972862187813208090) (lf 1433745)) (node (lf 1062946280693907596) (lf 1008906382290452504) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 105565330948160) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 138004682096672) (lf 974935) (lf 974935))) (node (node (lf 7822122132367603810436) (lf 1116991671687872523) (lf 8191210149419573297200) (lf 7822122132367603810436)) (node (lf 105015642841255) (lf 7896017197248293535772) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 918839883140268096) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581246) (lf 100067101327404) (lf 1581246) (lf 1581246)) (node (lf 7181492323) (lf 8486511197877514797142) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 8191327221019652587528) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 774702707851493400) (lf 8781388850795878055956) (lf 1122439)) (node (lf 11208532105) (lf 1117019159478976519) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 9150449850652492824628) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1130512368053829652) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 810742494416699399) (lf 8781650062872800903194) (lf 11879456909)) (node (lf 12819243183) (lf 9150449835259330035736) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 116560447275092) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708339416) (lf 1130517866820010022) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 963853893275631750) (lf 12214952026) (lf 7969930293024530235454) (lf 963853893275631750)) (node (lf 8120705049) (lf 100066028027932) (lf 8120705049) (lf 8120705049)) (node (lf 1008925627905638552) (lf 9150548936441364922432) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162407) (lf 5534689829625983565832) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 112159246598220) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1035922479140782124) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 136347495776346) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 7674512144379207122956) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 909804095509102604) (lf 286739)) (node (lf 2885984291) (lf 1117009265149542484) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 954857686519414828) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143297191) (lf 138001997799494) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 24740152582149) (lf 83572212580376) (lf 891795194289324054) (lf 24740152582149)) (node (lf 90067113590792198824411146) (lf 9150287705672744402968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 98963563429940) (lf 5436465227) (lf 5436465227)) (node (lf 13577312604388730732592) (lf 1130494776270176282) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 100067638149131) (lf 8781541981979301953572) (lf 12013756563)) (node (lf 12953460911) (lf 1116976278525394968) (lf 12953460911) (lf 12953460911)) (node (lf 135804250415303) (lf 12214730858) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 1130522265537675312) (lf 3227907) (lf 3227907))) (node (node (lf 5972959257) (lf 6040272907) (lf 8560226107782356140102) (lf 5972959257)) (node (lf 4094074909) (lf 8265096193911231774748) (lf 4094074909) (lf 4094074909)) (node (lf 6510338139) (lf 112157702963276) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 936823494652723208) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3375481) (lf 7453376395475658784780) (lf 1335443)) (node (lf 1315079681447600132) (lf 123154631229530) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7047159877) (lf 94565517049900) (lf 7047159877) (lf 7047159877)) (node (lf 2040041) (lf 1130517864806744072) (lf 2040041) (lf 2040041))) (node (node (lf 7527046286980775231620) (lf 774704907143184412) (lf 8191246163922941165590) (lf 7527046286980775231620)) (node (lf 33538393350157) (lf 7896017195049270280216) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 12214550586) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 138000118136864) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 98962086723595) (lf 8191327237512327004198) (lf 117110136283283)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 123151745499194) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 1130525565414785092) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 918839882200645643) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 819754099771080748) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 1008922871877861460) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 7674728314962298044424) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 6272586620770541846548) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 123154631311456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1035926877187293236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 936825696159399948) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 85767946993675) (lf 7453250302382673575962) (lf 1187857)) (node (lf 3288719403) (lf 1116992773347541016) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 963882482657837132) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 1130507971080994852) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957885309060) (lf 12214951994) (lf 8781587024572645507120) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 810733701947621404) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 9150503900445091135552) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 1130534362313244752) (lf 3375389) (lf 3375389))) (node (node (lf 10478020867438799962124) (lf 105560230330379) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 963870387358842924) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1035945569556414550) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 8781695088973470040072) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 100065758871559) (lf 7674737328758622568468) (lf 1122313)) (node (lf 15637733513) (lf 7517061127) (lf 15637733513) (lf 15637733513)) (node (lf 12249124496039062568972) (lf 9150503893848021368884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958118) (lf 1130534358286712852) (lf 1958118) (lf 1958118))) (node (node (lf 14027202705) (lf 100067101212683) (lf 891817184522125344) (lf 14027202705)) (node (lf 16040452267) (lf 918817894384107544) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 1035945574254035030) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056429) (lf 1130534359494672422) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 126456052113510) (lf 8191327250706466537534) (lf 1253401)) (node (lf 33539064422427) (lf 85767947239452) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 105560633196608) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7305577260705321746440) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 112157702848523) (lf 6375596059) (lf 6375596059)) (node (lf 5704818755) (lf 7527136367765052981292) (lf 5704818755) (lf 5704818755)) (node (lf 65428391780391) (lf 9150621011627589025888) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539291) (lf 8781316788803793485836) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 7674584201973245181964) (lf 1106053)) (node (lf 11208532131) (lf 1008923970718318603) (lf 11208532131) (lf 11208532131)) (node (lf 5973270597) (lf 963864885371519020) (lf 5973270597) (lf 5973270597)) (node (lf 8781695141208057757862) (lf 1130480481410842632) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 80999653353768227677749252) (lf 1008889888743620632) (lf 1044917583901622294) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 7527046284777389129752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1008905280094470196) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130507970409906202) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 864790093561856052) (lf 7305676356389798494246) (lf 46732801122323)) (node (lf 12953460881) (lf 9150593950447406153752) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 963875879145439290) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 1130511271360757822) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 126452897726522) (lf 8560289158177139441734) (lf 119307280507017)) (node (lf 35738356244511) (lf 1008892084881145884) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376087631) (lf 9150621000632472748108) (lf 6376087631) (lf 6376087631)) (node (lf 3227961) (lf 7305658325498614562824) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3473785) (lf 8781559983183671934988) (lf 1089541)) (node (lf 12148056227) (lf 9060565082) (lf 12148056227) (lf 12148056227)) (node (lf 5973352457) (lf 918834391621926964) (lf 5973352457) (lf 5973352457)) (node (lf 61030076604459) (lf 1130534357481406472) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 100066028216348) (lf 8560226081394077073430) (lf 647185)) (node (lf 90673421238059478307602444) (lf 810731503327019032) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 12214730810) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 138001997414432) (lf 991349) (lf 991349))) (node (node (lf 99516071190661) (lf 1035926877187244043) (lf 8560145027595900534826) (lf 99516071190661)) (node (lf 4094074901) (lf 774704904928591900) (lf 4094074901) (lf 4094074901)) (node (lf 8120901719) (lf 123152819290170) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 1130522267014070342) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 954868683447631936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 7822230229749414133804) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401054597152) (lf 1035944470044786772) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293511) (lf 7969885227341442498568) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 7969687075554907602964) (lf 11074183301)) (node (lf 11745419427) (lf 1117015861950873696) (lf 11745419427) (lf 11745419427)) (node (lf 112163810721930) (lf 7527136372163099492404) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130485979774369812) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1035913685531148316) (lf 7305766421785276301338) (lf 5435957261)) (node (lf 3154468903) (lf 7527136356769936703512) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 112162400714828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1117028512710705334) (lf 1130531060825522212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777027746147745798) (lf 105565331218496) (lf 7674728344649111994430) (lf 10256777027746147745798)) (node (lf 1107989974220161190) (lf 864791194482769948) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 954868681233039424) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522845) (lf 1130534363923857512) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 1116998270033264704) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644392003) (lf 100067101720620) (lf 6644392003) (lf 6644392003)) (node (lf 15637979301) (lf 1035951066443415642) (lf 15637979301) (lf 15637979301)) (node (lf 3473749) (lf 6051198665889813790732) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10268844169) (lf 83566776221707) (lf 7674755343157132083220) (lf 10268844169)) (node (lf 15637815433) (lf 136347495776267) (lf 15637815433) (lf 15637815433)) (node (lf 121509793849541) (lf 8486457135990288580660) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902830) (lf 1130494776001740822) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812111379) (lf 864785690750451723) (lf 1071961172301299744) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 123157516910682) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864223) (lf 1130512369530224682) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143619768329) (lf 12214952042) (lf 8781695118660283990078) (lf 18143619768329)) (node (lf 11584834534455804051498) (lf 1116978477548388380) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558297154224209946) (lf 9150593972437638709312) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 6124994647185017716744) (lf 3260715) (lf 3260715))) (node (node (lf 35736342732825) (lf 963886877550231636) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758931139) (lf 8486367059599694495788) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118569510) (lf 126451354255462) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408225) (lf 7674521151578461880332) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7453250294686092181516) (lf 1597573)) (node (lf 11476983971) (lf 1035945571368353878) (lf 11476983971) (lf 11476983971)) (node (lf 7047094343) (lf 94565516918828) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 137997836353544) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 83569997447179) (lf 7674593214670058078230) (lf 112711552868493)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9150620987438333214772) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 1130517866014703642) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190509573) (lf 918833289358835764) (lf 8560145025396877279270) (lf 46731190509573)) (node (lf 3959840803) (lf 1116976278525526040) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571222) (lf 105560632983610) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1130522266477199422) (lf 3514795) (lf 3514795))) (node (node (lf 118757524684948) (lf 7114014731) (lf 8560226109981379395658) (lf 118757524684948)) (node (lf 4228341791) (lf 1008892085552283676) (lf 4228341791) (lf 4228341791)) (node (lf 15034212566) (lf 963886874530332756) (lf 15034212566) (lf 15034212566)) (node (lf 3391803) (lf 7305766411889671651336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 8191327223218675843084) (lf 4630585349)) (node (lf 1482917) (lf 7516930059) (lf 1482917) (lf 1482917)) (node (lf 12101532535097922191368) (lf 1008906384169500724) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13355938164705535279146) (lf 137998104789004) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647215) (lf 864776894657298439) (lf 765696601867157530) (lf 647215)) (node (lf 97318390243469) (lf 918834389742878744) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097808) (lf 963875885588070464) (lf 15034097808) (lf 15034097808)) (node (lf 991351) (lf 122053643190304) (lf 991351) (lf 991351))) (node (node (lf 117108525670533) (lf 98965375500340) (lf 8191264189316566958122) (lf 117108525670533)) (node (lf 12148162724) (lf 810733698726395932) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769429) (lf 136347495776314) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 1130534361642156102) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 105559156588555) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362477601) (lf 8486313016404165951532) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095056) (lf 1117009263874408532) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490121) (lf 7674755336560062316552) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 126452897726475) (lf 909808493555613716) (lf 73735)) (node (lf 15503646887) (lf 126453166194790) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1130494775867523092) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 85769423388683) (lf 8191264180520473935898) (lf 3288604689)) (node (lf 7449468967) (lf 8265006119719660945432) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 116560447094868) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164312) (lf 1130507971215212582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118207768879251) (lf 116560447496276) (lf 8560181067388035842110) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 100066027847708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 8265105220901695832128) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293473) (lf 7453115184498247565320) (lf 3293473) (lf 3293473))) (node (node (lf 990878240020267148) (lf 1008918473160097803) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 918828887084318764) (lf 15235326147) (lf 15235326147)) (node (lf 129757540286628) (lf 126450951569498) (lf 129757540286628) (lf 129757540286628)) (node (lf 3408215) (lf 7010429357724455305228) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 918817891967762443) (lf 8560262109091584475156) (lf 221195)) (node (lf 127554490237064) (lf 136347495825419) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724033677) (lf 963869282344288308) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1130512368188047382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570256915) (lf 963864884028997643) (lf 972891874627551264) (lf 5570256915)) (node (lf 62125695672337) (lf 963853889181499416) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 136351656640602) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 1130525563669954602) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945346057) (lf 136351656640523) (lf 7969903274725300846660) (lf 48929945346057)) (node (lf 4362575931) (lf 8265006121918684200988) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 105560633327680) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7674521149379438624776) (lf 3522861) (lf 3522861))) (node (node (lf 87045020344130017658339344) (lf 1008922873824018516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931077) (lf 7822338316140471222316) (lf 13758931077) (lf 13758931077)) (node (lf 131407277777063) (lf 137998105485324) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 7010456379322219577356) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155659) (lf 3441003) (lf 8781343810401557757964) (lf 155659)) (node (lf 87046201075363972785569808) (lf 116555749425163) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821735768159698950) (lf 7896161321232462676012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 138000118751274) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 963853888912556043) (lf 8781343815899115896854) (lf 1400971)) (node (lf 58827026571307) (lf 7084252369413516525592) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 9150548929844295155764) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1130534358420930582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 7010555471708161441828) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 1035911484024766488) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441748119) (lf 126456051875942) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 1130512369932877872) (lf 3187075) (lf 3187075))) (node (node (lf 5972893717) (lf 116553870163979) (lf 8781560015069509140550) (lf 5972893717)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 963882477960216652) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309873) (lf 855758700152094728) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3473779) (lf 7674701295563557027852) (lf 1204363)) (node (lf 1351717) (lf 1117010364661170262) (lf 1351717) (lf 1351717)) (node (lf 5973352517) (lf 1035922479409578028) (lf 5973352517) (lf 5973352517)) (node (lf 16712016103) (lf 1130507969201946632) (lf 16712016103) (lf 16712016103))) (node (node (lf 7526974222789667537028) (lf 1116976278524854283) (lf 7453367393773962166294) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 810731499703140376) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 112162400469050) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 963869282075574283) (lf 8781559997477323096102) (lf 117108257235091)) (node (lf 12282388643) (lf 7084324429206577840156) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 112157300195386) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 1130512371275055172) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 136348502523962) (lf 8781695132953935151192) (lf 32437673631771)) (node (lf 12886466734) (lf 9150620974244193681436) (lf 12886466734) (lf 12886466734)) (node (lf 1843297) (lf 1035944469373599828) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 8781505937789120135176) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 7969669061156398088212) (lf 9463472261)) (node (lf 12148056197) (lf 1035951066443415563) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 864790088797077556) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 1130507969470382092) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433739) (lf 954848892238331932) (lf 999883785980084250) (lf 1433739)) (node (lf 1062944631225090188) (lf 1035927980054724632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 105565330997312) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309074) (lf 1116991672963498036) (lf 8560181059691454447664) (lf 7822230220957885309074)) (node (lf 105015642841239) (lf 810733700873879580) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 8265060184905422045248) (lf 8120967257) (lf 8120967257)) (node (lf 3293463) (lf 1130525566220091472) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 864791195556511788) (lf 12953567408) (lf 12953567408)) (node (lf 1892579) (lf 1008923971792142422) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 8560262102494514708488) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 774702701744422923) (lf 7305793440084505690132) (lf 1237127)) (node (lf 15637733541) (lf 1117019160485757030) (lf 15637733541) (lf 15637733541)) (node (lf 44535388872717) (lf 918833286070501428) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 1130514567077117972) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 891809487940616224) (lf 14026940557)) (node (lf 16040468655) (lf 7896125281440327368728) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1117009268035223636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712007896) (lf 1130522264866586662) (lf 16712007896) (lf 16712007896))) (node (node (lf 7896026202252887867526) (lf 123157517230176) (lf 8191291221909447508030) (lf 7896026202252887867526)) (node (lf 171528109326360) (lf 1116992773615976476) (lf 171528109326360) (lf 171528109326360)) (node (lf 1117012018962530456) (lf 1008911876090445888) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211559) (lf 666607513789169672) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 112157300195339) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 94565114003500) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 136347495825498) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 7969660049559096819724) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 936825693675978764) (lf 548883)) (node (lf 2886000675) (lf 117656804606038) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121478) (lf 9150539918246993887276) (lf 126458200121478) (lf 126458200121478)) (node (lf 135805189808295) (lf 138002266234954) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 24740957921293) (lf 1008889885857349639) (lf 936831191234117654) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 6641602569237720039448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1116991671688183860) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 765696606900404250) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 100067638861876) (lf 8781587017975575740452) (lf 14161240211)) (node (lf 12953460909) (lf 8486511163792654336024) (lf 12953460909) (lf 12953460909)) (node (lf 119311441649815) (lf 136351656640618) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 1130525564072607792) (lf 3252619) (lf 3252619))) (node (node (lf 5972893705) (lf 9328869434) (lf 8191327255104513048646) (lf 5972893705)) (node (lf 4094009373) (lf 9150539909450900865052) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 1008918473831350348) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522869) (lf 972852292208558088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3408249) (lf 7969885229540465754124) (lf 1597587)) (node (lf 11611185315) (lf 126450683035659) (lf 11611185315) (lf 11611185315)) (node (lf 5973254153) (lf 1116987273641803820) (lf 5973254153) (lf 5973254153)) (node (lf 61030211084363) (lf 1130522262853320712) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 139275) (lf 810733703893778460) (lf 8560181045397803286550) (lf 139275)) (node (lf 90673421238059478307651620) (lf 8264952076524132401176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7584096337) (lf 123157516910650) (lf 7584096337) (lf 7584096337)) (node (lf 1859763) (lf 138000520839200) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 98965375369268) (lf 8560289140584953397286) (lf 86321931657349)) (node (lf 3557187621) (lf 774704903854850076) (lf 3557187621) (lf 3557187621)) (node (lf 6510288983) (lf 126450683035706) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1130534361507938372) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 918839886428602432) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592317) (lf 810742494819418156) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457315920) (lf 1008922872280514644) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 7010456383720266088468) (lf 10000375941)) (node (lf 1324114368157466630) (lf 123154362925152) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 98963160514612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1130517865075179532) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 85771235835932) (lf 7969759136447480545306) (lf 1140957193)) (node (lf 3288719399) (lf 864774695634288664) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 112162400583756) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1130512369127571492) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 105565330604039) (lf 8560262124484747264048) (lf 1237015)) (node (lf 135802505322647) (lf 810733702350274588) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 7896161332227578953792) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 1130534362850115672) (lf 3440925) (lf 3440925))) (node (node (lf 10478020865789331144716) (lf 105560632983563) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033730115) (lf 100067101589548) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 9150621006130030886998) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 5534689831825006821388) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 100065759780888) (lf 7969885233938512265236) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 7517061131) (lf 11879620745) (lf 11879620745)) (node (lf 12249124497688531337228) (lf 7896161325630509187124) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040902830) (lf 1130488178931875862) (lf 16040902830) (lf 16040902830))) (node (node (lf 936845489248239752) (lf 100067101990956) (lf 936853181466918944) (lf 936845489248239752)) (node (lf 12819226791) (lf 9150503878454858579992) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 117659958853718) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056413) (lf 1130500274902138922) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768341) (lf 126456051843083) (lf 8781623061066245931070) (lf 18143619768341)) (node (lf 34638576115739) (lf 1008892084880883740) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 1116998268757950528) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7674512142180183867400) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 112159515082828) (lf 4228112407) (lf 4228112407)) (node (lf 5704884293) (lf 7822284272944942678060) (lf 5704884293) (lf 5704884293)) (node (lf 61029808136231) (lf 123152819372128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 6272568601973985820684) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7453232280287582666764) (lf 1138821)) (node (lf 11476967587) (lf 1008923973604081750) (lf 11476967587) (lf 11476967587)) (node (lf 7047012421) (lf 9150548925446248644652) (lf 7047012421) (lf 7047012421)) (node (lf 9076843046387410583718) (lf 1130484879457419272) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 1035911486239457304) (lf 1071939182068498454) (lf 81000833945388945089052676)) (node (lf 95669055742090) (lf 7822194189957278826520) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 9150593965840568942644) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130511268944838682) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 864790088797028363) (lf 8781415882289246978086) (lf 29139004497941)) (node (lf 864788446912544912) (lf 1035911484695953432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 105559156588602) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 126450682773515) (lf 8781650087062056714310) (lf 119307280490633)) (node (lf 4362592315) (lf 1035913683048022044) (lf 4362592315) (lf 4362592315)) (node (lf 6376054863) (lf 112157703094348) (lf 6376054863) (lf 6376054863)) (node (lf 3277113) (lf 8560036922513145774088) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3506553) (lf 7969930265536739541004) (lf 872488965)) (node (lf 12148121765) (lf 7114276875) (lf 12148121765) (lf 12148121765)) (node (lf 7047094281) (lf 954863188640956468) (lf 7047094281) (lf 7047094281)) (node (lf 58830516477995) (lf 1130484879725854732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647179) (lf 100066027339787) (lf 8781587010278994346006) (lf 647179)) (node (lf 97318390292645) (lf 9150395792063801491480) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097868) (lf 136351656640570) (lf 15034097868) (lf 15034097868)) (node (lf 958549) (lf 138002265882656) (lf 958549) (lf 958549))) (node (node (lf 117108257235077) (lf 1035926879670681652) (lf 8781505956480817807402) (lf 117108257235077)) (node (lf 3557072917) (lf 774704905331245084) (lf 3557072917) (lf 3557072917)) (node (lf 5973401625) (lf 126450951569466) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 1130525565549002822) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 963875882433953856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 7896017206044386557996) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 9150621005030519259220) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342663) (lf 8191246156226359771144) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8781343814799604269076) (lf 13221666949)) (node (lf 12282290339) (lf 1117015860944044043) (lf 12282290339) (lf 12282290339)) (node (lf 13691871370) (lf 7822284277342989189172) (lf 13691871370) (lf 13691871370)) (node (lf 1957999) (lf 1130488178797658132) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 85769020735499) (lf 8781505947684724785178) (lf 2214731785)) (node (lf 4228243499) (lf 7822284261949826400280) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 112162400763980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044749778950) (lf 112162400985164) (lf 7674737351848366751806) (lf 10256777031044749778950)) (node (lf 1107989974220161174) (lf 918834390011314204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509721) (lf 954868681635692608) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178785) (lf 5460866824533992112136) (lf 3178785) (lf 3178785))) (node (node (lf 86321998758028) (lf 954875280248963148) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 100067101769772) (lf 13356277955) (lf 13356277955)) (node (lf 129757943185604) (lf 123152416637018) (lf 129757943185604) (lf 129757943185604)) (node (lf 3490133) (lf 6124985642184786214924) (lf 3490133) (lf 3490133)))) (node (node (node (lf 684626317392527492) (lf 83572212318232) (lf 7969930269934786052116) (lf 684626317392527492)) (node (lf 96768164659336) (lf 136348770959466) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 954862084163272756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902830) (lf 1130496975025029142) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812127763) (lf 918828887084204043) (lf 936857579513495584) (lf 1812127763)) (node (lf 1450033) (lf 954846691000483864) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 126456051843162) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864191) (lf 1130514568553513002) (lf 7986864191) (lf 7986864191))) (node (node (lf 2214797335) (lf 12214919280) (lf 7674737355146901635140) (lf 2214797335)) (node (lf 11584834534455804051482) (lf 7527136358968959959068) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558295504352788506) (lf 1035933474525855808) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391789) (lf 7010438362724686807048) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777241) (lf 963886874261880843) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295802051) (lf 864785693569187884) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643271) (lf 1117019159479009382) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 7969669056758351577100) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 8191120057635816423436) (lf 1138823)) (node (lf 12013854883) (lf 117654858416139) (lf 12013854883) (lf 12013854883)) (node (lf 5436399625) (lf 1116987273641672748) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642343) (lf 1130493675550572552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 83572212711448) (lf 7305676347593705472022) (lf 95118293049477)) (node (lf 26941055131685) (lf 774702705905336344) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 98963563561012) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130522264061280282) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 954862086109429812) (lf 8781505954281794551846) (lf 46732801187861)) (node (lf 3959840787) (lf 1116976278525575192) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 1116998268757737530) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 1130525565012131902) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 9329000506) (lf 8191327260602071187536) (lf 972861642219094152)) (node (lf 11732417495893935505438) (lf 1008892085954936860) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15034212566) (lf 8265105231896812109908) (lf 15034212566) (lf 15034212566)) (node (lf 3473723) (lf 7674701293364533772296) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 8560262104693537964044) (lf 1409392645)) (node (lf 1351813) (lf 136348502523994) (lf 1351813) (lf 1351813)) (node (lf 12101532535098593280008) (lf 1035927981933772852) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13355929156955920744490) (lf 1130493675819008012) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 855768595756744730) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 954863186761908248) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 105565330817088) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 138003608223776) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 98965107114036) (lf 8191291210914331230250) (lf 117110136348821)) (node (lf 12148162708) (lf 7084360458003596869660) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332377) (lf 136347495825466) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 1130517869235929162) (lf 3162391) (lf 3162391))) (node (node (lf 10403070090) (lf 105562445135936) (lf 10403070090) (lf 10403070090)) (node (lf 11806208975238779502624) (lf 810742498040643628) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709958062288) (lf 117654858448982) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162443) (lf 7969930263337716285448) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 702645113813434392) (lf 936830091722489876) (lf 188423)) (node (lf 127005875364007) (lf 126452897808486) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 8486367063997741006900) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 1130496974890811412) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 85771236016156) (lf 8191291202118238208026) (lf 5436088337)) (node (lf 7449600047) (lf 8486367048604578218008) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1008922876978135124) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 1130511269750145062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782161559) (lf 117659959091286) (lf 8781541996272953114686) (lf 118209782161559)) (node (lf 4362510361) (lf 1008906382558887964) (lf 4362510361) (lf 4362510361)) (node (lf 136903762026649) (lf 8486466149786613104704) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178789) (lf 7674476113383164837896) (lf 3178789) (lf 3178789))) (node (node (lf 120956816359564) (lf 1035940073541779532) (lf 120956816359564) (lf 120956816359564)) (node (lf 13624729795) (lf 963864884029112364) (lf 13624729795) (lf 13624729795)) (node (lf 129757942939812) (lf 126451354222682) (lf 129757942939812) (lf 129757942939812)) (node (lf 3424599) (lf 7231790286609372577804) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 954846692946640920) (lf 8781623037976501747732) (lf 352267)) (node (lf 127555161342088) (lf 136348770959472) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 1130514567211335702) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1035922479140667403) (lf 1044949469739221024) (lf 10134659219)) (node (lf 62126769446929) (lf 8265105198911463276568) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 1035951071812173920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 1130531061228175402) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5972893719) (lf 136351656796280) (lf 7969930296323065118788) (lf 5972893719)) (node (lf 4094124085) (lf 8486367050803601473564) (lf 4094124085) (lf 4094124085)) (node (lf 15101304989) (lf 1116998268758081600) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 7969669054559328321544) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 1008922874092453972) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295801989) (lf 8265060173910305767468) (lf 14295801989) (lf 14295801989)) (node (lf 135805324288199) (lf 137999045009434) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424615) (lf 7453178237092054122508) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p38000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c957c06111754ab61779248a4ff49fc3b252ab83d20542954d28b01954a869508ec4a54b019403b52a1a5420bbc9528eeca54f0ef418052a5a53a1c4c15d8f01041e018415e8f1301ba0b3414e83bd060247dc12552a390721d92950d29d0e260af4924529d8e264a5417283a70e260c3c94ac6ed058a0b2404382eb042e0a6a189c713018a0e9c18983c8a52320e43d85275817e1d24934c83b0e65496e3838c078eae07fa389cec5180e1c4c0e09291251e0f2475383a7018a496a603d26b1e024a34603834b1dda0b5410780611d8a49a4945807f02da060c0c681891cda3d3c71a80ff02ca142c7a89259249a4a5445dc0bf24ea1ce2389d26b1e024a34603834b1dda0b5410780611d8a49a438980c5019a0e9c1d6929c8e2749ac780871311764a34603834b1dda0b541078ec524d24a2c94a929f01960b9478948bb8dde020c04281db11b20a2445d529f80c20ef494ec24b03fa1d9441c8756a53707f494cc0bf252f49843ab5295980e3b1494586ef01a2035c7298e350106011c93380a5252707640c88076980f4a3476292690d561a7c743805f02ee0d6417783a7075a0f2460381510e7e1c1c3ab929103fa035c1348e34a52307049478ea724b607140728e52a51f02140dd525ba4b607140418e52a51b0e941d582e507914a2e355869f00ce01a41ac9252a5131c1c390806ea50f092c942c74510221daa941c15100de4a0639f927f90721c8293ec45d089949ae043926aa4f711cc22b4c0781e203dc60352798112116a93bc747041e49d612592738e2e1db2938c2ef06b149be427880590822012936c76d017e1c5c39c526b85d60a5a934c1e103c63a9c743925f810a499a38cc20f04951c4e38c83a524a2497c06382cb05de0b941758eed1e263c04030807f0e2649a475381e11d8949a60df81071d8a078c7435267820e06fa389c3ad0e263b12932c30124c702fc3bf926190721cc2389c0dd06021dfc3c287070e261cc43ad80bf24b23d442d085a70406070492d81bb1d4d497e38c83aaa4bb09c41e4525b8382070c0e28e6d1ca6013c05252598936125c92bcf3d23fa3d12929c0c90755494606283aa8e331c6454bc69f152b18b4370481b90a61c7e343871b8e36206a38cca97152a30bc1c892511c6a18743148c31185619142e286c30dfe212c428871f0e3220543ff8685083e17c2928c2751e263b141e483bd17f52a5630e8a950a4a0e448ef524d818a03a4924c3c9074d477e35e86ff2383470436e4a97a3be3d543118625152e30a28efca9718563d543108c30952f1a9c34f8a96952b1bb4353869f1e9e2a542eb8f5508423cf48f08a9784ba184a54aca95249230bc54a8c31152a307c30e83910d521a7c3228a970d0a205438f880310961c0c37f85890b261a5460b86390a3a15b40b08c07a49e3a9a54bc9071e9e106c2138f3d1e5e18a48ef4a95a49a2a547a7854d152e056c9278ea70dde1aa429a854118222f7c60381ad09d604cc5964a978a6a2a6254acf4f02be05849298f3d152a3d14044845b07b210547974a959e9e49442a68a9f088e150420a8a95152e0fe47975255847a0cf2929d24f1d4e3d3c8fe85171e8a3d442b692518a9a2a6a927c085037d49369258f4f0db63d5403486ed0d4e097413682671c6a17748ef8f4f08463cf2925c6ab0d3e0d62924c69f0dc5491e17983a6a41f151c2578625241d49162c084e8a4871544371409b8b0a026a38ec71d106d01d603a81a0a48307dc2d8523f82be0d6291ec6bf0c461b7291dc1ad039548e635e8700a46f190c379478b90821e2a91ac6c7080a13fa915c321067d16ce37585b3245620fa919c6cd0dc548c636585590dc548be09f84eaa45b16bc3e8922b90821fd2914c4c70aa6489e2c1813309d5489609c833ea447130c26a52218e9e1f4e41987d2a43f1b24370521d8fd61fec3d0521b8f9e1f8e42687e2a43313fc90bc7cf0fb721343ed478d90661e3204dc09b03b548561748294a4271bf434292119096213440a520f8dba48362d7920b906220cc3fb52098bae481e37884e8a40b1adc29484c109a5480e00c802f0801480617582948a27145c2898110a3ff0f7c22a51fd81120f7c22d51fba3f63efc20e8fb4a3f747cc7e084211f6547e618291f78eca47d641c877ea3e710cc20d8fb88bff01ac20686cf081517de4088744843710342fb85ff0d65086610c821b0d6547c6035840aa3df1b2c2cf507b85ce032a838c57d090d412683d904909f241c28f6c6c90dc947ae2be848aa3d31954379452185ce19d222ac08908a9146e29086a30a35479e715856d1c61479611e85dea3c7147428d86cf23c1476e04483d923b5478603591df87ae10328eec06501d601da8edc47108a9476619e8235848e08d401951d78b0a1bca8eac4470c8e15c437587e323a7213441e51d185da0a5a8e7c6eb0ef2207442251cd8caa472e2be86f2a3931ac4351825d06b1471e2ca857909321bf28e2c4470aed470e30691b8a38320b48dfc84d109546f68de8daf0a56371a8dec5310a7a368a8ddc4c9099600ca8b9d1730c9208f464f5173847208f45e0515b8c9a0bec346511ba2e6456c2f7911aa37308741748260a36f162c2628570a36b192c23451b38a6a151c6ae51b18a6a151c67551af85f6193415746dd8d6a1b728d6c4ab095e36428d5c4050875) (ReplayFast.packedGroup 6 0x47842078e970a1e10bc74f4303841e018498542a586261c3c31a849924be4aec0d3871705a64ab41c885ed25ba3ba497692f71dc2178c1e88eeb06060a9433d85eb060a1dfc38387bf1c1a114a2f5c0dd1d550c0e92f92bb0c6a4b7477492ed1dc217ac2f192f71dd6381431a849905a61bb4933932105420db47068be70e0e0b0c11b865d0efe313c1c283029c1b1cc43b8828f052208340d78ec7017e09cc06c8e208bdb0c4c387925f2576069c38b83910bda17bc9789319054a0a849908e0d25da38428e9c69d0dd6474c41153218e024c7e37591d310954c7679992ed1e8d4c6e72492ed1ca14c6610780610c6a4c2e16992f3851e1c2e3b9870b0ece1c62978c1a706261c3c31a92dd8ada499e32e8de29087210c375470fa4be4aec0d383130e2e0b4c9568ed91d2201842f78ef523fa4bb49338ef71dfa12640f6856d017e1ccc39a870b0e1e1f043b4824b0bde3bd48fe8ef7093200443308452a56b039c17ec0510149069e92f83130e2e0b4c95681a723fa4bb417e82ff1db23bf47488ef7093e0204933806125da4c2a6f2cde5017d499e06e8eac9da74a4c9894de58e6a1c3c3b4825085ff021c17582970536499c11782790dda09cc97982c285fb069c976925f06261c5c16992ad05fa203c31a8a6d1d1a0bfc7744a6d80fe0184107924b051e1d9c519c83b0ee50bfe18992ad0e2e069c17e880f0c6a1264141807f05a61bb4353869f03da15b45198ddd1836184c31582c3046e37946f18c8b05fe0d8493242ff9472019c06682ff1ad6032c1d08cf8901f01fc97691fd24be3a6c7718f4303da083c24f931885fb01fc97691fd24be0b4c14e829f0546203c34082fb05fa29b474d8ee31e8607b4030924b093e49b2536c4990c6a29b4769806125e228ca769c4990c6a29b403f8ed30e1e1da49258e8d0ada0f246b54ed38e6a02fc0f681e71d1129b603f8e511da63ba47a3808300a2018407380a92496117423e87671e5a1c2c1e792b4901f4bb492f82d325ba126431a866b101e1c3c3b48a6d1dd24c16030924a94db29b46f1924b25e315b474652dd80fe47f41698ee300c2492c3b4870f0e6a47f492f8e9b05a64bb47a1849f03da4c1405f41a786261c5c95686a70d3e186c0d392dd25e24c4417d8289079235da978d2f11be94b7637681a705064a54956869f0d4e186c96e8312a6334ac4982c0dd1d6d4b766138b978cb64b720d3d2ad25ee1a7c353861b24be0c4c38b82d3034e499c77a8e23093a03649828e43006e107c20c8ef91de6476c77b8e431d224aec37781db1d5a071498b8ba3088e2e5a98bc1e1038a02fc04b93158e6220e43955305a60a069c95692671c463bd4041841f08323be477980e708fa014c0545305834e4ab493392e58dda4a5611c82c2a4cf021c1758297260a4a520d3d2f3255a4bdc34f86a70c36497c189871725763b647488ef5093a499c0759293034e4b92989c083008e02920d3c2d30dda19fc77f827305863b24105824d0ed21c3c39a9311034e196c5d141a7834e06b405f82fd18314c4632d8d36a5cb377c69c81ad17494a4e03386ef25261bbc023804903b9499e1898ef5093a497c95d92ad25ee1a7c353861b00ce1c5c1698ef901c21a046ef8d3924ce106c20980c51df63bcc0ca92e4a61f126424e8f30a61b019c065530b84a23bf43b481ed26131c3c983c735017d4c1604182eb052e0aec13b530390561eca933d25f074e0eb4183877f0e0e1cc43b280bf04a2499a97cc76d0fe21ed297bc06100c63b82933c1af1d19492e107824c8e2f4ab41898edb2496499c05780cd25d64bcc77792f70e2e3c2c971c0df1d5d1c5e023820f24be3a4c04182dd25c61d9c3b6870b0e2e4be43da8f0f26034b84030927b1e12169497684f325ff3c1c97ec5ef25f70f4420352e385ba4b8a97cc08325c21dcc3e0927b1e1218d42b6828f08a20a7422e80a8a4f7020c93d52f79c4a035c75752eba55a4baa97ac16d00ed4bc61448d38a5d71aac34f835907920e92933d24b01064ab476d831325e2499c97552f385d64922978c07d00fe3a4c777924f05d64bbe016829aa5d74b8416e8061017e1cd4387876925c70184125871904123bbc175829aa4cf020c933524b86264b849568edb05ba018494a8e4524d601ec777924b25c64bac05f83ab018e499e75781e103c63a4c9338e78a5db145c2d252eb85ba0184974c73525cf1c3c3b48718a5c74b8c72252e5809a01da925d2ad06263b6c94a926b1dde083c16e806104961da438787351c8a01ec970924b017e4b8e0688eaea5c3126424e92df9e1247f4783524ba496497c74981e11d5d4b76614866118594b6e0bd9260a5b347f479b52d78e86054296ace9923fa3a6a969c0f7257d4b4602f80d902f602fc39887350e0e1c3c3908743259f01bc0018150a59b025418092cb8e5a1e0641d8780a593022406552c7a58202fa95fd2bf017d4b164158742a58703741de9264a5831d0c4158734a57f1cdc2fb81508f0f1c5c3c352bda57a3a8c0f88e6ea57b07a40f68e84a57701f403f8e90a573038406c8e2ca56f017c19b817306ce05449598790a56b1f0422752b390721cfa930c06f017e498439052a18cca02fa94ec21d05351c4e8fb830086271c4c1898f1305ca0c3c1d34313a5424a7404183130e261bb417b82c305d60a6c01180caa563)) (q (ReplayFast.packedGroup 6 0x1c2c68d42a985561cf412483c305511e6e376808701060b1448042a985563a4c39e8e9505521cf474a86ab0d3e0d54385473da6720aae09086ab0d3e0aac9a4879b24be1cf41d38359061e0974616866f268a309a3cdc12105564d241d5812105564d2434f879b061e49ac6168e91107a09ac12e86e11d4a309c30f8c2e907b3a3416a8a6d0bc220f23cdc12105560d9e9a483a685570aac35586a70d3e1bb41b38e951a7a0c3c3cd870a9a7b1aac353869f0dda2f543cdce3b06a91c2e1cb8cc486cf497c355869f06ae0d9c1878bd486cf1aac34f8357198a0aac1cb86ab0d3e0d5c1558bd5047233e4705837d0d561a7c19e8ecd18820cdc197836106be0ddc6878ac90f361b8c2af884d0a4a338c3e7922285572f9c187830b1a360e9c38541218d561a7c090836726920aac92f873d06b2097469d8d37107b19bc9a242ab86ce0a7493582ab024226744cc8e9126963a3416a820f05090d9e155812106ce0a744cf870b1a360c3414b8e910d561a7c659934704c60d52385c6ab0d3e32cc1aa826304d60cf43708c4f06c234f2155c12126720aac1b3d25f0d561a7c1ab8cb28557048499c8e951d260f0c154c3b31a350a16385829282431aac34f82ab2692048492f873d06b20e9c9a583c882430a74155926b1d2204843cd884d107a0e0414282a906cd215e36285910e010d9e6ff86ea850b0a74155926b1d220a146ff934902421e6c426878907023a2c42b83ab074e0d2c74680610e321db43f88729267209bc7448e1b0312035c1b3806f063600e419c4857a6921aac34f83ab06b20974131866f034d0aae1558e95249e0aac74a925f1cf6017c14e873b1de20a149a88edd0e321db43f8874702421e8c3d7885701e20404731817302a205540f886c50e014d4692f86ab0d3e0d5c9a58f03078633141de8eb0a6971a9c3768e3b84c649323e1cf1909323c9239dc0850e751cf69a483aa8e770a64391c02d249d0aae39183910d561a7c1cb82ab24be1cea155c29d1d220aac043839d84120a62090c38102420e44391837b063a0c6c155925f010a1aac34f835718820cfc08081be85570a74748808705320a5c00d8031042e087406282cb05c20bb422d8e8b1d1a3a4c7538e9b055601841258081093238ec3b680a90fe2117439c87c3089e0f3c74b847d1d3a03841ce80be8e470e4439e8397268e1aac34f934b04c60d54391534ba68e1aac34f83c3198a0d5412e82671aee1b8475286231afd4d1e35586a70d3e1bb4745829f1d261c8c1aa924d84d6176239ec391072e497c355869f0e770d5c391c3c5198904861c0837706f20c7c18d82850e4604849a38e1b0e7a1cec71d82a705463a2c1378e928e7b0a7492686ef0d561cf40ec833f2626395c5a64765853e3a2a39ed3490d561a7c1d583a7079209a41378359067a0644559473b808e038c03292f482433a54713925f1cf61cf4723934d1cc63ac40b7925f1cf63ac40f1934d1cc6017c0a8873f0e8a20e4408873b0ed6048438c80451dba0994766473d854e0a8c766826f1e051c8e9a58e951d62497c73d80d702ea4d3c02e806f0e421c8c41c883b0eca1cf438c8edd0242391c15382a31d9a098c7814121810a4d347318121038206ea9a6c08526994d3e04280370072391c731934d8202074c0de534ba6924d1c1d3836780ba0eb41e48e8901ae06241b387990f2e1fc440887290ed601bc38c803b1d1a098c7455347a6924d1c1d3534985e60b940d35347a4be4cbc355869f07920c341d5833f06b2097464f866f19324d1632e8312a68705d40b88e58a68320f4375533f85e619ca425c84d109648e299ece910c6a3a6a8f3d1e71c354cee07b92dca673069c99bc2f324914cd616682cf1db14cce24d849725d14cc60719312a65f04049274e57a65e395c71b81c31c75395e0e481c51cad4cbe72c8e89038e38f272dce5b02de39ca407c80f1cde07847385319817e49a43b94707a6321c1c721532d9dee47f477a52b1810e0bac14d820925614cae22b847308ba00dc04b5329841e17bc129532780c21c6412885ef1de94c964158768a64705c40a8531985560a8c764530b8eb21c9641587248607018418152f38c6a3b8a978c17503f94bae24c849d25d33b8c8fe8ee0a5bb017c05f92c102b14b2e27984fd0b4a3ba295cc0e1017d499e32d8306a4c721343cd4f398bca17bc79c4473811247f422b8e4908e63cca706c0dd01b23872702c20b0499203e0f181e91d111c3e3b9878106091c1e14f8e3e8bdb343432e8d06834f069c9754303807201ba17fc6ab0d3e0d641d541a7a55a0bfc0d342a59dc617bc79841a7834e497c18992ad25761c3c15283030bda3b8c33087068f7f4b2c04c4717a4c60c12383d2ad0e2e1efc18991fd1dc2178c775865d0e0d1efe07080d31dca49ec720470786264ab48fe8ee1093a4bdc38b82d30f7e0c143bf87071c1a378a3dfd1fd1dc20a7c1518ec71c8209cc93d8e21083e3b922f6c313255a497c0d382a506061c3c95d8717101e0c4c2f7820f00c21c5c1698f310bda4bcc33083128bdb0c4c2f785e51e721c5c169829f05463b3c724827324f63ccc95c84930d0219840308de31a7606bc2f5d2e9017d0c0e7468e9b0bde47f474c42a58e1e497c95d81a70bc21c5c95683130c6a0a9474685e50bde3a9474c8303053e3a2c1398e1b00ce) (q (ReplayFast.packedGroup 6 0xb9c165805d1dee3c2477180d90b2b083c33685e10b2a49b2145c67305e20b2c063856d03da01f414593c723fa116c1ec93e9083e4fd62158f26a7d33ccc20c8f28a78f017479f8ee301b612442f5428b8ce60bb42b6828aa62f109477f470d810e0a6c011870c8e5b0a8c9d3470d8dda021c14b829b0196085c9fa428ba62e4cb20d8c1ad03620a2c39693c705e61c3478f53c79d0a1c3478f83a7075a4ebc75f472d835a06bc03e805d278e1cb4250867305960b9c17982ed27523bc49ce8f03019e00dc15193150129492601280ca8e5b4f1c37786ed0e5a022422b845b07b2122c045867305e64ea420f93c88e5b4f1c2b6828b036206b49eb8f1905e60e9c1d693af1d6d0a2e145870d267e3c7a386c37127d63bf2145d3c705164cfc9e4428ba78e15b40d881ad035e01f402e849b27d24924250933f27523c6406780370112115c22d845d0796025c397872d105620ec386873300260a2c05f5249835e15b49e3849b27d201f437786ed27ee022422b845b07b2122c045924905e6107c9d452498dda01f40d7856d09364fdc04484570dde116c1ec848b00ce032c072841f24923c6a9fbc05d1e323cfc17980db07560d2c77182d50bd54fa69f5933f1de14f1e1b893e927d64f1a9fac0e705914fce04382ed27e30a6c018845aa7df178493653e986e24c5e24d856d00fa01749f484a127d63bdc75693dd0112115c06b803708ba4c5c9f6c2cb0ce54fae1768672a7d315b437786ed27d2022422b845b00620f64245808b083e4f74176829aa7d3107c79f53e79ea213f474353e59de24e369c68efca7c7394c93d8f4ca7c33d149efc6fb1e854ea678f8f1b1c8e15b49d453dd9dfa390c77c856d24f63bda9edcf3d1d6a4c3c24981c508e54f6673d8e7f276a114a9b9c6fb26e54ef61b886350ada15bc9da82910526113c70886f7071e4ef29ebce850ada39fa9eacf510ada495a9e9ce87093239fa9e8d35b1dea4dd49e553cfa79e0b5c16c8f1726ea3c929e7d35b1de23bd49ba9370a79b20ac38653cba65a126478053c5a6e24f129e4cf171e3e47f42b68f18a78f4cb42b68efca78b3bc416c8f24a7871bec77e53c188ba115a9dfc17102a54dfe02e817502a53b56212805d04c609ac76a937f1d854ef610982110c9e474a9ddc121267a3a9a229c63508a54dc616b9370a7730f642eb53b7871e474a9dac2d706e2003c00881b908960a4a9d9c6fb1e1d4ec68fe8f42a5af05d407b882b25ad4dfe0c4937ea75f05d49a153ad82ea4d5a987d30f1e7a12547a253ab8e6202fa9d4d27b1e314e9e1db837117b54e969bb82d11de14e8e05f873110721dfc1de8306a7434aec748820f24d94b5624b849b25a93c4678885fb1e0d4e7e1b88d2ca73b125c24d8f19273747f478b5399a7320b7416f8edca7333bb416d8f24a5b34b647a153978536082412653958df63bc29c8c6351a620a3c228845306da0dcc37a9390a72718d4698526da4da09329c8c64f07a60f548e9538f8fe21db4126538d8df63c029c5c17b25054dae24c849d26d54e2631a8ef0904b2104412869ca70f05ec9ab538580ba4dfa9c1c371073d4e063928782a6ff00ec037537d82ea035c1679282a6f7178433b53799e020adc76b528980ba4a229bbc2d7059a3c0a9bac60d0ced4dce31a8f42a69b00dc01c8e41269a39729b8c2df1e014dbe1db8306a507017496787f10eda092c006800525054b3e02e87290e8e4b3a92cc49f24b14db61cb8caca6d73adc8fe8eb4a6d320443d353679d5a0adc7545297817e4a5c1025289a5121cc29b2c497017d4d8e0f1928f010a06fc08086ef03be039407881c105aa083c03f81510e7e1d1441c88110eae1cdc3b581ff017e094c2d38085037e008433180cb0b420b9c92c8f50a6c30b941d55269802602fc93487088f6f1edc75342b7842e0ada9afc0670a1605923dbc3711e011eae3d587b68573020c15c8296a62b4c5405f535d9dde0dc4781535b810e4a6215bc087056e0a629acd30b03f929b669e8a6ca6af03dc0a85355898a162c2b9535385ca0e9a9a8c07f05194d1e1c2837d189d37fe6ff80bea68b493c08081de8f3b21043ce534380ba035c0f181fd02a24ce696287589cab493c080925f268639540c08e70a5cb1aac34f8354a53b180420742fd8b1a483a15ec08301ca0af417e5299843a0ba414d47158fe21c528fac6eb105e210441f4e838032011c0ef81bc9c5f4a641014dff90221cda69ecd3d1ce2062c70c4d3d82fa05e470e4a6d9d063aec0ba8e2e90630e441e2471d8e3a1f5a3f2c84f0fa321043f2479b906620c239ec739017d0aae74a925f1cf50aa63f087fb10a906ee42087d082430484155873d0552497c69e8e7b1d62078c02f8f030f361bbc0df81bb005a00bc08081df23ea3bc453686731e4a37fc24c926b88b63c626ffc2cd00fe4b0a536cf031de20b343cd845b1e3237fc1788edd14da488e2f0866c9bff3c0c77882cd00fe37fc79251f5a4be39ec0f1805f0e760a6c05182cb05da115c7928f19010237fe24c92c29a7b497c6ff8d3d0d561a7c1ab4dff8d561a7c1ab8e3a85531cf474a82a91bfe38ee1d6870b196537fe39e8e9505520aac69ec3c310791dc63b891f506010aa6154873d0d561a7c12c835485531cf415581211a7a0aa47464d3d9d2a1e6c94e92e517ce0e5c1e18bf6907b) (ReplayFast.packedGroup 6 0x1f40f5805d017e1cd4415876908064c2477182a504a14c2603e8e3f0b42108c20f8ed19dce16dc7724e3f87a2017405f873510561ecca154445841249b204ac08700fa017405f81b105c20adc15c829705360a740118209012a11642228f3088b31bbc2d285a10196142407685c0888b1ccc41d87090e6220e4395807d00ba3b3c724803b0889025603e805d017e1ccc41d87090e6220e43958e3f007611647718e4107a2025222cc05d08b138fe399883b0e121cc441c872b00fa01747688e3f07a200dc04ad3090129508e16f807d03d6017405f873510561ecc77b8ed9285a3bd497694231ced50b602e83d1285717bca14c407284f13cc2d2542583624c5c1c886ab0d3e3c047a2808725325094987844925da0d747438e3b01ee3b1465981ad275d5096780808725320e449cc81eb00fa508479e92ed1d0e508e2d280f709e64b72a10c423083e3d3c7a6941f8b6e1682a0ec73510561da4780808725323bb41c8939900ba4de4a07c20b04954c5ea07935b05e24dd433b8ef50bfa4c5aa07c5a503d6501ca0a940f28324bb428493eb1db23bec73b941b82fa4a0aa0cd41727d63bd2a0bc4952811505616882db1db5503e0f5807d00ba02fc39a882b0f661da4a0794111dea4e5c176937aa823169427981eb00fa4bb49f5933b1ced4e5e02e8ee11dea021c1769396a81f169427985a100ba50241e884070bc2108c20f867705da503677c85b71df550269f58ef6a80f0b9c33954058a1217029ffcf5105b2127403e805d017e1cd4415874327fe3ba417783ab06964eb675f93ad1d094ffe16c849d00fa017410784598bde49b20d8c459050a11640d880d71d7d4ea617180caa5a73ba47a886a70d3e3cdc30d92bd8bde34da15cc2e1057106c60d884591ea23d0c24c807d034a01749d48f1f0e723bf416c93ff1dd20bbc1d5834b1d7e062495e92d327ad4ffe0d884591ea21ce477e82d9277b01f402e8ebf03c217aa39cc07d00ba021c94c82eb1dd20a6c16e820904961db43f887390b2a02fa9d4c1b108b23d4424c807d00ba07ac16f80bf0e6620ec3a487730f824ea49ad8efd0c6a0dc49de8293001a06ca9d4c1b108b23d4424c807d03d6017416f80bf0e6620ec3b98ee927523bf431a8371041e0a4a9d4c4591dd206c47a8849900fa07ac02e82df017e4ea478793e90d023d1c38680c5097611749ff54038c66474a9ffc499017e1ccc41d87c10cb61974227801124d94ff616f865d04a14fa604382df017e1cd441587690e2e4f8e14e82990412092a9d4c0870e6620ec384873110721cac22c807d00ba0b8415c82970536394414e8209006e11169ff8095088a4c260d5801288b306c49fe93e908b24c249f180d7019e036c9d482ef27ee4ab29f1d3e903624ff422c93091e4a0b64044925903da01f402e80bf0e6220e439593e3255a3c0c9e4841f27824ea29f1c1b124b201f40f693e927fa11649848f2505b2017405f873510561d0c39888390eae0b8c92494151e360eac9fb834b26af06249ab8e80a61307b403e930905c6502498482e327c54c26a06930927c71bec92c82d700ba02fc39888390e5647f479e8f13083e02249f193c185464f049ff53098df6501222cd3fd03621164a01930901b2033c06d93a905ca501a984c1b127fa4fa422c94031e4a022422d83d9059647f40f6807d281e0b94a0b93091dbf17bc20c8edea81f503c9e4540d819e036c37d93e288b34ff422c80d701b2036ca0393f7a4923ae222cd3e90362116479282d927fa47f492c81ed00fa017405f873510565044a0b876905b202242c6841f281a476c22b845b004a032c9fb84b50cc219746f75417834e3c5aa08c1b124b201f40f693e908b23c9416c805d017e1cd441587690e6220e43ab93fd23fa4924a089415a3fa163420f8f17074e0eb475a941383120812a08d40d1e6549260449248a81b0b6402e93291dc911660d893fd27d207b403e83710df6116223bc3d901ca122a22cc459019e036c9f144599dda083c16b91fd0112496402e80bf0e6620ec3b9828d280a3c4ca0082a307b2394c23b8458a80b47f479e8089083e3d34924c0ed2492116a9f4d40527fa02249f4940d05d6116c9e483d9281f106478a540da7d24ff49f8c08927e1502e32d865d262206b45d14f2586263c929f4d3fd0112116c1ec93e8a813036406d9407a7f249ec785540583624ff4a01d1fd0112116c1ec86fb28033cf420c8f2ea7ff00dc04c53fd8ada4ff4a00856d03620a2a9fec1b10ada3d149fe8ef705b249640f6807d00ba4ffc05f80d71d6d4ffe0d8856d1e8a4ff477b82d903da017439a882b0e861da41458f1907563cb49ff8ee2a7fb06c42b68f4524b207b403e93fd01b2033c78482b91c9550069a48f18a7ff0d2c9eb93ad1d6d4ff602e808725320a6c77180230062082416e926d0bc210341524f2d80ba1c62145c6fb1e8906c614581b1050b02248fe845b1e6e0f6420c8f2c83630a2c0d8807d00ba3d0c33982cb05ce0bc417982ed1e1e3ba478f8efd01b2083c0f593fb08920a129fdc05d278f488c936459583c23afa145c28b0ce60bb417882e70596031c2b681ed00fa4f1c8fe845724f611c49f493f900ba19b42f093090b2a3b82984c05d09364c249fb53f981b2033c72253f780ba1da420c924b1dbd4fa62b6932d08323bca9e3c2ed05e2)))) (q (q (ReplayFast.packedGroup 6 0x54a8f5d33f035206c42d280951e2e142421a8f1c835306c42d080950352107c8f592ad0846393a8f5c41f035202540d8807d00ba4dd4792849d1da247ac3d9882b0e6a02fc0f081a71d614dd620f81b10b420254211933f1c9f3c6c2db8f1c8353100c0d885a1012a01f402e81a91e520b8c20f94211e4a4c3c3d882d91daa393c05f4ed5834a07844078eb106960eaa727c73110721c8476a47b1a6b616842d2869f0d523be477885b707560d2c28f41a9812a06c403e805d280e3c9424e841f26ea3b443d9882b0e6a02fc0f081a91d6e3ac417293f683530254a038f25093a01f420f937500ba06c476887b310561cd405f81a9035e07843d888390e56069437784411c9e2dcc0458037012e111c0ed8b709da3168476883cb07a249e4227537585960b6416e93991db23b9404380ed25513b4624e85a509e6168402e8407084617bc7685311a62234e28f5c2d305ba3b6a04ac1b10d561a7c1c88095019a035c06c80cf01b63abc5b983711c7a020c8f58f2b08e63adc75a92ed280e0d74762932b8c6a32ca8f5c09501ae033c06d8e3d010603647578b7306e203347958e4f24f63ae2795c0692751393e20186a70d3e501c30d8eb71d8a3aac31a92bc96e73ab415c8e3c8523393c15c8ef884233c0415c8e5283571d243b987c1042102560d8809506e20a4422091fd0b4206ac7958b731e524f4ca18866524ad3d0624993d324ad2dce044845b07b247f47938283034a1bbc3768b73280e3c1c215847301160a8c1628eb503b607145924b73a3fa11040d286ef0d4e1a7c92b861b092611cc04593db03b6502c5b94f2b835606c4148848f0887022422d83d908861682693c5b70846106479541ab83620a442d0808908b60f6422b845d23fa025416b81eb00fa017405f87310e6a20e4415872b0e86349c793803d03563b9c7948f07085611cc15180989e53022422d83d9004a115c37682e32492032c07291ea83570a4404481b108b60f648fe85a107961694279809505ae01f40f5805d017e1cc441c8d271e4e00f4399883b0e121cac1078edf002639f40d5850b2656380e21a8f349a4f107c221c42308323cac2db8f28852302541b881eb036201f402e8e030b4a168427985a7281a0a44798806b25da142473f8f4101ee05f40a9873f0e8620e441587570e9606cc2218eb7040a07141db8e4b1e12020c171845893370bc49ba44439cfe0b5c9418ee2852306c404a8e03281a16842d385a506e20b5c0f5807d00da126424684430892349c4cd899f28664f4c98794251e9a4bb4284873f0e8a12d441c88111d8a29b469d80cb0eae1dd4171820505220bec789543387221aac34f9433280e4c3c976835d196550ce1c886ab0d3e50c4976835d1c760f1c68d543187223c1c75a83c7285f0edc68d540d8b4212542274e03812a0b5c0f581b100fa017405f87330e6a20ec41587490ee61f043a18e03281a084479892ed1cfe169407b84f30a12054c0be8f40a81b380c04a82d700fa07ac02e80bf0e6a20ac3a181b1284a4f4ca0654258b4a13cc02e8f3d2446142407b815302fa3d3aa10c2e30ce550360d8809505ae01f40f5805d017e1cd441587690e861c6477353efa63a3a029f1c05d27dd488e79e92ed1d0d3b7e0f5807d2675380e04a82d700fa07ac02e80bf0e6620ec3e087730e9206c476f82111bfb1684227c423083e3d042db8f3e84230dc416b81eb00fa15bc9da8635089e0a4c4cf829108ba193c006820d0426084414e86f7036607041c7809323a637f4701805101593b7e76f92231e8a4f4e1788672a44706c49e982f128413b7e76f809505ae01f40f5805d017e1cd4415876924461c647715223812a0b5c03e81eb00ba02fc39a882b0f661ccc41d87730e920a0c1c881b1276a107c3af85a505ea13cc9118406a7a7025416b807d03d6017405f873510561ecc399883b0ee61d240d893b5083e1d7a76fcedf280e3d1276fc09505ae01f40f5805d017e1cd441587b30e6620ec3b9874903624ed420f875f0b420b9c7a687bf8b6e108c7a7475f80ba16942d084f3080e108c2f086771e9a16dc7a7409583d606c403e8095088202248fe845708b6117401883d91dbe08ac9f9829b05320b8414e93d324ae3c1c7938493007a11cc3df875ea7a747f424e94009dbf1694279808908b60f641e5803123fa0e4402e822b25324fcc14d939905c202fc39a882b0f66500476f93e31dc13b7e02e8edf080d08ae220822b265902560f581b1262e509404a849d261e12649e5806b25da021c94c93d325d63adc9be8f0905c2116204ad42505be07ac0d8807d00ba02fc39a882b0e8602549ad93091dea4bb473b85a501ee13cc284815302fa3bea984d35b04571684211841f28190256a1282df03d606c4a118095261206c40f582df00fa017405f873510561d0c1158ee780ba3b849768e750b4a03dc279850902a605f4773422b810e0b7c02e80bf0e6a20ac3a1873110721dfc1c886ab0d3e08ac06485a509e64f8c976850906ba50aca178299053a0c04182865b1c7550be39a882b0ed201740188209285b09342f0840ca85701747868e7902fa055a9f1c0870e6a20ac3b4873110721dfc16f805d1e0e4f8c3afc2df06020edc75a422b810e1bbc14b829b053a082410b822b0b4a1684386940484571cc441c875f1d9e00ec115530985be) (q (ReplayFast.packedGroup 6 0x2fc39a882b0e860dcc9e98f351e4a3c7c78b91fd08b23cde15e8f189e6b0b8c9ad8069012a1efc2d285a1284a3ca470583711a62263c31a84591e61382e279805d1dea145c2848e771df603dc0be81528f7f3cdc77e8f5123fa0dc49c98f4286e701f402e80fb05c6107c9e780bf0e6620ec3e0935b012a3cd43df8e0b1de23c9478b91fd06e63c6279ad42101f50a1604a807d1ea23bf414283d51e851efe2c486fb23d51bd602e93ac879701f402e86f505b202fc3988735107220ac3ab8743270e0f2a37ac05d0f7e3ab473b92d70eb1118699c820487ab0f4422943d3a7fe3bf21e5c3cb1ce10dce31a94311a6211441e983d506e60db437a846123a53b3e37d941c8b2b07ac0f68f1e81f71aac34f80fb05ca0eac1ac85950e72501c6ebc2e50626496424e8499263a492498792ed1e851ce6250848f27ee502a2cac0fb05ca4a2c04a87390b2a3b940769249280e032c7718313010e28e431a8ed88b2b1ce407d82e525161a7c35583ab06b202543538dd706263b3c0f085951d72169428b80ed1d6a186c06585ef14613b3e07d8dd71d9e0c4a6ebc2e50ce51ce607d82e5012a1bbc25093f70b7a1ce47558ee90b56375c3398dd90cb60c4a39cc59505ca0e4439c8f278ce63c92709c05d1c253b3e03e805d05ba02fc3988735107220ac39087691d9e384e0c4806f000a092a39cc2dd00fa017405f873510561da476784a10dde16f470993bd0e723bf2767c05d04961c6410593669c2701f402e82dd012a16ac6eb86611bc9380e2f78de48b2b07b42ca4d3d85aa1c623dfcead079716aca0940fb812a03ec1e594070f8603f49cd43cb81f6025403e805d07963c7c75881e1280e16949cc80fd09e602fc78b873525da20ac73d8743286d0f2e1e580fb1e3603b47058edd012a01f402e81ed280e4e6479280bf0e6620ec3b987c101fa3c5c03591fd1e320af406582e11de2083c9c842bd810e4e2451c40fd9e4a3b74353869f080617bc30d80fc81f70f2c04a86ab0d3e07ac07d82bd0b4a1684a0385a70f7e349c976850906ba4db469e866519f134f603694251e9e1cfc69e8ec5107250e2693c5a1261e3ccc8ed85b71e4e10bc79a47bf8b42100c24e930f1e9a18de8ed8d26857b501c92c8f51093a12649d8939e81f703ec1e581eb00fa017404a9407273202fc39a882b0f661d0c31b8ed10e6220e43ab87210b42169c2d284f30b1201b4355869f1dbe4fbc2db82bd25da0d747388a6d26da081215eceb51e6a062c0ff93850382071476782bd1c9118de2d08f4d0f7e509207dd40727b607ac03e805d0796501c9cc80bf012a03ec20191fd0c6e380c1b893731a61380e03586fb1e8e3bf437cc0ed286518de0f5807d00ba02fc399883b0f821dcc3a480951e9a507492b80ed06e2083c9da844d131e06dc146845d0126070414e80ab1ca503ee9cc80950d4e1a7c30d939f01f617a62f780fd9bba196c6ef40fb8e6620ec3b9874903d6025403e8f511c2650741b8820f1a6206dc0dc828d1a5e1be407e80fb071e19242f491d28c63083c69881b703720a3431886370df203f407d93b68797501470183cb00fa01742d2940709e64e6420f93a8a86b20ec3e04e039c0650162478493091a501c92b4e038796128437785a50b42501c9cc94051c0550ce04382e10195380e2d284f3083e3b7c73e850b1c054f7e04484568797025403e805d083e502c9ef8f1f1dba3c5c0f6806b23fa3c64a0393991e4a02fc399883b0f820f2ca18540b8922123496c53df883e501c9cc939f27b647f403e81eb00ba02fc399883b0f820254a19940b27be47aaa19c06b00fa07ac02e83cb817e1cd4415876907960044a16540b8e6620ec3e0809500fa502ca0e543188a6113477884630572391a9efc45327bd502e37d8f431dfa113415c84631ca14f6e77486fb1dd94e7e79b86fb1e794cd676c82b91c8147ae25086ef0b7a02547a88ec5283a16ac9cf41a983d6025403e800f07a206e41b89408812b02540d480cd01ae03640678eb11d5e06c671e82e501064aa20d4d33503624ab40d8933526b606a404a8f171e0647f44cd93a50f864f6a0d8d33523d606a40d885a10b4a069403686ef05c6502c1d5834b286216dc0768a6d03423cac041887703b606b443154318dde5014799540b83524cd417186730362168479480950f8650c299ad335281650cca1a54398eae0812a1bc0f726fd50d632b81a6a867502c0d481b10b4216940d286ef0d561a7c9fb82e50b6e03b41d5928b06b2032c28b815f01063ad479a8e4903b6062c0e28862a8174cd432b81a9012a3c5ca0591fd0f854cd604a8f25280e4cd499bd3371e494cd60d880950b4a16848f594070352169c279807d00da3b7478b8f031c9e3ac48fe92ed27d64cd469e81e11e3239ec77893db089203dc107937f0e7e1d1441c88110eae1dd40ff81ad052547ae04a91eb27a63c942499433255a3c0c16993daa86702540d885a50b4206a48f593d31e4a124c9ad84a109e601f437782e328660eac1a58ed5267717042848ef51cfa0b6499d5433812a06a48f593d31e4a124ca18d3cf27b547ae25081b1012a47ac792849328164fdc0d3540ba7324f6a9fbc5a10b4a1bbc355869f05ca0eac2e0850b06b14f6e0d481b10b4a13cc04a807d00ba4ea678b92ed0a1239ec78e80f703d205f49bac0bf2582) (ReplayFast.packedGroup 6 0x21c31845e9873a233c03e805d03524e6405f873510561da4399883b0ee61d241b98095080636fc2f48e0b06e23b749948f249c171a7c353861b012a01f4698898f037206dc697800d01ea0704330828d1cda500414e82a300ae394c704c0e7014917a634f81a90d4e100c30d9399119e0dcc04a807d00ba17a476e8ef11e4a021c2f78ddd24da082432d87b785320a7438b45e9873a06a4467807d00ba4e6405f873510561ecc2f48eed1da23cda2f4c09501f60e740d48dbf119e01f402e9399017e1cd441587691c121c34062869f0d4e100c30d80950bd202541ce8dbf080601f402e80bf0e6620ec3e0940123b63d141e887b69c13100c9938f008c6318c414d4dbf8d3e1a9c201861b1dca17a47a641a9919e03ec03e81a926ee382c7048dbf1db9382603e805d017e1ccc41d87730e920dcc04a8371131e06e40db800d03820a3414e82a3053e38242f5c05d0bd5382e1ce88cf00fa017407d81a926ee02fc39a882b0ed21c6477241a983521ec69f58ef083531ec446781a906e60b449f5932d1db201f402e80bf0e6620ec3e080950ce619b406293e3147312ec008927c919f07ac0f08eb0835306a446780fb26ee0dcc04a807d00ba02fc399883b0e921dcc51c8edd06e2263c0dc81b7001a0704146829d05460a7c704ce41256a3b1a51cc73510561da479648cf81f60e7404a86ab0d3e3c6c1b8835507864db468b41a9812a01f402e87b127d64fb477881eb017e1ccc20c883b1de61d243e091db035219cca0480c50f6f113422e84ba8f630e747728ef91e360b6c04382ed053607ac318c2091e690dce07d8373034e0dcc205c39101f6195c99b437381f601f402e8f0303d6102c78982df017e1cd4415874306e63c1c7818f1303d63bfa1b9c0fb1e0607ac03e805d08163c4c16f80bf0e6a20ac3d9873310761f041ce8f0b0c624d6c1b98423050a507c78646319e263b44467440ba7a603ec78181eb1c12025403e805d282a3b6c05f87330e6a20ec41587490ee61d0c2058f0725be4fac76a8eef26ba18c4787440b81f63c0c0f5809500fa4fac9ae81b9036e108c20c80f101ea03dc0e08f0d1e0a398473c819300ae13940a2439d812a1aac34f839d091e124c246940b24ae3d0499f87b123fa4bb478c840b262d1ec6247848d1e62022422d83d927e9102e1ae837119590e7607d8e81034e3a0420f809500fa0174793839d26b64f143d881eb017e1cd4415874308161a0437d8d330f7e0dc470585a488173a041ce935b278a01f402e8095083e3c9c3d881eb017e1ccc41d87c10ee61d240d287b6873b3c9c740841f012a3ca41ce81eb03d23b3c2ca439d9d024e64793841f012a01f402e840b1e4a3b743d886811472021c2f0871724da0a741ce440b9d024e6403e805d017e1cc441c877f1e4e025420586811a664a2e1cb830688173a049cc8095083e3c9c794806b086a10ac7a78f2f07ae102c8f5c4f30a1e3b7c74347b19e4a3c5c778868123fa1ec279bc6fb1dd13cd603e805d11751ede92b8f010f6e4ed469984ab08993ca6353869f1e7a186c51c4f2781f63a0420f807d00ba3c0c7838f1303d60b7c05f873510561d0c77fd3b31dab169428b84f30a1250aa740d33f27a6107c74081eb03d2165478b8ecfa5da39ea740c41f1d0201f47678edd27d60b3c6df8ef09d9f01f402e841f1d020b4405f873310761f043a480950cda3b3c1b881b91a66003c00684ab27c611349744ecf883e19b42f0867305da01f402e80bf0e6a20ac3b493970bf610dc77f4e8181f601f47818f0703d64fac4cd8eef1db650546dfc20f27f528e634083ca919f3c0c9d98f128f633c6431a8de28ebf196c69943cb9bc619846ef43739e061bec78940fb812a03ec034935b05c60dcc1e5875f27a219cc92c87b11e4a12641e980ed0196199451c47b1a4b202543df83711a4e263c22c475f87960b8c201849509360f4c9249407261d0f4e7a38f3f1e5216821e5c48f09261234a0592570b42266c7948f3086e703ec17183cb06e603ec171935b00d2025403e81a500ba1bbc1e983a707560eb41a5867306261ec416c80bf0e6a20ac3a1875f01da492406580831472076c31a88cf1d6e071472547b19df23ab473b80ed02ea03dc065934301060714721475f80ba4d5c75c43d387a60dcc07d82e326b601a404a807d00ba19cc9e780bf0e6a20ac3a187b11e6a3c9c3af47b19e363c9407692491e6e032a3afd3951e01199e37d87be87a70dcc07d82e326b6025403e84030ebe0e441d5834b0ce60c4c6df80f70cce0f4c2d287b109e60b6496e466788061a7c35485890a46199a6dfc75f01f60b8c1d5834b06e64d6c04a807d00ba3a0473b924905b239fc05f83d5286a1cca333c07d01ee13f46df866725b91d7e1b980fb05c64d6c04a807d00ba19cc9e280bf0e661cd441d882b0f821ecc76a8ecf050a16847949309089e0f441ea875e9d9f01f402e80fb26b60b8c1b98673278a02fc03480951d9e3c9e1b8898f0df6032c0768f4c9dab3bc478d8f2524920f5478c46f58c6618bc8e9437381f60b8c1b983cb83d63b521b9c4a101f60b8c9ad807d0dde0dcc1d5834b083e0f2c9e983130dea16942d084f326751bd603e805d1dfa1bd416c92c687970dcc07d82e307560d2c1d383ad07224d6c1e58f2686e703ec1718069012a01f402e841f279e))) (q (ReplayFast.packedGroup 6 0x5c418141b59d3a107c74c41a9812a0484a0381b51d2a3c9404281bf005e06a431a926a835306d40d482e11de106d6a0386ef0dda06d49ad82e303621f044c584a10112115c22d84771e5506d604a81b508e602248fe845b1d3200bc0df4473836a501c9cc809502420174239808524be06fc0d88021005e03c408082e1146a16942798d271b7e18d47718f311cfe399c107817116e605526dfd25f1dee39dc0f78a6c9a4f01747438f011dda3cf40f7820f0ebe2dce3a288110ed650b251ac2e1012a03d451a87bf14db02140df810101e2497c04a812100ba020424c86351cbe39dc0b881510e8a204439b80bf01ae3ab251ac09501ea02140df810101e2497c02e8f011ea21d7c03f92590e8a204439b8a35017d11ce04a8e99131601ac04382e1052e0c4406541b5812a06d4044845b005e0f6492784191d2d06d623985a509e61684201940727320254090869f0d5218c492f81b10a3e0b842db81b514da107c22786351df129b672a925f012a048402e8e871e023bb49b18ec48c63100c987809500ba3a9c7468e9b131617bc1e882b7080e3a2c3da820b271d11cea0380950c62022422d802f249e11ca318d40708064e6404a8121261e18c40d882e1271a01fc9b98a39810a06fc078925f012a03d474393e725ba28d606b8ec483631bbc0d8498b812a4eea467c07f25b91f0604a81211d3a3a9c924933c8f7f1bec96c475f80ba3a1c9918e6c8e1b07bc7438e7f0ccf18d473b46379e0217bc76c4631812a11ce75386fb1d45102e27e93be87a70b6c76c41b1810a4a3c0df8021020206c4065439d80720a460b8806e836303940ef41a9812a3a54778808501f74bbc0df40f583de07cc742925f1d45025607a80cd012a03ec9fc8083034e0bcc95440fb812a03d406780d7019a06c204ac0f501b2035c757934b073a025407a80d9019e036c0d4829101ae0334353869f01f6391c792808324f63c6431a8d31146a0db4065830b061a306c6f18d6b0cba0efc6ee87ad0c261ebc30e882122b50f3e76e8f250d4e1a7c30d8f170bde377207dc095073a0dc407d439d81ea036406b8eaf01ea033c06b8b7285231a9c34f8f0b1e363d3414883710df634c431a86611e7e34bc8fe83d30c3506a6a0380f501b202547818443280e03d406d80d903523c0c1b88095019a4fe4041898b01960bc497241b581b6035c75c40fb8d561a7c1aa8cac81eb03ec07a81a7081603d607a80fb012a06d41e7822b073a0dc46988665078e3b14229c3b71a2d0e7607a83cf24b20e743e18f251e3e47f424e8d26879f4f4c0da80f5017602f402e806d079e114c9ce8edd1e3e3c5c2d28eb10a2e14242798e7b14da03dc9bf873f0e8a20e440887210ed601bc925803d0bc2199a229c09501f61136972844387860f521e7c44d079e06d407a84950936110c78f8f190c6e1682221c0f5093612541ce80fb012a0dc422984432819114e14186ed1e8649ec1628e5105462f82226c1b501ea0e7404a86ab0d3e3c6c9e98371089a3ccc8fe8f3f092e4c741ae8cac889b03d41ce849509363cfc2218f46879f4f4c07d8f0301ea0254355869f079e3c1c96f84971e1e4bb41e3835d07ab4db465f43cf81ea0e7407d849509363c242218f0e836b03d41ce80fb012a1aac34f81b524b208ac142849d09324f2c043929925b2349c1e3936b23fa4bb41ae8f1906e70edc65f42858d561a7c7928f01010e4a641e38ec5076e0d5465f422ba5c23c4a0dac0f527d63bc40da932d0882125c98b8efc836b126ca0b822b1df906a67858eef05da1c3207ac0fb01ea069c07d80f50cae0e4499b40f586e60e7407d809500fa017446781a926b64e9405f873310761d243b987c1079e113414280f51e363c9478b91fd1e320af431a845308a2003c008845d036a0a3c0e0829d0546391c07380aa81eb4e94467807d06e234c44c781b9036e18c400680f501ee0704146829d05460a7c239875f27b21bec31a87bf25da3cc2142c44d079e0e74467807d00ba0dcc07d81a926b64e9405f873310761f0439888390e5602541428f1b1e4a0f5478c808924f64f047234285889a0f3c1ce88cf00fa01741b980fb03524d6c9d280bf0e6a20ac3d9873310761f043b98749012a0dc4698898f037206dc007800d01ea0704146829d05460a7c318875f0df61984a1482848ebf39b47298ed700aa3822318cd310ebe3d32226c3cf119e01f402e837301f606a49ad93a5017e1cc441c877f012a113478045e980d24a72226cef1274a0f0c1d992671ad50f3e9e981a9919e0dcc04a807d00ba06a49cc80bf0e661cd441d882b0e921dcc3e087690bd211343188f171dba3c948fe8f192496114c2f083cf0ccf478478a4631812a0e749cc88cf00fa0dc469881b9001a0a3415184731e5a4bcc776444d8bd20e74467807d00ba06a49cc80bf0e6e20443f7873310761f0407d80950c623c6c78b8edd1de201ac8fe870d1e32031433391e11e2a0f3c226842f08ba103c78e84b909e614242d3859b1e3d199e05f873310761f042f08a3924d918c62f488cf00fa01740d49399017e1cd441587430c623bb47738f368c6317a4467807d00ba06a49cc80bf0e6220e43bf8373012a199c3188de5019217846df86610cba4a2c6984dbf9e7a4784797842f081e47ac7a746678bd206a404a8f01265a1104a1186668c63) (q (ReplayFast.packedGroup 6 0x1a7c353861b050a16942858275081618d469b8f391dc2178c775440b9e7a3d3c2108f54850b0dc414286350df64b4a142c69f0d4e186c79e8f510ada09d414242918b7a0a447a643d39a6e06b49498ba285230dc437d8d2d0b563b12142c3710df634bc77685e71ea906d604a86a70d3e38847138e2b1c6a0dc431a8d3123ce4bb430d92bd1c5106c697387a48353025470e80df1c59066e07a80951c463bdc76c8061280e3c0424c93e525da169477a84f307a218dc20387b50fe209bc3b68e051d9105c6074929306164c4a07ac0f505ae0b5476e40f587a63bc204ac09501ea4ab40b880f5035202520b8c0f5012a0bbc1d5834b101e05c204ac09501ea069c99f80f4812b05c405c80f5012a1aac34f82e503620eac1ac925f1d12079c75192ed1d32501ca13863082e3066c0b841b1a3fa03d404a86ab0d3e0b941d5924906b2497c0da417181ea05c4177935b255a06c4339898a83530bbc0d8417181ea1aac34f81710352497c3e0835926c106a606b80951d1105c607a86ab0d3e05c416583ab0352497c1ac41a9812a3a3416782dd1d26501c753417181ea05c49a4925f05fe03d20b8c17101ea0e4404a8e931d363a340d48499266d06a604a8e9b010203d402e80bf25621cd49738e9082e303d404a805d0d561a7c17283ab06b2497c74d8e8d1d1202040b880bf0e7219cc6eb41718e621cd441c882b0e421da470940f5812a03d474a8085037e00bc935809501ea0aac74a8085037e0404731817103521f049a7812101020a1476e935b1de2116c31a8f2506060a441cec05d24c10c0e24a899b1e2d0a1604a80f505560a14148c1e31d610a160d480f51e0602541558e95010a06fc0808e6302e21f04181872110721cfc39882cf010203c402e80bf02a6125c27985a51e3d03d607a819ba3fa025493c802f07b2493c74b84191d3103d604a8121088603d49ad898b24be1c3422180f526b6262c04281bf020206a43e0925f012a04849b8840b00ba066c92b8e7f1cce3bdc01c817100fe4a24950419b888603d49ad898b010a06fc08081a90f82497c04a812108ae4dc402e806d010211dc14280bf261e125c24c84491cda3d440b885a50a120f1c762819b076e2b6a142c09502424d6c23b805d0e6220e439082850c6a0e7472f42858e6220e4390805d073a39b207ac40b088606a49cc80f524be22ec0d4844308164e6407a8085037e04043e0925f1b7e110c9cc81a9081603d404a8121089e0a0c148822b0932112414242918e76020404281bf020203c43e0925f00ba02fc3988735107220ac39087430ebe11cc2f5934d1cea0a4472e45eb8102017405f873510561da439888390efe0a7404a8121060a1964128447380ba39e49918e60889f02140df810101e200bc010925f14da349a07ac0951d4e262c7498e9b1d323a340408499089e07bc07a92ed1cdd113e06c8087012a048402e80bf0e6a20ac3b48de50496196410487b68817110c0d480950242113c9ad898b24be1f04386898b26e2100c987840b1bfa02140df80f124be4dc404a812100ba020423b80bf0e6a20ac3a185a509e639540a9440b931602140df810101e2497c201930f012a048402e8473010202fc39a882b0e8611dc205863527ce4efc736440b80ba397c2058efc88ef199c743447380ba3bdc73f8e671e8601fc0b884fd26e9115e7848eef0c6a3c4a227c44303524e6422b925f117606a4221939908ae1a7c92f87c108064c3c35484730b4a168428f85b7083e113c7a68ee5010238fa239c443273206a422b808524be1f040df80f10202100c987805d0bd602fc39a882b0e8611dc22181a92732115c92f85eb0f82100c98784728bd71aa434f84030a461a9c30d80811e8a39fc7a182a509fa286a239c05d1c0628e222bc403261e02547538e9b1d1a115c0f28e8888af17bc04080951d26036402e8de488874f4c22b81a908e6497c45d81a908ae11cc042925f0f8206fc080867305da03c4a0a805d16e6169427985eb1db239d472e8ee300fe05c40a9874510221cdc22180be8bd706a422b8473010a497c3e081bf0042040401794150bd6103451a45eb96e6169427981a908ae11cc042925f0f8206fc080867305da03c4a0a805d0bc217ac925807f041e1db49f187f10e8e110c0ac8e7e88871aac34f835d03520254090844908852dce0d4845708e6021492f87c1037e040433982ed282a01745b98ed9269a39d472e8ee900fe05c4999926096e706a422b8473010a497c3e081bf0042040433982ed005e50542f58a35081a2dcc107807f00ba17849f1924b092e1db47428e6b0fe205c49674a359cfa28d473245eb9cbe28d473b4473a82a02547498e9b1d323a3406c84730b4a145c2848e6f1d3e07bca0d4473812a4fac74880811d26036407a8ea325aa17aa22bd3d308e6497c45d81a90f8202140df8101282a19cc17684571b7f3b8c5b9ce7f1cce28d60b89282917707bc0f28e708f83035c06c8eae88af12540409415010a06fc08080f124be017405f87310e6a20e441587210e861da422b8f2d08ef39d472e92cb277d115e04281bf0202497c72f8e7708ae3b62239c0951d3611cc17886770bfa109475244738352025474984730b42108c74f85b7083e3a72239c0951d1a19cc1768e91041e125404082d101b2017407a88ba88b74ddc9d28eee88af) (ReplayFast.packedGroup 6 0x11249e3459580460844030840b282a0f1c2d285a10b4e0a3423983710b6e3abc786844d076a346c2238d1308fa3c14336842d082a3c42239c5a10b6e169c1e394151dde3ab477d83b701ba11342398d1b088e1124689941108fa3bd420a8ef288e707ac03e86ab0d3e06b4101875b10221cdc05f844928321c2c227d2ed06b90a36279806103d601f437786ed058a076c2398371041e165422785eb1c7a0a8c0698be7051a112498c45eb8bd60dc422786ef03b60edc06e93a71a362da415187070892395c0258edf1c7206448ee45eb812a38743968e148b2b0dc47578e45038a0ed45b4447383d601f47778e431d5a071406983b708b3080c5c08b7b0eb611246ff44538e6e02fa205c06100460f1ca0a81eb00fa0f4c205837108a611342b68ebf076e037468d8449017e1cdc40887a72705114e15c8f0e8817022c25093dd08990f4e37786ed058a076c1e983710816113c2b68ebf0e5a3942227cd1717c20edc1518e3c88173abc7228f0f038a15b45b643d39dde390c7568efd038a0edc2b68b7a854b02547118e251c3a479c1b88452850b0ae47744211854a3b641b880231db6084403286ef078e026475580e3008e0edc68b856d050a3ba21b5c48d25710ae62b6844c854b008c1088065282a1bbc1e3809901c6011c0d982858b4216942e081b78aae01da0d9c0e300c207ac03e80f506e2083c152873310761d243b9828d053a4c4c14281c1036e06cc07b93d6854b0a447858eb91e8e03749b24291891a02fc07092e2850b038c76940f58dde16f47778ead1dfa3be41db856d0b56359a04cc023078e1bbc355869f0dda121c0ed80990b4216942e0850b06ba03d204cc6ed058a1bbc2de828506e202642b68b6d1a4a34b468b8be1012607e471e42858dde16f47778e431d5a3bf477c8463076e16ac6a34211a82a07ac03e80951c4238b47118e2500c2038424680bf0e6e20443d381eb012a38741db9382836b09d413786a70dda176207ec56d0df60a1207ac6ef0dda121c0ed80f506e2023207acef91d5a390c23181c516ad02667288ebf1e8e07142318b6a811b32cc6568447194d008e046808705c20a6c01180950132029470d4099811a021c170829b0046025404c8e27014b03a4065409980fa0a44046808705c20a6c0118297053a0ae415b82830d561a7c0f58099080611641e780a501ea0d740da80fd0f7e3d1207ec6ed0dde121c07e844f0cc217b20dac6a70d3e06d207ecf4d04224f5407e40a5812a029471540f5811a021c170829b004600b415c86ef0d561a7c1e940a5812a38d424c8e2100c2029204cc1eb00fa0a449cc808d010e0b8414d802305721bbc35586a70d3e1bb4987861b01ea0d742058589079e121c04c8e0f1cfe3d141528f3f1c9633dc6838cb119a603541b58edf098a475204cc6ed0dde0ae4243808705c20a5c14e829b0d3e1a9c30d92f704120a0c04c82b90506113c2ca933508e63b92227c44f19ed16562f78f331c9211ce231866119a9113e683844719a5026603e8e871e9a08449bc8f3d01ee0262205c29127c2023404382e10536008c15b82b9052e0a74148807d03d6102c34f827501ea1aac1ae869f0d4e186c2278eed1dc23ba4775856d0bc633da227c6a90d3e148c2278cf719d23ce49f38f3c889f15b42b78f511c223ce46838cb10c6618bc221c36f06d61bdc8e9440ba61e4bdc04a8e2b079e029207ac69f05224c3c97b808d010e0b8414d802d00460a5c14e82b9056e1bbc35583cf01ea0f4e1aa8163032207741e28e5716a60e5c5aa43cf81da032a15ec0951c6a1bec7184291811a0b84339409987a2010423180d50132004c9e6872e81fb118c66740f5812a38ac052c0951c4238b470f8e1505b6010423180d5262a0262046c6a70d3e0234a0393bb03d607a42ca8f191dba3bc47928e7b25da18d430d8f17079e17bc0d78d36811b03d495d86ab0d3e03f41ae940727760a441e9808d1e323b747928e7b0c6a03dc030840319f24f242d284f324ee0562046c6ab0d3e0d7407a8371011a3b8c73f8f4500c2083c07b8cb30df619847a182530b4a1db427987f10e8e0562046c6ab0d3e0d7407a8371057a03a41b88949129a32b465984490ada11dc31a844b01ee3bb47a8820f0b4a13cc76f81590e8a1d0c408882b0e221dd43a58013051a06cc01a808d053a07040528e5287a70a44a0386ab0d3e03f41ae86a70c360f4c78c8edd1e2e3c942f786351a0d0f4e34f94070d4e186c14893bb0d5603f41ae837107a63d141528cb087a70a44a0393bb0d561a7c07e835d06e20af434f86a70c3632cc65886351dda3cf42f382751ea90af604a932b1c690a46a0393bb01fa03d404a8e231de23b6473b8f0100c203dc9e185a509e605643a288110ed609bca078ec8836b09d4309419b86de0dac2b786f70de905c61b8894c81fb066ca0393bb01fa4bb420181b501d2019c07a82911e323ac49e48f25057a18d4065929302e22e640e28e4685234bb420193bb25760a443df837125da03a403384990c6a2664698899f0ada06ac0658ebf10761ccc05f80d102e23942148c37125da100c07480671d8a4f544c780cb252605c45b681c51ca50a167a886ef052103f634f86a70c3606d407482851e323b7478b8f2501fa17bc31a83d2850b1a7c353861b06e20a147718f311e8a17bc988428586e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c41588110e861cdc0a980bf09e6125c2d28e30849b0374040836b0b5a496c398422b81020a4405f8f0b01ba3ae20dac0f302de0542046c08d07a9026601181b50131084602480850dde3a0a0dbc3b5256d06ae73883b5194a0a245e3408d888e023465c40fb80be018473a4099834a048404280951c56501c71a86351c460b8407d402380464d6c04c8e9b2776266c74c849503563a4c4cd8e9900c63a549ad8e9105ae025470d92bb1d12079406e83b704ca1d9493241ab8132008c04a82691c3506a65dc8c1f06c22fc207ec5fd0cdd0266011935b013203f478c8ef127a63c9431a8f2526b63bc478180951c4e1bb413682651e423b34161867f053e30b207ec099078e008c9ad80fd1e123adc77b83b706e2346c9e98f450cb634720cdc265058504460ad811081fb008c04c83c701fa1a9c376826d04ca176207ed35b012a38949e980fc8133008c04a819b0046025404c81b700464d6c95d826903d64d6c9e282e300d2025471a8e23093218d41b8899f1a6226640d5883b0e6602fc1e781a8836f5084011419b84d2389a04cc2691c55008e04c8e8d00c23a6c04080231d2a50547498121078e3a240f283b701ba06dc0cd93bb1d4e021c24c80bf0e6220e43bf926526de0a7432c84450531066e74a8e8d02421aac34f819b092a112474c844f06e5066e06e81e5033506de01180991d263a2406e8e9503ca3a340308e9b0102505475192d5017e1cc439a883910561dfc3b4936f1bca4ff42f0866d1d4d066e03086730cda0bb42f093a081eb01348ee409981323b740118f03059e018478c807d1d62078406e80f51e4a1f0c05f873110721d5c3bf819b077a0c1c34085a10b4e393c0c6820483373ac40f0807d1e06037476e8061059e1f0c05f873110721dfc79283c71e3202547138f1f0ada066c1398ecd04160ef493683070cb235aa0cdcf251e061a9c34f86131e4219fc1e540f59e063ac406e81e1078e3b74167806100fa0ef41088f1f033603d405f84951e2e06dc10787b0836f3c6c16781b681eb03d43d8419b9e063ac406e82910e621cd441c882b0efe1ecc0cd8306842301f424b856d24ca26fc68b8d6b053a0a248e88ef084130bb433b41b789420784030866d0b42178472785a525da09342798e7b0eda03dc0bc87f10e8e054a07ac73510561da407a419b891a1a0c3368f210bc217ec2d28f1709e64bea07ac2cf00c219b42f0924a811b0e5c046409980460f1c108941503d601f404a80991c563b8c7848f451d6e01841db80dd05163d0c07a85a104561d6c40887370f0a02fc32f936e81eb3c2475b80dd00fa1bbc72581db038a2e042d086650b4e38ba04cc023078e084404c80f5036e082412983b31d8a3804355869f03364bb41ae83d5107a15bc319862f088632920cdcec51c023aac353869f0c363ad42f78d691a32066c6bb4253a82a07ac03e8095076e03741298eed1c424bac2d0822b0eb6204439b80bf00be4bdc9768e7484a703741db81eb00fa01841298499017e1cc441c8757050a08ac2d0428583d601f406e8061093202fc39a882b0f6602542d284f31dbe386497692fd1c51094e03080dd076e07ac03e80951c6a16842d284f304561d643ad882b10221d0c39b80bf092a488c07b81588457169c071804700ca4bd410242098b1250540f5807d0dde076c2d085a50b4e13cc1048eab1d8a4dac71e806101a602fc76f87351ce220ac97687b325fa3ad2104c1eb00fa0edc06e82091c82071445e8458841307ac03e806108b2071472984991dbe02fc71c8735263620ac1e885ef0f66101a0dbc023042206dc15e8209050a038c023822b03d601f406e8061282a126405f873110721d5c15c83b700ca094c03b816d040a169c25e4253893201840f5807d1e8e1a049f4422b85723d420dbc3c70dde076c0db820985723afa0dbc3b7036e0ae47088e51038a2dec5b4819b170106de7a88e530ada07145bd40f5a82a07ac04a86ef1c4a3b6c757822b1e26018415c8f0f01ea011c07185a10b4a13cc0db85c10412094c9768e7901ee4a1c0ac42538d3e1aa4783851f0bde4c0497c81b28413021c104820b05320aec76541b380c2094a07ac06103d601f472280d1017e1cd441587b30b4a13cc76f8e7925da4bfa04cc023078e084417a845701fa019404c80830b2902660118211078e115c37786ed058a076c0d9847301ea008c1e39415013216842d285a7051906ce37682c51e02381c7568e43076e07145bd8b2716d22e042b7864907020dbc37b940281fb025471a8e231c3a18d41b8942e81eb008c10883c701ea102c1e982a5282a06cc07e8ee888af5054355869f08ae3b6c777935d04563c4c4cc8d311a361bec0d58e3b1e1e20ec1ae876725da4ca47834211a7d608422cac0e3019511ce755872d1c81102e205828481eb008c1e38ed9081603d2108c0230d561a7c1088f091dee0dc41aa83c307663292226c621242506de03281b684230844011941503d601f404a83c7089a388476c8edb1d5601940758371076e03744c08d1b1a2e11242b680bf1dd21cc42d088390b4e1d5c1018205038607140b68e5d1c82013c03b444d80460f1c108941503d601f4030840b0b4216942d385b7051a11cc1b8820f0b2a11342f58ebb0766346c2238d1308fa3acc336842d082a3b0c2fd8eb48bd701841db80dd1a36) (ReplayFast.packedGroup 6 0x15ec4c0ca2f1293211450048bda3ea1b7245dc31b06f52126040807b1091201e3cd8806909b0c3c1e14849895a11aa0e6c07d00f60e240fc81cc908f0fac2eb4845898615da420c2eb075520fe03087b5260649cc983883d801206ca41dc08109321cb204dc5850136032c41cc08303b5111633784449067014c053482ba5661caa414c57f03bd209e02380a69047041c0de481d8caa1222409c0c50ce5204608681bc901f1724019460982c605ac28581a2851f0a7c106828e8c07180c30486b29013160c379480387c60f84359480187b610023ffc1490ffb160c0ed47fb898e13a23fcc6a10dc11fc6190833c8fdf161411547eb85aa083c03f92ae8fc30b941e747df828a0534081833c8faf03a495247cd81fe05aa3e5c5e106dd1f1e0b2802f23e11f0e3d683748f830f5c8f847bf88161ef694282508f77145c1b541ffa61607fa3dbc31b06e91ece23380968f63194483847af8a2e47c23d6d26326811ea61eb850923e11e9e16785e50cfe47e40d947a589fa05623d1c72d180d1e6617986748f2f0f5c0cd470f81fe058a147c2cd0e1e0a3a3cac40d250a102a3c7c3ad07451e060f081c30072084223ec0e708fa02a2129c07f053e083412943dd830a01ba1edc3dd07b61aca3bfc06f2502102a3bed31f0df91de622d87778e1616ba3bac6f708b51dce26183ef09a51dc602592a48edb4c94206435b82ea102a1a9c3530d4a0d6a3b4c0dd253d094e16682528ecb01ec966476380c249b23b0c0611bc9086e035821a8ebf0124952475b85a24dba3aac06326511d4e30e91fa8e9701ac1e7474983c64dfa3a2c1e326f91d0e21a91f280df0174037424b80c2092a147c07f051d06e603e81b8880f018c203424f80c2093a128c06104a1056602f815882a7017c0a9415580be05520abc05f02ad054602f815088a30204228409780f6025a39fc4ad23690ce635c833889af1adc26b44db8d6e136a26cc6b709b1135635b84d4852701fc14944d38d6e134a39cc387235d1cde41987fe8e6b20cc3ef445990821162399c8410f8d1cc642087768e5f20ac3ca472d90724eaa208c83908211c663d787ac8e2b1ebc3d147138f5e1e3a388c7af0ef91c363d787548e171fec3fc47098ff61faa383c7fb0fc11c163fd87d68def1fec3e646f58ff61ef2375c7fb0ea51a7640e88088cdf20744004667903a1f2a32fc81d0f75110e42684428c6f21344014633909a1ff2318c7f1102518be3f887988bdb1fc43b145eb90221fba2cac8110f2d15be408875a802720ec009447790761d82239c8490dd5116e42386ea88b320fc3754457908a1baa227c8290d391116413869c8887208c34e40138e12004a208c7050025084606b805d0421103e1b881eb05ae0e7a206c0611a79102e07b805f25550f56365924287a7021c90a43cb810e4802056c083015902a604180a886e701a48e1426180d2098214dc08705350a560438294852f021c14b4299810e0a621b7c06b0819058e033816282d3019c0b4416b80ce05aa053c083014d02ae04180aa82cf019c0b3416580ce05920dec08503790dae035840e86bb0f7c8f8430380d246e215ec0951c610aee04a8e2c8573025471542ab812a388a152c0951c2d0a4604a8e26851b0254719428b808e038c952428585e6032a129c771051d08ae32886f284234d6403741bf903a1de20dbc1b7038a070c7f141b7a01a071c82e41b585a203741db830083631e043b941ab804200bc206419b80d6104207dc7f10f5102fe06c938a81330b6c03081eb03624e0a022c76910561e92011c0950d561a7c3768023034a497c04c83c306ae04840228e2b1e323c241d98ca5017e4d6c77b82890336023205fc0451d6e011404c8f091dc60f0c355869f0046497c1ab8e7f1e320ecc652895303de017c16881a50242037405f8ef70e760a74961866527d63d1205fc71905121c4a046cbc7072e2f1203bc2f1019501160408023034a1aac34f925f06ae048404c83c304a601141558eb11e06017c0f180771dba4d6c132845b1de23b3431a829f1e4a0c0c9614077877a069415581e300be020409082cf197e329422492c3053a0a2439d8ef0808b008c04c825301020694355869f24be0d5c09083c307aa1124022935b04ca116c03b924f03de116c0d286ab0d3e497c1ab8121078603c408080bf011a3aa472c83b3256d02360f7805f011902fe0f78eaf1d9606dc73040778102497c7388e7905160edc142404580461aac34f925f06ae02641e18253008a09cc03b408d81ba0edc93280bf194a1cd4144882b1cbe1d0c0da4077a4be0694090808d282a03ec1ea84490422019404286ef0d4e1bb494781bf01e204040ef80e301461cec2eb847d00ee05b40d581ef02a24b0411541ab835639da022c3c724be1aac34f835d0102069409083d50892112c92f80fb282a0a2c04281bf01e204041468eab1d52396410580450496004c38a876c851b02140df8101251e07040f7941524be03ec14680dd076e02fc9328731053a20e439d875703fa05bc72d829f1cbd0a3607d8edb1cc23b2c105928703690a2e92f8e711cf239cc0f280dd076e499414e829f0e7639da129c0951c4e38941688252850b4d6c03189cb1cfa266c23b4253a4be02547128e0d1c3238740f783b7265e385c079816f012a497c70c805f01024a3c0e081fd0eb2)) (q (ReplayFast.packedGroup 6 0x6b40fc90be823b396c4b2802702c638fc0ca819302d6154c2ab850b003e25340b68089010601e4042896b117221644ae8955035a07e41c9839520963fe486090c71f0a047424b80cf24c1396e06383ab078938fe71f89649c6b38d482d81c7201538fe013816b1c7e32b400f8e5b129938e671c90be9cb722e44ae81ad0a82020c0428e5b20a9397613783c89cb743140e490029c7f031c1d58e3e9cb3187472bc23d04f9395632489749c8f12f42434e3f8112008c01381630de60f143218e3f0272392271fc96502261ad400f894d117225744aa8383035a130c22d86eb0e12072c2b981f90b1216ec4b5409b8b1a15ca00fce470d6a009c0b18e3f02d648a44a680c7003e020c042809b1c9e075c089895d12d6255c4b284c30a7a135438289750112021c0428647088e44ec86d836d08b5394e37881da9ca3257429e896a9c9f020c042857f03b539264aa8361121d391e01381631c7e05ac722cd6912fd390638e84d49c7f020c042819303ad38f60e481c320012dae5b588429c7735dc2694e39a09e07247fe4e35838607147ee4e33838e40424c7c58d131d38c60af84c709d2478428f47c38c92198422c884f1c49088e32482890f85088611082230d6538be3fa85b09c5b01fc166873c87a312641e885ef080d03de07b8e0e9c57020424b872c9c530b6c0f993069c4f04d41a14e258d861bfa425c84b1059388e2bf854f098e48ba710c46308be3f7a70fc6871c3b1c6c41a417d9fce05f47e747e58fca15ca70dc0550291386630682609c2f1c2c22d4e15810e0bac0654e1381e603dc7e84e11821a493a707c05f26e9383602c80329c171734704c6d10d6506c6166830103624d42703c5dd0ca2194c0564e05820e05aa701c50906d5380638488550fd21a7432d86390d2a1bf26ffc2bf01ca02a26f2c2890cb644da6b5c5850146077a50dc3bb143534de52385910f9e34968df86fc994f15843734adb8b7616fc2be84ba94db15ec6fe4a698afe296a523c4c10a4e1352517d25d0dcd271e26089c69437149c2c88857140316c44f0c70b10a9271e293885709aa1f4c4284997861e0f224c5c57b0de505362bd84e8828f053400c8146926b196c37f489984860cf242ec85d145e2264523858d0a4a020403e8b730fa21fd45364899926a29a45178899138e01f404085550ab6286c50086c50b2621143848855130320c43804899926a29a403e80811132291c2aa855b143628043628593108a1c2442a8701072e265a44cc525126a29a403e80810b1a2dcc3f387d10fa61cd43fa85b10b5e07ec44c855f0ab2280450d84c3240a1b1420984fe91ff0df46b548d387be0dba42ec981022601f4040807b10ba291c47f898b140216042c189e111a628bc2548b730fd21fb4333870d08d61ba40e74a5b8ca61bca47fc85d148e296c56d8a0109d21aa469286f290bb217403c8de51a6e23fc6538387138e37f62e083c90fc20f1269bcde514b6194c3798adb0d5213a45004ca7926a29a4653862d0dc9329e6f28a5b0d461a7c69b86f309d2329c500869d0d6e115a6f2c57b1316280252dca5b15b60fe45004d3d8226298635b8d7709b5296e1f5807b0102278469e846d0f8a18dc040807f14b618f45304ddd88ae1c6c34647318e62205a6ebc0e7015134be35085d8930326045008adb80fa020456d8d2e9b7f1abc2ee4d778e0a116a56dca610fd21a74040807f0c7a296a4c5c93514d22b6c523898b0afa1f9c4f087d307de35da56dc07d01022b6c6974d77a40a286c6b4c6cb0dc52b6e51787d10fea14ec2c68a6d8b5e12bc530498180fa020403d8a2f130216042bd89e1148e12a45b987e90cce34f4235498189d61a8c49a86e314d125262c685b08af3164c2bc463d8c8a18f249ac93514da20bc3e88adb148e262c6b489e11292201465386f2929301f40408981145e0fe44a44d6b872e0de26b4ca6d105e20146b48ca7810201fc3218ca69ad329b441787d115b6291c4c58733126a020403d8d3d08da0fac4c086f29acf090c1a0498180fa020435484ef130134f63238a5a9a6f192452d4d3184860d0a67bc3f909dd29b635e8cf7148e151c5364d2f908a28ba696c6d30a45349e36983569a4b020403f86430ca227845308a5b1092301c31e4d1b898e13b268cc23d068533de35e8cf714d9345e8e782b29a271a9c3794cf7926a14942a085351402286c2bd8cad898e13aa536c6dd0c4a298251cc321068125be1fc85dc926b044c03e808100f628bc4b786e91472073c469899714da1e84384884512692e8e369815f06ad28e63a6926312de1ba403e807f145e02043f18a390aed25be4b78a2f02261ad403e808100f64d0422d87e30dd621140e78ba3140124d649a8a00994f298452d863d8cb618f2536c07d00fe0de41c8839714d9307e375845a980f18dc3e24bf1837616443fa85ae97c31b4c0af85530a392b6e2a38ada974724d44694adb95b628ba5ccc5cb006524d609f8133126a0d8c44c4adb80fa02042c685750e121f4442a87f515b616c25bdc10103792dce2c6857496db01f4040884509861f9c5b5c7d309a92b6e35e870107220ed4536c3c5138d28e634d837b132d28d617583a692df265c1c0837f11fe24d44b782370fe1272e25689bf8c9611aa407c5cb101d266e31b934085630bec1584999823e073a4c5c07d0102) (q (ReplayFast.packedGroup 6 0x10d421b91909e2b462421c918c9e2706ec26d4f11882e3eb2787c5c70bb13c3635686a10a3d3c2e010801523ae051237ac6f5106d186616d92828c2b186435086149e133f4c0f18fce9e0f002c20349eb8de619444f54cf7898e160467b4f058d9e3aea781c6bd0df93c0632a80a3091503de0f480f69deb3bd44b34d699ad218b437091ef1de53bfe26092349df701ac77d8efd883e10ac8334efb80d6019477ccf6d08263daa76fc06700ca3b7a77ac4af12ed3bce03580651de6465421b8fb69de7107c20e8fca9de301ac03380651f6e05ec8564eef8d961b82776c11b09b53bae44884af11413ba626084d29dcf1b347624ee58d963b460358067098e147a75fc06b00ce01947e28f8109f23eda6b4cebf0dc63afc6b486c90d9a3b444b64d699ad2168a771c17f1ee53b7e76d8edf03063b860bb8f649dbf019c76d80651dbb3dcc0b98f669db706240c2817b20813b660d9928502b13b5e06184bc9d7f3afc06184bd1d853b5676a912f2246178c8984ed59daa46542f291969dab179c2f791a89da3178406480c300d601a425e86752252462c2f791a49d7f18b475f8ed09a4b34943f94ebf8ab2157c2928e95243e3afc4b64ed39d9e1c02768ce9510dd3b3e3bb88549d2b1b343704e939d263a52766d22d09a53b2e44b840511093b2632982431d8f36fc19e4ec580d2019c19083589d87019c0328ec31efa05dc7c64ec3831205ec8474ebf92ce257c75b89589d7701ac0348eb98b8e185a75bc4c1246a16bc3ed87f29d6b0b3c3b14eb38a1e06540b24eb184163abe16e81b29d5b0074012802b006246ec2764eab951a2a1c1b08a829d530f6422a4ea583ca0ed494d41b98ada06e2751c3e70d653a8616a81b29d3f07bc0ac4e9d896a16f274bc36119093a5642f887f023e21a2749ce93115e046c4614e938232045c48f4e8f80ce059401380ca9d171afc36e4e89898e1b4c3594e878afe16f2742c6450b1a3a1434c86970c7249bc37e43138f320c4a742c58d0c8a38042b84e838d7a1b72740c38f1cfb193c0498e5588ae199c2374d778da614623bac325025a0d022b8c58d0ae11cfe3ba873e92d719642e28638858b195405182c492c3014c056495d8786255e17b868691df01e4463c083010e194c1c948b98abe1b8a03cc079129921663e787db0a011ec604480830f611ff608c8e668457160411547ad89561a1218fc31f1fea117c7f8431f88c61194854431d911a162c44a4091895216ba03cc079003e25fc04889650106021418e88b90ffa0c7a225ce170b610c7e18e88b912d623bc72a8381010602144ae86b7063e258422581dd022635dc523444b92d625842c5859d12ba030401580170b0a255c25c840109520fbc8c0431f92ba25ac060802b002e48c443992a5063e16144ab84b9080212a41f790a902f63eb218fc6b71caa0e04041808503ba044c6bb8e6c863b25ac0138017010a07040d6831d07aa48c44ae8873028a07dc08c904a863b25ac4778e55070202142ce896126aa162c3848ea108b5024603c897f12ca072c72788b9012223ba0e5c5551ad102460d68087010a25842d285931cfa434203cc01f11de072c46388b912ca06b472a885907021ad4044808300f2021c04284730e1a1c4438a8e81121e1eb44ba82891ff60dec866908506f20abc0478091063e0c74224844b05a207bc93447ad835a0e04113833d06860c6408987ad054e073a740ce5507020c6c73e87ac9cff46fc37f48c79c9e25aa227c44f0e0a134a0e5c8ef0396231a728c585090d231e2d383810d6a020c0428e55117239c4728895d08b61c140eb8113118d39c604180850ff9072e47783810d6a007c04380851ce239544ae847326821c343f18965035a4d544b085470396154c8678e7d851225d20e5c08510e607dc0e58173210539e609c8d189ce323bc26881c1004e005c73c832d029639c273cc53d070239e435a8e550c5211644b8882f247939e629e8e790e0a243c68c823d02260cf426d86af07d6176a73dc6af067939e61c086b51caa116a73bc57b0a9e32b273ac2a7053e408a739d0130546441a72dc0871cb639cc0e281c720b139ce72d8083010e3f640e190089ce3021c04288b912ba25944ba890f035a047c144904c9cdf0a2431d4e6d8a7e39ae26184d4918f135426189649107231c735886b023e220a735c119022e248a463c8631166046c4634e67898214b426a4e65a42e13523ffc083004e005c04287ff03ad39160d68a42803f007c013816302d639142ac897e9c8b009c0b5801f1c89398e22b871b0d091eb6043808506f63a3c3d64e618d3a1e7a72fc71f08ad007e4a6801f07220f147244e5b8106021c0428ffb217a07248264e49872e255271fc5c70d6538e64cd863a9c6b0c3c16249e9a63e1bfa111c3810445007e72d801e9203115c38d86888747191432589e8823b0474538864d1201047632286491209007e08e86f10106021c724801f1caa23bc1c9c237058d007e4a6801f117239241c186b508b611cc38a8393067e0c641bb81ad12c90e4e3848705129a047406383a3003e22e44aa8e49004e058c04180850226064c09c895d1c6a15f44b28957035a130c42283931ff938d6728896b03f243c21cace351c710e4e23284d8823b007c4a6802702c605ac0638e3f0aae259472d83a3023a021445c895512d6) (ReplayFast.packedGroup 6 0x3a0a94dd29b16420e1c59f52d3870a0e341c58b26a59b170c2eb52cb86c235c2963c45b23a61c1419884d4a583198436186fca57b130c71d52bb8662474a95cc38708b54ade7b68fd6a56b164437e52b1906a19bc2f852af8b8a19848c04b998bbe17641fe8b98a36b1c2c38387050d8a13042c891b4a55b156436586e4a533171c36892989c771adc71d52a98d6e4aa422d469b8d360ce2955c6d302be1472954c70520e14a9e1b08bc6a54307e40fa8aae80a301440564ea38d4a1b821f2c3e51d454a7e22b869d0b8a198431c529d8c92191c5d9446d812611b294dc38f07122ec25f7c38507162fba0e8c47301261c340e8525d99ce497461b529984ba185a82bd05720c607147f6529387220f0a945c4a91c2d4a262c8844aa50f1984712527f823e2db293ec0c527e149ee367861aa4ef0d8c56e52578d8a164c990520b8b62482c36e4f55a4ae35fa5c0cb811ea949be25785b4a34b242c8d28950a4db1ad435c894286f748741bd526b805e49e2934c38506fe347a933c36106c62b5a92ec3611975496e1b1836115c5496618782c8a4af0d7c58e524b84721772924c63710292dc642a86fc8ecb2dc43b25243a43a211291dc69f0de50f9e1f393b8a45f2d2c1c48c5ea447187c745521b86c235e290bc6250db948562e386290c21480632e861f23bd0bf617e8c92a3f70d846a9469b8d3613528fcc38d070a2e128facb51071231928f9c62d0472177a796c6271e5947be2578e16a3d7201440b86849b731b0c32e86fc9b6736cc6dc51e78d9218425c1c38d070a2e0a6d9c65d1b65474632d86611bd5470e32d86611b6947062c68ddea373196c3308c9aa36b134c27f84130b5d1d4e26786b28e871d4c3a151af898646bc42245718ae246be90d84d2950f047c08d8a86a3530d846aa47cd8f9a068245dc37f117546961b0897aa31714d48ef5181880a17c2320c5c50cc2190289dc705106e3a0a898c7050d8220dc36e512f8cb6477a883c3611989436e1b08d60a19f2d3c1c48c62848b0ff412285dca19b1ad435b8c7aa18f197471250c586fe0e345b750bf8bce402a842c1f91c2d2dc61bf838d16e1420e22c882f1d052e061c6838517013b967728c4707062cfa7aacb4d071231827a0c1fb15053ca608f81f920c13c56062829b005a06f2788c591241d3c2e080814a9e030dfc1c6838516d13b961c4837d16791d9662783831699034e06987649ccb1b047324ea78d863ca273ac2ff1e1527ae17f89ea9ce739d47394e2980c238a269bc6c51a6d38c62a98e309d37037495340bf859e02fa74cc0eb0ebd3a462508f149d1b0e0c91d4e85884a3c42700c65b1d0906e60f681b88f67191470040d581aa1eca70cc0ed097529be0f781508af313142bc478183021e023adc0dd0eb51d5616c8754933739dc7aa403f807e3d024b5c5851e01246e322896a92070bc470c484980fa020474d91fd1d3201fc748935b1d1a4fcc75386a70d3e212217fc0c900ce009493c806905fe008a3e4c37f0f9123de2a88ee48f9301f403f88ba85671f24537891b0f920aca424c5ef0c362172159c6b911ee212432986431206115c040807b00fe06fc333869d056611b431f822707d6170c2e285db0c522172424c38b0ca6240a3e4c91b1336420c4cd808111ee1bc4321807b109211ac52584a10f921702841c6670c8626744f6c6b906fe115a44ec2f7078d1f264cd88f70c8627b45018525010201ec25583ef08d61f243e984db240a046c50f8557113927b64cd855b0aba29d41b1889c933723dc321808100f601fc31e880b0dee12ac23548f78d72190c040807f0ca619444f389ed11ee0e2c4cd863ca0e3046c733493b85ee0f2248dc93b0ca2246a49dc08100f6190c4a084ab08d61f1431b893b20b62502833c6f7103d4176315921ea0b7020403f863c87bb1abc30b403982f603cc01c83dd02a202e4058904f84a249fc03743dd80721d1c2fb92730e4e094405983dca09b1ac41ac47cd82d21f340d141b5853e06d2823c20b04953d9602a814a9ccb13047b2852b1cc92a9e1b28361154d4106605864d1b713d9629584c10a053d7e1c6838f178538ce7af8e3321893c862bd84ea830f061c7b24f15883e3d123a9cf150ea51d0e78a8fc10e863f1a78acf211e29408e8ef88a4a0274a140ab501184160b6c125482781c6209a806c5cf0065402e35e91c10df940262fd836e87a708741e9500385b61d82800c10f249d3fe60c480d700dd3fd610a82609ee33dc40bd90469fe301349524fbd9f7a27f429889f49f7b14f42958a129d5f17bc7574f3780ce3cdc20c841f21513ede2c084ee9f0b130c2694f73897e148a7b6c20b1d69385e70b85b49ed707040de4f678b6e16722dcc5b90de53d7e0e481c320053d56033806b0b42146a7a7c1f109fa054a7a2cf45085610c48c64f45a2ee10dc8bd4f4383de18627a0c1c901a2025a78dc025002a15ec78d4f3f8bae3cf635684ee9e733e247c684131f153cde03380651ef23cd62098f7c9e2310747884f339c3a1a12798c021002a052c2ae81429e5f194425d4f2d8b8e175a26bc1bb09ad3ca632e85f08e3b1c7436e46f58dea10ea793c6b10d4a148a790c423083e10948d04f1f841e1d8a78ec2d5260938c63698e309e3715f42004f199f7a11947af4f17804a0054328840083ff07fc9c24f159e2a)))) (q (q (ReplayFast.packedGroup 6 0x50c214bc39706ed035617082968087010c06a4f719ee206140b98f7ea873041c0b154378fc62dca9a2d34503b550c61ec80329a53151c2a08d28a85f11542e483d90bb950b61c5837f17c542de85b85ab212d054e07981528f6f0dfc3db542b85d60a6aa14c36f0a3d509693c8022a8471ac419f542189de39dc27886a30d62132c8dd855d042a05941ac541f8d5a17729b1c54726c5433635c90cca7b31b149ec4bdf8b222f7a28dc5250a36367a094c235281a04a2a0ec6d128121aca6b7cd6f1991506e1eb940ca8330c6c1114aff8a8e2bfaa0bc359282b042c3595413818a0e9aa08c6491c7504a6094833ea81f1b4c3a94e7b9cf61762a06c323064a00ca9aec3f726b950261939408a7d301a406493e888fb014c23e540b984a14ec607517d8da6057c8be5409865200caa02cf8309fa3ee29aec13f2805410625485b49b8716446e14db1a0824d742a48db0a8071dd41a08323006550066628661198539562548e54a7ff1b4c26783290d654ff6262859324694fee2c191bb006604ac27550f3a6ca0d848794105820a35d29fcc15f2556146c266836ea7ef1c0c7128de10b1a37b2728c0a31ca14fd629a8ac0a7e3057c1a953ed82620d0a9b5c6b106a932ae1cb8caaa6cf4d948798361228b4dac67350f3a1e6356429d8d74a1e715049b34105820a4fb2874c3b3076a43a2875d0eb07660ef487950eba28a0ed48754d6f872e32da082cd6f0b1a35d2081c103020a1aca9f7c32906a920762c2881ca7db35346b7938d1ab14fae1cb90c6a7d3019c1d38352937f12ac4df53e78c9622f29e8c535190942a69e88d569b4b36942a190a895ef15042a68af695e315042a68af09b43150429a8da0a7cb14d46a753e38a8214d46ce53e18c3a1b9a6d2cda50a6e2bea854c529160542968548f79083e42929eec1630a3d4b7e96f93518dae4d441b28c32a7b715fc37953d98d86373a9ebc0c507514f5626184c11b81441e88383611881441e8838c60a7a30d8463c4e1f8cb6387c74151818cb246029e7c35f18f54e469c89340a79b24ec34347e58d8a164c26287e50df94f2e2b086e2896b12d406553c98b0613aa9e3c35f1629403636786b30b9a40329e2c53518fd4f0e1b28aaea7830fcc27753bf855214029dec365151d4eee0a78352a7730b440709264a76f4c9c62253b5882e13fa586cb0d191d4ece369923ea76332fc1b08c3a9cff35441b08c728bd739fc40a459b88a617ac2cd53ad8aa21b92976c6c5098a164c3f28700a5c34bb497041a5834a0762500ca010e014eae2568e169a4b34942d853a98b1a16446e053a78a9216ba9d2c06b019511a62238468a743200c0cd517d8b421472815c3ef22fe45f4231902aa73f12ac23448598982216295cc64925714e7640f85ae92030bec1c38900a73708f42ed53999c3a3a0a9cbc4cd0d654e561da9320a7270bec72f53918fc615ca5f8c53b17e248129c7c6e10dce1b2c2b2538d87de12a429d922d1f094e262c88db8903f1c2c40f538787de38ea9c1c2fb0d0d18ce3198814a6ff1b0438e9204a65b0fbc9024e6da61238749114d83823639b2605c5c70bb515c626184470a760fbc2b84bfd97fa193c3238c0a97fb360c3248bfca53b4a749968bbea38b130c8e2537d8cb61a129bcc01b006210029bbc04d04f5382634b8e3a9b1f171c704409b8986026a5ffcd8f0c8e19245ff4d8f9b1e193c610537587ea17729b9c62511794b9e9738c65070e2f0a820c54326b9303682086450c9230329b8c64d11794dbe35f8ce0a6db172c11885dca6d714ec68253678a8e35429b2d365192e14ec63d53658a8e150463953638a82337a9aecb150a762bea9a8d3271549391e04180890182391a9a7c06500ce06826cfcd9f0a76151c9a74d9f9b3e15049a8535983b238140ce4d9f9b3e14d46d8535780ce01940cf53518a5237229a7c52f1b494d362c181330abe13ac35188b8a6971ad422c534997660e1c62a4bb7976e0e1c62c53438b8a196431d533d8d8230e2974c4e925d213ba99dc6250c42327299cc6170c224cde12d8672a66b328435e920ea66715242978aaca65f189464f532d8c9e31a257fc54d0a6a2bfa995c08501060772994c5cb04494c9e99383ad25be0d7c5665327a5be3322991cac506be3302976c38525d94c7632d8f029e67111c7004c038c3a487a600cc010c8e19243228c028eef14bc3bb4de38952151c2d74c1d9e663a0a60dcc1b1bc6192460e4c1b8c8a193460d4d979b2e19243228c30a6374c6c323864918094c6e617864f1b314c6636488b8a62f19243228bd6a62b1af432e861f24254c4e09981dea6231b4412e85c70c52184a987c6cd0abe1b92985c6450c92308a984c65d0c3e1a12982cd0506c23302980d1f10c2d1a5632d86390d2a1bfa97fc62b23d94bf62a3862521054bee26185709b2f37ec3268c2e985b16449204c019802365c3278c2ca5f307dc2254c018c96193460052f78d7e22f2570c36315c14bd61b18a9ea5e70e2c59a52ef87162fd2976c38b17e52c366b7835f16194bae1c58b38a5d304cc2b452e7870a0e2c5fd45cf8da2173c35952e58b2616346e44ab186ca2ac2971cc5f070e2ef2970cbbb070e317296fc36106c62aea45ec6b511794b66219842d084245da536c55d14d94b5e2e582310bb14b5636786b2a35346a463b520da41a) (q (ReplayFast.packedGroup 6 0x168c07c805b00ce0194059819f0072093c2a5873f914a1b564c88d688a9714cc7b8424f8dc6288a01cc06700ca067c01c88850a963dc201cc06700ca067c03580690a623dc44c88ebf231e44b485c9049141e00e2108c64b0e7d033e06780370efd02ce010801501664d3c0a440b3926235a405989251446019c032836303422212059c9311ad2168c02d806700ca3afc05989670a6605ec85c40b39d7e016c035806900ce008400a8531231e44b485c8a0f042207040a181bd02da438c205874724e61efc12780b3000a1dfa108c6d500b614c403390b91d7e22440ba81e306c24ebc00182109123016c29891008dab3afc6b4805b00ce250c29890b90daa22bc0998a128dab24ac01081c1037a438c0d6891081f303e43658d6900b61b3448f40f98daa03e402d89330a6214f44e28915136e26c43698890938b016c36a89330a6227141b08924938b271402d86d51266152c29e8525004200549a78143133621fa4e2c6d512661a8c4e2805b0a9614c42928fbd244e22124e2c05b0daa24cc2a5853d0da62564914886e9267016c36a852500ce01944998a230a66259e0d088a48dab1b5407c8d6923491b5636a805b148a259c36686cb123d259e51189338da625ea36ac0f912661b5402d89670b2226da4b3c6d312a124ce1b086d500b6242c369859112491b5607c806900ce259c1b0890b0da20d4c36a893292cf01a403389510da20d4c4e286d58722188c42540f99de203e452789670b46016c36b8ebb1d8a1b5275dc6bb1d760e44779c84b0c3a3bcc7694ef180b6151c4b34ec580d601a431486150cae402c31289769d7701a403383529ccb0d8c4374a5586360dfc1bb4a4f81f224c2522c59100b528a626084fe942705ec4344a0f8bde42fa4b3c0f900b6259c4a189250b2235a24fec419230524c6498805a93231644442496781f2168c02d8967144626442028a670da225ea4c8c5911de216441d6806b00d2019c856912312f60d4c1b483910f22215c4d392b32546213c205840d0f3a22ea4b3c05b1ad224c62c8858d141d247e2c8895e81f31b2c369897b01f21b4c485889180ce01941b1886f0aa6068207cc6cb00b6019c0328021002a03e44488943123e14f49a7886902923dc2448c0f911221b4c0338065034221ba448c3630da61b2c4bd40f98da61b2c07c897a89f7047c26d40f98da6242c02d85250d9e1b4c1d680c90186019c032836312da2564437923d105e20b441b81bb237e1c2c27d81c1033225dc33a8ef5097a044c32e8db9216e3f0c2da84d501f24eba27dc06700ca008400a814b0331016e02d8a1309f61b4c4b344fb89f61ac4034806706b2259a27dd46f14aa293c27d8a4500b6284c03580670a3e148c2928589244620b48df8db890b71b4c76247258b12212a27dc62900b63c14509405b80b62914a378a5500d601a403389670da20d4c27b839125ca186c30e8657231513de034806708871abc350835880b7259c034806706a60e4402d946f14aa13cc2d18a4f0bc20324035865d240219d427b84f9232d016ea378a5500b622441b1896712620ade190925480b73dd4034806700b60adc498896706a60e444c8831b088618742f38a450da23aea221ca290a4a3dd4a378a550d821ad403580690dba212c8ef882d09f6195c2f78443148a170c96942b7945251bc279806700ca066409c856280b7019c032819900ce05b4a378a5500d6044c846805b06c224c409c8e6513f9016e035806700ca3dec06b8f7509e6216c02d85a3215a079c2cb82050eb21d5c39293250e5a4e1420682cf2132427c15b90a0945313cca378a5500ce4d3c44885390b4642e42c98a289eeb019c0358069213601947ba80c3083e12f484e546f92ce51b63168e949c83390436e546b814e0b229e5c6531e7a1772969c6d10c3547e62798fbd1412149c52a51f584420a6a0b7d1f923e9054e0b781528dcb1b2c372481d8146207294dd2d32535091632a8244a3e7194c8f9496f8ca225ba119c65304654afe36693ca8ed3017c95f4485859e1da20ffc0d703fd120e24286f10905054e0f18152a8d31dac393806f000a06ca07bc07d01ed519e11c8f0e8dcb1554372546584860b22a31c1130331518602b8400a8bf33141b28ac8a8bb1574790545b870611629f3c61f27cd51662ae85baa59b0c341e051d390861f4c26a8e3b06620fac96691d29b5b15042a38dac9b3351646fd864b1b31516632286471b35212e4258e82a8af020c0448488a8ab1b4412e945382c20d62a28c4cf28531b4c0b09428a81f5024a07544f82b60d6241cc085107151062e39350a76f22a44ea835f128d21ae1b2836110d54d46368825d2601038e07180a8a34b4fa48d251438b920fdc2eb50f1a8823562874d0e922860ef48785305a60a30f2993d3b7264e4d4244ac5470a9a2252a26c6af0d420d5aa25c5cb0462095c11253d98d7a4f62305c60b0d65136626184d8804b00540128400a6bb0e5c55c52e58da2185a8a2d3632289386e1ff935c8467172c11985d89bb7077c0ed81011c35370e9728dc31bb551269ef8022a88f13341f453978da64e5aa22c1230221510e32784a9048f16443bc4129848e04a2a20c5291ac939be2e28e6e855f0a24157543f86fa2eba9f2c54127c950f61fb84c909dd50ee32786491a911d4e3678752a517193c94554318112) (ReplayFast.packedGroup 6 0x26ac53b8e4f11c629fc0638087010a0a2432d86731c8a434a4aac0c7074e27544aa89aa934b19548eb495586fa29dc53f8955018e022404286730cb60e5c791916321ae4c7c32d87030ada290a4a6c02b06dd184635286af0c2105c630e894d253205c45184971861e44ea4b2c25d04fd25563228a76929b05c44bf43a9812611ba0b8ca3f0c3a26944aa861d243e18744d280c7147e0ea40b88029010a09844b88965072e25324b2d0d50bce432a0b8c61d1d2a031c30e89a5074e022404380290dc21b2436582610cee16944b88f33209205c488d856d12c93d1630e84251e8926960638e95075626927ddc0871cb64164821817510c5391e3288e469e673ccc2f285e322293cce89c85e7222d297614489aa9493179c7dd4a3194d6188453f43dd8d4a0f724f1ca63149229745188f3313c526964268078920b2414538828913494efe0bb8f8a973319445cc53b98ca2175a9c0c23727d93cf62c083f91e7a25ba9b5c64708b14c5616380e581ca029a984c6b50c3e397a969c38f08b14b36390806ea4cb098413b521998fe0d846ae51eb808e068a8e9c36112513ef67de8a22971f2e3c08d8b50927f196449f891aa32f0c44164518b895637728c3c50906b90abe1c082aea303013c0564add86c22b7289dc2390ca60b22896c2390ca61762893c58107f213a2891d40f006544863109180a227017402f80631ef53bce7799384a203131c862c6d302be147a85fc58d1e0542de36293bf0e01038e26086c510ae164429393be808f011c07143d9a84a0f640114be1898e2f82856ce770af6153c850c05709d1427e77484c1243142763299466a13719442ef50998b0613ba846c2db04a11a56351936a8d1f0bb414d46398c8a1a3c34e86390d2a1a4498f468f90a6115c34786fea0fb097413c50558d6e1162824d0492242178c89350498bce17948c348d591c6237c98a88d49ff703ac8f8802b01960e849664fc39fce41540e290608f0b15bc3c24f7f82ee06240c68f7e9eeb088414a4f058846109483e4ef3a7020c0223dc6f308f63862778c56f04093b860c18edb1dc13b161fb80329d7f0d2c1e04ebb80fe01f47fd41b1841a0a7c0d84ea79fb63f541298fd888c3078c0bb846102a13a8e03f82cd053e499270bc2cd060d34be0838164973b01240a44b9b87be066a5cac00b00221d8a498c5c712612e46145827682cf03fc0b34b8d99720d8461a4b7d85ee1a325b7c15f03412d7e09c83429517284ca0493b289af1f741f584d694bf08f4751833c949f096c0654a45a81a00cc092833e947f187474a4a138b9a102430b4a0f898214ac4b3d13b09a9257635f86610df91f0e35886a50a390c4e1c8881712b90a861508ba10c5a259a150ca0f17360c4c3218b7d0d6a2e7c32e86530ca22cc45ce8b870b8a284c17b83c30722431c42788050c760a843e14a138c3e19743438817100a246c2238b94941f2df42e386290c322d7a4e3c6a5067926de4db8934927f117c342461984ba1b44309867305ce0e841e143138c320c4c11e8b48926709741a943138c322df41898b9e888b11142f84313a18a0c4c5d086bd06c62d7c545893f126608e4118823f166219344e38391141e098c1e04a0f97420d8c5458b5f0d72234402d835327e2056c5c8803322862e346cf84c123a5271e35e86b913d124fe49f8629173524fe1398b6f06364314113893f109e21443c5879b0672488c0898525033e057c29a8b90927f09c449f49679d2a2d7a189c31304e21b8434f86cb0de6259c5c84313a0ba2e6c32e83c306261bcc4b38b91138b1b2c54a49678d7218b411c86e10dce2cc435085250c9a0e2c2eb884307d613843e98ee91719186630c8b7c8deb12440f993b88c33259c5d086bd11a2016c5cf89330c321bd496b85d90bbe170c35785c70b9249545cd866d1692187c889833716be420402b803301fe0d641ab8249072217cc71289b18cde214a37ac619173e259c5d0861d0c522e6c37a86ad0d5e49545ce8b490c8a0d8c5af8a8b1362480470f89b7872222724d8c5250a6a45f45c846f58c522e6c30e8b9f126617744d88b870c9612ac73685410dea2e34189802307ee11524d8c3eb0d7a25bc5c685410dba20bc0dd8f851729264625593088deb234402d85350a822e445c684c707fe0fdc359940916bd1a6637a86dc8c332e7c499896717421af435286a124aa17642ee8b490c3a18a41f5836317362d7c3698b910a6a101490086dd201620d441681f30cbe19bc3ed843b087a3a9c2fa84b30c321a6428149678c5a34bc370493fa526431a499c65b173924c631485d8925741743168e95060609e2492c65b0d7a0f141c8893510a61c6c9e6491fa3d618e248ac059286124460fb83831c2d22be30091e0912303ac03280ca8f4b021c17480ca8e7f07c43d2454b83761ee2059c86f06be254201cc54b016600e407c873e8f7f189449f473f80b61b042c8873f241e25da39fc5910a4a01ac034806706a613dc1c888571096214430e879b0c2e189491e8a5e8a9702cc01c806900ce257c1a983910d7a016c29285a312623bca059c0b3144603e454a40b380b6164401c80b302da35a42b440b380b601a403380b30a96044c5228d69128625ec1a9839110ae271c4d3884f14121e740998a5511c206b451f454b8166093e0338065033102ce39f805a8073))) (q (ReplayFast.packedGroup 6 0x4b7499291d48013001c0048ed8860b1a0407082cb05de0bac7eb8fd920863f5478e91f706093b362048ecc9d6b01fc1078eb49f773fb424e84991f763f82a0ac4351ead503e34084bd1fc94fde0f181e5279b3f3c1a58fdca56f01fc3068fe100c617f47f580cd018a030495b8f5701d602947f28fd31fb6123c34182cd053e1c5c0f38fe91a5e106c7f352b78c1a4ada9b4c34b02d63a860849414841b0834750535d81d23d5c076932b883e3f9298fc16d02ea058c7e7478f859a0a7c3c78ef2a2770bbc89d52f1a5664b341a58fcf02f6055a966c37306064ade7f085fd24fb10947f54803a0020bac1d58e37068a0d341e9c8030d66181c1b7424d80d63854066824d1fb603a47ab83d31e2b4e2c7eb43d386220f4a126ce15049a49f47f1424d9c2a0bac1268fe70a1247c4018829a849b017c0bc824d03823c5294cc4f305ba404c94c85e51fd609cc8238fd4a5330b7412851d5801a06ca052c0650149208e4148822a2c7107c2118fe50b6e3f9a868c0ed21ca3f927fdc16d019a4e148684453876a079403f82d708a63a949b481c1081e3fea89ec2f12277087414d513980fe0b5c98350dd88463f821a7c34f21ba068a88dc4391fd543761a78f5702be43747f2848f1fc2445e3e090e588563f7a86ec34f1eae02d405e815f02da413c7f0849b1ece3fa2827ce370f820dac8f88fdf0bc21b44401803d0692413c7eb434f832a0d3a448c4231fcd1be616782d51fb61be47ec434f82be38dc8728fe521ba3f741a3834f222a3f8424e889105e63fb288ac80323e143960af848f091a3f841ae8fe2a1bb437407581a2a1bb068c7e9815f02b6019c0b680bb1fce0ed47568fe1092a12747f18fed0112032c17882ed05ce3f5c7ec8fdb041e121624290d58132434e0e08ffb837a3f42756cffb23e21f041b58ead27ca4bfc8784e0d87b6383285ec0691c6e4e140378fd5006a085401e803307b63f7a3ccc063091a020406f841b217a3f9c7f482751fb643046979307264a1e62868c5d51fa934be0f181e11f9e3f440ca850b1a5d432e7f3819526bd3b8e1a58fd68f33123404082731faa3b8c3cc8fe09dc7380c2f08601256d1e661398fd5091a02041368ee30f3142f6040841d1fd609d47ed90c11fa6037c247806303ce1cf493990bca1830b3c84250bd9fa6079c040841d1fd609d47ed80df091e09cc1368ee31faa1e667eb8fed0416404475a8fdd0bc21e6284ec3bd040942467e781951fcd3ac6136842188423faa3dac3cd0bde1ed49398eb0a11709d47ed508584da3f5a771cee31ed10c1614f8304a0b3105c7ef4f1f80fe3c7a76dc1e703c63fa476d8fce8ec70624a34856f271607f47e781c10ec601f44118fd08ec71cb43b18721000a3fe2828c07f1c2a3f62825c2510ec24a8c00092cca0930b742f7849d0cae0924201804b04e603ac7f5861510ba10849528fe7032a3f4c7e780dd03c61d82821c41d1fd6107c1398f56912312542478fe31fca02244484fc388e23f7a335c66b0c6a3eee8fe8fe2817f02fc7e74f8f9f9e05f49414f69883e3d5a799c29d053e0f4c7ec4ee385a61a04070826d04e63f5c7ea85ef1d624c943c18ee1860e3b761de8fd29db7142c7b34ecd9d5247c21e6c5ef079a12742034ea98a2e1bec7f44db19b623ebc20f917e9b63104c20c8fbe95eb36c42a0854d0a8e2bd2554caa91d520d8c1af8d4c9d5331541b28c6c9d2b1bfc35e93f6988f2bbc1c08387188d32c6661839719613a367468f8f02f64242746c18f1dc5396e06b92f09c8b3fd41404d27a812349a71ac60d06d52bbe1c2838b06fe2f6a56ac18902f6422a554caef15520d8456a4e219c4241aa719ce3320ea11947f24e3388ce117c7f14c1f81e61da2531c057029528fe1c4908493ff4d7455d49af9db63b8476e4923883e104c7d8491d8852462223ac4751d51246626392d491d324741b089ae90f72464491486b827e27fa0b8c86b12260e04474407990f628fc03c8171018e188c5318be18ce64c4251fc1710c3a188c312909d14c527fe2c1932a915b27fc1c688ac93ff22cc1c788e893f327e4295853d142d27e64fc853113fd26d625685b492ab031c33b491986c226d2482c4c10a561352478c11f20ad22a632888a883af020c04281d711be241472d43938106021c1c941b7925e22cc48e893d088e06da0e4ce331f8506de0448083010a06dc47890c103923ffa478c089010602140db9050915b0e2c45648a98b020fe4a2b487b8c4a05c2435c37f071623c23ffc86b10f60d8c48c44878c8e38ea1b6cc1f1d1905c651f8a4302e2231c15b807882e328fc0b8836d0ffe238a1b6ca3f14ee28fc0b888a912aa29640fb836d0106021c042844713e6121c85e8be113560a24484865507252f860e088a9004e005c04289470286045c825436d8112021424390c082e325542d0836d02e200ac2ff91f1098e154c5f0801f0a39300e01591f086db28fc4aa8a77018e19cc1b64487835a26aa1b6ca0d1486130c52c858d0b421adc4d58c03035a238c1b689f30ca2121a1b6c089010e4754223836d2279121e2c2853b090d300e0448087010a4344872863521b9121e0448083090e515c25083eb1d9928fe0b8802b18060dba518c083010a075c0438fbb1ed125560b8802b0c3a255437291f092ab28c44848955010e020c3298e349463) (q (ReplayFast.packedGroup 6 0x3f740838fd10216042471b85e10c0607ac7f041ab802206c47ed82e105c63f647eb81ed0ece06ac2f08f1c835707b43b3801103623f6c1718fd705c23f640d587551fc107b60838fd1002206c47ed82e51fba0b847ec837105c63f5c10782d5005e28cc14986350cc906c60d88fe103da3f5c008802f04b60dba0d8c1ed1fae17e47ab805d020e3f4400882ef1fba0ba47ec83712906056c03e82d5093a1cf43c383b3290606c4a3a8ef08bf3041c7e8801103da3f5c1778fdd05d23f641b88fdd1fa60edca4181b104ca3f520f6d48302b600440838fd100fa0b5401781ed1fd2127c2fc8f570f5e3f843e594831e3e3f6417590031fb91ebea4185ef1eda3f5482190491fc917e60ad81071fa201f416a85f91fc217bc3b045f9821604240178e370bf2086c3e38feb0a1e181e21c8fe68bf300bc0ae91f083db00bc0f6849d0f5e3f820f6c0612906056c00881071fa201f416a873d24e607b47ee815b020e3f4403e802f0f5e181a0f6c2eb081a3f620adc1071dc63f42008c01124d63f8a008c0111fba056c0b083aa82b717e47f086731fda12640138021019603340ad8fd7020e3f4416a802f033617840f68cb38b4a3fa22fcc6731fda056c7eb85ef004e008406580cd02b63f5c0838fd105aa1254771807d0ec107b603e81ed0ec10046008840f020e3f440ad8fd7021604240168e370bf217843018fe10c0a07ae0f582d5005e3c7c5cdc4950ccb49e47f145f98cee0042289c5170335103e0108027081d00460108027081e3fb40838fd103d6056c7eb806100fa0b542fc85130e7a4c1c93993030cca13cc7548fe10bde101c00881b28ccb041c7e8807d05aa07ac0ad8fd700c2144c39e9273005e19942f7819b1fc119960ad8fd7005a0a6c78e8fd88c0f3f842f790028a270424083849f093a12647f48fe11fc6144c5cd45f99fda178430386d1020e3f440ad8fd705aa00b414d85f91fb1181e08581091c6e38fa2fcc1eb00c201f41b88f1d19664c94332930682b717e412e8021004e056c207c0cd0195056e3038fe100c6041c7e885f906963f740f5807d05aa3d3c7f6815b1fca123c39e80fb081e0ed47e9440f805a103c75fc68f1fb1056e2fc834b1fba181c7f0815b02c200840138fd301960ed407680eb1d7e3d5c0c48adf080a2b627a7c06303d601f416a8021004e00b424e873d01f61e1c7a78fe5019603b47e98fdb1d360ed414e840f28fd3d3ea338f688c0f17e4084810b1c6e0d443598161005e181c0cd45f9821604240168e3704c217e47f0860f8c0e183c359460585363f622fcc021004e032c2fc8f5728ce03ac7f245f9804e008406580cd1c6e042c084802d04c218147f6849d00c6041c7e8807d05aa17e47719261084a00ec778cfeb04ce3f52771c1e11fa517e671b816d02d21b3c35985f924f9182e7ea826724f91086010802701d6032a16ac2d508423fb416c935b1fb1108616a82cb0042009c01680cb05363f641668fdb0ce24adc21046058c0a182a16acfd705aa3f64165802d05353abe02f80611dc63f3a27acfd303c60542210c2631fa9003e7eb820b1fc23abc3b5876f264a49cc2fb87ab001e10847f484f509fa4242210cfd71fc2082c757876b0bee4c9424e82dd02da01847e983471fca521c2108fe7032a34bc8fb8fce8843106c7f0400f893a0b742f7816d00c23f4c203800b001e10847f483471fca521c20d873d1a5e3f9a210c16d1fa6079c7a793071f9e03740ca8fdb1fce09d42104a4f886e3faa3ddc26b1fad0d1e07583471fce16dc25e4347849a3f84210908b04e63f54075824d1fc23f4c06e90c104da3f5c1de83471fda4cfc7ee84bd03ca40442d38ef10ed50d1e7e983bd041603740328eaf0ed64c942b7878329020c1c7ec940f1c2a169c7ee81e5040909367e98065049a00bc00e83471fd609d47ed87bb23ba293c0ce8fe7077a145c756816a8f7709d47ed83df1fc602041eb8fdf1fca12343dd84271fcd3b369278fd08f7743047e980dd1c0634bc2fd86011fda3f5c340806127450d1e12683d71fbe3b3412683e1005e3f4c0328e37149e3f9c8098fcf0f76145c0b58ead1c160ed41a38fdca027093452780eb003a4a940a7819c949f14247b3424d80ca0dbc8f885091fce09347eb86011fd601e42198fe501d6293a126c36f1fa64a647f2908d20263fac2fd8fed05ba0932809d08d25323f947e98079049a0b2c16780a51fb509361b785e123e213cc28b8fcf03c6404c7ee94871e3e03dc7ec824d1fa142367e991f10a2e3f3c0f184f306de178405e87bca027404c84652999fa647c428b8fcf03c613cc1b785e100ca03ac94c8fed20123fac03c80cb02ae0bb43a38fd9291349cc78e52999fa63f3c0f19298a90f037c7e9548589363f8424f84971fda3f8c1ef9008a90703747e95481859a0a7c74d547f852a3f62a3ac2d328e9036606c9384a8fb3f7c8f08fe09e6703641d982d11e663bcaa3dc1891fa551e624e849f09323f84a3bcfe9230e3f8aa3ac67f060d51ce8ed8fe2a8e310dc7f2546f883e3f82a33c26d083a3faaa2bc20b05b6092c3b593250bee47de983800702a13b362148fe48f7b1ef40ab4e2d88620dbc1eb8fde8cd7019404382ed019518c67f68681092603842f082cb09e63b347e7805f03de3b647eb82e91fb238b4318866a9db307bc02f8009260e) (ReplayFast.packedGroup 6 0x422c1e790c105ee3f4ca4384a100220f447f083bd081605b40ca824d040a3fa42df8757092210841ae816b1fc638ac75783c1138110867e983bd02da08143ab90c105ee057c210872d00c24212210c07f13863f64207c8410781102e7e99487094200440b2850f0a2e3f9c7f485bf031a1244449888f252d0f467e987991fc600442098fdf00ca0134a18848f00c6521c71b83bd08363f9c0ca827302ca3f5428885071d4608847ec43cf9fa600442d585ad21963fa21b8c1e71fa50c160f881f327990c06701815483fb0b5c795406d9fb23f6c1e78fdd076e06249fb948300ba01b400883c108a609741808acf15be0dc47e881bd038207f43ac875d0e5e1e1c1828368879f0b3403f818927ee520c036801106960d341a283d11f9e066496883bd079e42f412e889a879f1c8439392b30ade055c10284f30b4e163c2d18fe8852b3f6c1de818927ee520c0088087052a3f741a5834d068a0f3c7e7429584ba3f6c205885d04ae09641de818927ee0174036839105a20f0414a8adf053a06641a792c28817095c12c83bd0312520c1e88fdd05a20a5414e8e9b1de61e0c7ea872f04ce0da43118fea87a30ef40c493f7290601b4008834b069a0d147e78199259e1e1c3178369060a28c41e7d0bd0e421c9c959856f08160f368698e5a860b0ef4a418e172902187c7784301869e066216bc1b901da51c216ac78f1fb1086e7e781ef1f1d06c6211842f28f903f60d880fd1fd507b62ea827681fb204c7ed81ed1fce0b5416b80cb010e3f6410d80fd1fad0b5e7f3806500d643747ab421b9fce0b5416b8edd04350b5e9bd8f1c84370b3ca41821a85ab520c16582f305da0bc47ee8fd91fae0ecc206821ba64a1e0c180829f1faa09cc7ab842f08463f7c7f083d7201107b625e8fdb290616dc7f48fd3290a079c10d8fd700c207b42f0867105e60bb47ee8fd90eda44e205fc0bf1ead086e17880fc83db0ef4a418061059e3ad43b18fd90cd63d5a0d8cfeb1c6e03b429082750bf63d5c7f081ab083211ec7ef41ab897615f425e417d9eae042606b8fd2820f10947f040bd80ba0c0c7fa8fd91faa01fc16b803b24c102d67ab80b5017602f40848159020e05e617383ce82b300ac04480791fc63fac24a90091fc104260348f14820f3f4c7ab8fdb01ee041c7eb85a10b6e19d430685fd1e0a3f82083c0b5017602f49c540f785e21d147eb4011804e008401780111f9e03dc7f08107093a126c24a848f1fda3fa47f18fe508aa16847e985b7096a3f9c17882e702f23f5c7ed83470e8a3d5a083c10702fa103c08480111f9e0b540788fd303c606aa083c109020e3f5c07b8fe100223f3c16a815903da3fb42f78ed91fba0b941758fdb1fb20c1478e8fe50ede1eac1e883cd0361056608481071fae03dc7f080111f9e03c405894831fb60b9c17081591fda3f643a385ef291107b608480111f9e0b5407882f305da3f747ec81ef119d042627981091965041e0848fe9020e0ba47ec807f05aa0b8c7ed948300223f3c1778fdd03de03c47e994270355041e08381ed1eae03dca338fe083db03dc7f0841f020f04247f4840f01ee3f840088fcf0042009c7f28fd30196078c0758f5702ea07b427984f9020d07b607b8fe100223f3c16a80f11c1e020420c81b19fc6476c7ef410982123f5c0d882ef00223f3c0f880f71fc213f416a80f1081e4b740f5c07f22763f620d8c1091fae06c4a418fdb05c6103a0dcc26b1fd506c67ee80f71fc203c40088fcf0e7e4b140848fd703e213f402f82d525ba44e47ec82e902f9043e2f08f068213043c7ed80f71fc206c47f685ef021200447e781f109fa0b54078840f00124b72084c0f71fc200447e780f105c23f64084873e8363043c7ed80111f9e07c407b8fe109fa0b5407882e7081e4b740bec02d00fe1812087c0111f9e07c407b8fe109fa0b5407894831fa6043c7f6817d035705dc707417d805a01fc75f410fa90600447e781f101ee3f8427e82d5021b17bc085c83f172a101a083cf671fcd03de0088fcf05aa00bc00c91f106de13cc2f0810f1fca03dc7ab842101d63f4c95281e304b605b43de8fd681ef041c7ed802f23e2133c279836f00223f3c078810b0a123fa40f881590bee05eca4185e100223f3c16a8e3728d23f5c307860d021a3fb47e8849f01ed042e0838fdb290600bc1b785e123e2133c2ff801105aa3f9c28e817d021617dca348fd70c02446a083c10f1fca0084013810701da41ec7dd410f805e47c40088fcf021e3fa42848fe7282a09340bc8fd282b73fa42848155886a3f9a087d487005e0dbc2f091f1099e13cc0088fcf05aa03c471b81f109224b7403e80091fa23f5c086860e821700447e780f109e614240be8154820f00447e780f1005e041c17182e505c23f5c7ee8fd923e20dbc27985e11d3e04269428f1c820f00447e782d501e200bc01080271c6e032c3a580a5019a3f947ab8fd302ea078c3b4807d1fa20434087843704363faa008c2d501e200bc0838fd100fa00440ad81ab1fda0b9c17982ed05e23f6c7ee8fd91fae520c1b880610212042c7f085131fd249e47f181b9092e49d2085c01103563fb41788fd705da3f64206801103563fb41788fd700c2041c7e882e71fb6520c0ad807d05aa00bc9928b9b260d042600881ab1fda0bc47eb82ed1fb20b9c7ed948305e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0ac828481ef03d47e780bf1fc201ac02f80091eae51e47f681091fd2125c7f192c901ee3f4a084d4791fda03d47e780bf1fc200243d48fdf021202d47f24109801210ac7ab40f5817e3f840048f570022042407a8164821302fc7f080091eae00441a7816b01eb143c28b8fe71fd2124424f8fe51fda10e407e40bf8022042405d80bf01ea13cc0b2834f02d504260be8fe500123d5c08484231fce3b6c7e9410980c23f5c0be8fe5020e017c16780091eae520c00880bf01ea13cc0b2816d2095041e2f7810681eb042424a849b1fc603d47f4410982fa3f9402f80611fae0b3ca41810b021a041e2f380fd1fd903d60be8fe500123d5c20c91631f8612e205fc05f00c23f5c00480be80c300247ab80611fca51bc0308fe500123d5c07a88af21c903d60308fe50012293c7ab406180c20ba47ec82f11fda017ca4180091eae03d47f5867f020e3f5414786351fc6476c2188fde820f03d47f5821500123d5c03080c700d200442188fdf00b200cc1eb810681eb01841748fd905de3f741788fed00be03d47f0860111a63f8c31a82671fb2520c7ea83b304a503d607a947300c20ba47ec82f11fda18d407a82ef1fba017ca4182f70baa3a9c1db8fd281eb00240dc8f5680c301a49648fe301ea01847f040f580d2032c01580791fd618041b7406180c23f9407a8fe900123d5c8b184bc81eb01847f2805f00123d5c2128feb01fa3fb41b882d3290600247ab805d10761c841338fd528f64e12030c0091eae293c030817d1fc10186300807680bf04247f28fdb01ea01ac030805f1fd609c41358fd51fae06ac39092a3041a50cc7ec41ab80123d5ca438011270a10d40b6817b03fa3f9a084cfdb01ea01ac030805f1fd600247ab80fd1fda50cc7ec82d904d63f5c107827103663f54951803b0e423fe47e940f580be3fac3dd80f51fc200247ab81091fc606ac0dcc4191fbd06ae23884ba821300247ab81090102017c07a80fd1fda0b747f0849d00c200247ab84bd22c63fa47e981e70ec103d60dc8fe080c3017c0048f5700c23f5c07a8fe10bde3fb407e932a81eb06ac2f082031fca38648f088d301e9080e0048f570bc2080a0fec3d11f9d06ae0d58fe500123d5c2f081fd1fc2080e8f090e483fb06ac0dccfe502fb00247b44179a63e3f4a07ac651091102962f6872880ef01ac4a680ca80c306e402fc0091eae01e402f81fd1fad017e02f80790bca179c7f68fe105ce4e9202fc05f00123d5c035810680bf017c7f680790c3a002403080771fae1854a1980cb1fb205f4172807f1e3a3f7499280091eae10c421c8fdf1fce1ea4a3c8e291fd101de0048f57020e00247ab82e300f21d2ca38406180123d5c08380091c5a3d5a02fc07900123d5c0bc9470801f4da47ee400980123f6c1348fd7001e3fac03c806501d23f4c0089433014a3f641728fdd076a02647664009801e3fac03c8fd300ca520c0048fe501d6017c06582cb00ee3fb407a82650ee23f5c0b680610bca0ef4229824d28ea3fa43c18787093e4c9441e873c81eb003c7f580771fda19fc03c806500123f9407580cb0596520c17b8fd31faa03d47eb87a505de096c1e08fd905820ef4229807f053e0a3c47987170cc62fd207ac00f1fd619fc16594831fa6179410581b30f4e4c9414f87831fb21d6c1758fdc80ef003c7f5807900ca00247f280eb01960bdc17882791fa6003c7f5807900ca00247f280eb01960bcc7ee81e5076e0bc47eb82ed1fb2083c008877102da121202fc0091fca03aca41800f1fd601e47e9806500223f8403b805f01ea3fb406582f105da0bcc7eb8fd91fba3c741db81e50ed615bc86a820281eb017c7f080091fca003c7f58fd30cfe0b4c82c80f502da0d1c7f481e7060e1e14267405f8b4e017a03bc0eb001e3fac03c80650bce178c7eb80771fd9017e0048fe501d612f2004c00f1fd63f4c0048fd7077a0f3c7e781e302ee017c0078feb0d06520c7e9840b040a1d743c38e170eb60c247ec8fdd053a08741e5440b9fa616ac1268fe8879f3f4c0048fd7077a003c7f58011079e10840b193f706963f74168840b00bd10860078feb032a1082004c00f1fd600440048fcf083a3f84759842188663f9a1e8c50f02c90c1ea418ee08013003c7f5800900bf10747f040099fa6078c1678061001e3fac34194830012017c7f393a3091a1244a3b405f801e10cc7f5400981023f8c7e981e3059e0d7446984f30bc20022007cfd3001e3f3c02f81e307a23f94a43827504da09cc7ed8fd71faa05dc86083bd208e1dac99292730bee15bc3c18151099e0c1c00384a70e790f46845861d01fa3fb40078fcf1fa603ac0bb83471fd2127c1398fd503c6017c0329483218209b47eb904728ae4c947ee9051260d003e30e800f09e60f447f2827301fa3f547f684211fce065428780f51fc209b47ef87b51fad108630e83d11fca03f47f6800f01d610847f4845304e63f547e98065031a16a413a8fdb099e1d743c394811fb21bec70a8fdc899f520c84e44219fa60d1c285842088a73f4c0f38fe91a5e0d1c210c18d1fcd0f467e9801107a20784766400f802205940078fe507a23f4c0f381e11fd23f44411859c801f10847f081951fce187413980fd1faa3fb4758800e884300440b581951fce05b47e98065049a3fa40f383d11fca3ab41de908a87a3) (ReplayFast.packedGroup 6 0x3f2006c0111d9a002c7e7800100be030c37c8fe500123d5c7e98175019a1dfc01e803b1fbe3f542ea8a4e800f00041688fdd059a3f641698fed059e3f5c05c800b1f9e017c06680c100123d5c0088e370c1a0dcc1a2834d274205ec27990bd25e21c82000c0010012017402f80ef001a3f8c7e9800f1fc2002c7e78f5700c23f5c003872125664a8c1ae88d309e617848ea8748801b002c7e780090932125c00640079fa601847eb800b1f9e00247ab817500be00d4000800f1fc20334037800700063f7c8f087c10bc213cca3485f70e9101860048f57006a00040078fe100c23f5410a826712063fac7f694790c0d01860058fcf00123d5c0ba805d1fb600d402f80cd018a4e14394878700c23f640da878f1fb90186394878700ba3f6c01a8001001e3f8402f80cd06060dcc3008fed1fd619fca3a875b075a4f5c7ee405d800202ec0058fcf00be03340048f5701da3f9402e8f14806b000405d800b1f9e017c06680091eae3c540078fe10176002c7e7805f019a00247ab80351faa01747f280ed1fa605d49c280f5259e01b43908e130f0e4acc0ab84f30bd23fac0308e351fd9018602f805d1fca03b47ed8fd3001e3f8433f875b10063f7202ec00f1fc200247ab849109263fa47f6860d060100d61318fd300123d5c14a806c801f002c7e78009091e127424d8fe5001b3fb405a8fe88003002c7e780091eae05ec0078001001a3f5c0f5805f019a00247ab805d24c200d401e803b017e3f7a007c00b1e1100360058fcf00be03340048f571fa6078c9c5400180be03340048f5700ba002c7e78fdd03de00049839325258a1cb43ab8721001e001c7ef80611fae1d8412580bd0bc2003420f8e9f1fc213cc3cb4061801e002c7e78fdd03de00247ab805d00be0334000872d0e42001c7ef8061006a00ec05fcfd5042a017c06180c100123d5c008803307ae099c93e8fe080c3002c7e78fdd03de00247ab805d00be033400092da800f00247ab803d00c100060078fdd00163f3c0048f570002001c0308721256605ec537406180be03340048f57002205e4037400f80163f3c7ee81ef00be033406180091eae00440308fd7001e01fc04080071fb23f8c10e80bf1fbe24547ea8fd302ea03d60a89281270902fe02f80091eae02fc7ed80ed08563f9205fc00f00fa3f44003800b1f9e00247ab80111fa60edc7b593ae817b002c7e781ef00be00247ab80111fca03b47e98fdb06b60edc1e6400f80163f3c0f780091eae003c9688fda801f003c02f4061801609241a9400f80120b5c7ab400b80be002c0768fe5001e00247ab84351fce143ca37400b801e01847f0850f1fce3f6c0058fd7059e00247ab805f019a02f47e981b10ade062c2f09468817b003c0308fe10a2e3fa42878fe71fb600247ab8fd30316079c2d484ce80c300247ab8fdb00163f5c00784f300c23fa4285889080c30b3c24d837100be03340048f5701ea042a005c0611fc200247ab8fdb001649f40048f570022058c1a58fdd0766017c066805d04ce3f5405e8fe726be3fa424d83051d463f6437d913d1fd902f60048f57031e3cca030c0110016058c1a4800f0da638dc28a83d28017003c004800b1fc2143c0d1400b82da017c06680091eae002c39093850c15002e007815f02da3f6c27980091eae01847f4800b05a60b347f692cd1fb1002e0048f571fb6017c06680c5017a3f7400585e11c8a099c18182d51fa9002e24d929100be03340048f5700ba101c00583710e5902f624d929100be033406280091eae01740f9872d021e02f2030c00900221822007c05f018603040048f57002238dc0b58165001e3f840308fdb017e3f5c1a5835106923f7407b8fd5042a38340dc40f782da00247998f56817f003c7f080091eae02fc07ac107265502fe0308fdb059e00247ab800f1fc200440b2805f083209442128fdf25463fac3908ffa80c3003c7f0935d00bd003e02f80091eae1f0400790d101dd003e008816502da05ac02f80cd018600247ab8e3701da413c7ed91f106d61be416885cd0da2003c7eb405f80be03dc7f280bf1fc2002488b8f5680bf017c07b8fe5017e3f840048f5700c23f3c0f8815a80c303dc7f280bf1fc200247ab850f02a9017e07b8fe500123d5c87280bf1fc20f5c0308fd9010e03dc7f280bf1fc201ac02f836f1c2a032c8f88fdd05da18c2030c0f500be01847eb94830fd503de07a80bf1fc201ac02f80611fae0b3c0048f57290603dc07e807901960bb47ec81091e3e1784716410981ee02fc7f0806b01fa01e406582f3021103de05f8fe101ee17841b5810d02b20dc47f441598a2e3c2207bc0f71fc63fb405f8fe100d604340848e151fb218d40308fd7041e03d402f82cf00223c743b38a33286a0a4c25d845d08a206bc766410d81ee3f8c040810d00be01847eb82cf290603dc7f1808100123d5c02e80f5017e3f842f091e106d606c47ef8fe7007a143c9308fcf02ea3f4a086c0f500be01847eb82cf29061d82084cfdd03ca3f4a07bc0bf1fc2234c2f08fed01ee3f7405f8fe106ba03d402f948300c23f5c16784f31db23aa47e740f7817e3f841ef80f500d600247ab805f00c23f5ca418e151fb247c446985e123b63ad47ef842f1fce143c8c38fcf03e23fa207acfbb00be01847eb82cf290600247ab80f501ee086c7ee80bf1fc2)) (q (ReplayFast.packedGroup 6 0x327c3368c9906d6197431084050c5a4662107c6b716d504862ad84ea817b083c55981210a9a02f2090c20f15660d94630893d12720af41a584a70242123c35a8589079a2d346458c4f0eca102a1e6c93d1272083c559836518c20d2c2538c41097e0f340b08c8b098631dc79090ad02850f361e68c8286970af429280bd0a16320c1a583cd898a322a1a5c525017a053c35e82bd0b12327c2808707106e485a05ecc41069602f4499933f26210d2e62082bd0b12127c64f420f8d7a0af42c48c9f092a31dc1078525080e155c4168c83265e126c8df84c110960f346dc83911882053c24e420f892a31dc64f82bd0b1224e449e848d190631041078c99017a19741a544a78afe37f2246c49518ee14ac246849b857a162499788311095123624a8c770a56130415e858918c20f340a78c41265e12321e6cc61057a16241e690b6892b126c620855d0af624e449e84c7041e1254880449f9096402c1c8865d093b0d4c12e8c988937169415e4495a3c213a2246c84b07220ed4874835304d6440a238c133034510862ae9226881706b49c843b78afe17021b9c4c31cd615cc0d2c11303490dc61d9871e857b327c1b885250842328435e840b0dd219343258bbf18d215f415e8c830a9e31dc90b882f037611c42928c8b1cd6044c6b542bd993e102c3258c690c9a2efc1b983b7057a123a205c4211942327c1db83710a4a39b464c840b1d0620d438d848d0d09102e205842186e2156c2aa8c77092a10846308c830d6e4d1c6278c8b072e495a24cc6ff24221a220aac6b702a9108624a8c6106e2155464186c50ab631dc1b98ab3076e327c37486430c9a192c5df8c69189e0e5c15e91d7169a07d408c8e670f9e1f648df871908410af635382451916164c15e91dd1e8d12561b8855519060dcc64f8499092a1934325848f177e31a435386ef1d3a091464592a50b260af224ccc9f0d8a20548df848510621bfa24acc9f092e0edc24a44978c420f4a24ac4850d09123e64f864b246e15f463444858cba0f4e82e8c9886e30f4c1db8463169a121409083731566327c35e848f06e248dc64c854d1cd90dc62318b4d076e12141b8448f8af631dc6458545098604647204371891e0e3c1b8448f993e0dc432686b51cc6123632b9311188112169f0840a88c715fc2dd437386e6320c2ab846327f23102231cc412556057c8e4440ba65e32821e7c56106b50dce620837318d20f3c49c893d081631842de8463078911c6090923720a9118e1d084b488a71ba45be83c888171b1495f8ca1081620b48df83cd193e1bfc8638c9908a3195c98844218dfe19ec1df440b8d8a327c29a9216880f327c292921687a70d6c6504373879e0d3c2dd837318ed0f3e1db8c9f0de215ec2bf857d18ee2d3463483cf18c2192c35b83c905ee0c3c5df838f05da39f46ee822707d618742ef43d18a821dca1e7cc9f0afa31a4325857b18ee1adc645857f169a0e249a091bf079a495c8638c83193231042bd8c770afa31a41b98939127a083a1e6c397189d0ede25083b718d215f42de43cb871e193442143b78956327a1b9c525193e15842ab8ca119061894898932c86e3002c5df436d8a9e16ea1adc62d0dcd0d4611881b0869f15eca2c434d9f0a322a090cb4d0242313c0d68c8a8697150480543498d8a130427f870716e10d1e29a88bc81df03bc8c44345977e0e0462743098ca60c3c94a43078c8a387a182cc43198e0d846884301860237e43308dfa8603196c32e8df685e7171433085f285db0e3c04991cf05690ba632792d285bb17ac34242d98a6a2bc216bc5c725a90b5628f80ff27b90b3602b84e52406052214fc31b06fe0ce214ac55b0dcd0a4e0238198851f00343094285851222ea133c81b0e05098e08b811b16f1096e12d8b2706fa2c9212dc38707022da2129c38f07062faa128c06b283509367d684631f55092e18f90a6848300b40188b9926f108760ed804f03b1086e144806c842b09641d093f0841f057c369825d23920d6428f86ab0d5e1024a0e80730341083629a8405256248f2105c57b027213ac35884c9099608d41a042058c7639841ba4203901e090c02f41fd87060db2037c2430de201bc0f7cdbf068107ae367825d247e4fc40af86b10d561abc28f94130812032ca0e82e500e6012c13b41b9995632f20dac58d1a4906ce29e88bc8363203c2ed41af895a1a120d5c4c709924d420c5d40d0681061e2ed86af068105f61fd8fb680970154025819e82f31ad472f41758caa0b220adc57b0b810566325938682af12ac731415582322daa087c02f003a050a086cc31184a12b4602410b9756045c6514109821241140c28f7c821305cc0bd8f6e820f4ea46ec40fd81fa424c0bd8f9081fb06240bb8f8081ef1a8c358835681eb10142fa40ef9b6210ac7da40cd8caa12ea05fc4470f6615d205ecc990c3e327a05dcf7f1d1902e62639126816b154c656406f87ee0ffc273940280db19149a140618cb21884342405f8ca6177202ec58325d100f61c08c4a806b09040a0834080231954728400f9b861bf2006c6af0d420d52005c653047224c2004cf7102fe063c0c34007892207cc3964001801a3f5c0058fcf00123d5c7e9817500be0334008800104c63f5401d806f0e424acc9278e1309e900060048f570002017c7ed80ef05a6001c7f68fe1084a) (q (ReplayFast.packedGroup 6 0x17b401c488585fe210632891ca8f7301ac03380651e6e42943dc90aa907f153429a8884907b016c0338065114a04242578a7a907721bc77a8ec29047151c03580670c4a483c72085891ee51c96034806706a61eac1c8872490370f24059481580d6019477d906d20d610647b748098aae4d3a2f6c5530bda266a403c5a10f55200e45288a12402225a3ffc7850db91fae05980390f971fc43e3d36107891ef68fc8fbc86e701ac0338f26840f16341b94201840e02c410047bb80d601a432b865d24f6299a098c06700ca04c23dcc42b1ef51ed62b0934e8f6715749a747a58f4a2214295887e8f5f1ac479047ad8cb214822f3d175223e179c8af4175814605d22f6c1390bd904c609881988f5701ac0348067069a34b23d2c5450a7227d2064c13f28464262059c0b30f4a1eac3d7852527d21eb43d980c9018601a4032823d04fa09dc314831712da3b24698923d07d62d7c089882f1e2625623d9c0b327d225ea3d7d3e901661e94033806503421eb64bd836510dd07b60f6827e8f574694059d3e90c5a12e448580b30dce4ab42b080388f53019c0328ad51ef21e9e0bb8f888f4b4fa44a847998c8a1964342478f966e0e345e047878aa600e23c2c6c112bd1e0e1c08383167116b628a8fc113fa4632276c1391a610c9609c922b26ae23bc09c8343244a1ac42768059064a1e0c76242eb85d616b228ace910a2a3ee2149ce0505251e0e19192248eff19441fc85811e7d1dde1b5918c8ee7160c27846838c961eb231ad17522c218d489a41c58d06071c0e2905e8d0700040e1900e8cfb19f434191508edf0214065476d9be615046d7476b88021d9e3288f0e8ecb105c48e4763a30a464420991a088c34f9487840e181c211823b0c07b01023ffa230c0df21cd037606e84608ebb236432d88de8c73196c31c4461877a11823adc6d30a3e3c3435486b10ea91d5e8dd84ee8eab4e5c891431f8ade13b2125c31f04963fcc23390b08e973d9453185dc8e931b3445c47478e8e0e141c68b768e8f31541c48b408e8b0e0c1bf8b508e7f153429a8b008e5b1c84394c5bf15c60d8c63145bf86c216fa390cb1f1b020d7c6514303860609da38fd2cb19211c5ea028fca83d307a484b81e1210d07a60f481e321911c068e88dee8dfb488c403806c83cf079c0f890948df30dfc59246e98dd21be4566852b15811be6296854519e51ba655f8cdb0a72339a33fd1a30cfe452a34cc0ed09791a3e37885c08cf701fc03d901a8a9749ac927443b8a5248142a5843a8ce3449c356896e8cd71b0c2c687008ccb48745b946058c0a20ba331c64714c118ee26380b50aa6141c2b783d709d118c6322864718d518be32d86451cc5180655386008c3f0dbc786461581ee0bbc1a6460b818e5024305460fa406298a305c6d324e2349a304c0c7074d181e263814c8c0b06ec73546038c062e3c08c811718f5180e57d8a8d023e2ada300cc5306be2b4a2ffd3c7192d042e0858b1e8bfb3aac2fe8b5106ca2cfa2feceab06c60d7c5c245fb9aa619846aa45f98c5a44b22fbc26b26b60b022f9cb8d19b117b607c8ed08bd30d846b945cf98c616fe1b28ab48b6b0e5c52a45ad8d4a1aac35891f48b531abc35286ab0d6208849ad868f0c251676262859309fd0ec61d8920a8b1f189434c4573895e12ac6c5456f824e04dc01945218c9a4e0a179c6c305e5147629491b48a2f1b1495a4515883a248a157c649055d04862bd81208a27065c3af4511853a311a285c5812781141e2a9910089f31b3c50944f580f63aea267c4c7215912e63168a5e896b1a7c353866d0c2e47f499f8022893f15eca10449d8d7e4f9a227c6b7089d126e1949416892f193448044958d6a420a247c38d13310a5e1be8296890b1ffc9db42d985b23692211c3270b9d101e1eb83e109dd0f4e35a86b9191d0f369d88cfc869b1a8c82640ef81de36c4211841b082a3eb2077c0ef069a10bc2138fb2869b45dc21a8fa881df03bc8bc434b8d421abc35393a0868b38240d942fd8ca6202215ec5911da506d636593ac817b194454b91d6812b327c04a81b51941025604a8c83017a324c2c88407193d025615e80951942327c0dacc8b0d7a02f417e4181862a0f2204ad2311566125c0da8b4d079a16142798c9f017a324c1ea8c77012a0fac32886f31e5a32643368c8b0d8619742c6834b1ea1025605e8c93193e12bc2c2834d0f721fd421f85b5012a060437983450c8629821a6c1bb06990f361e68c6907a6328405e8c93193e12b4645858d096e4e348cf855118ed0f4e05e8c93193e12b424d88370e16123c2d741b5991602f4649858d193e02f46499335193e12140da923119421af405e8c93193e485c41691bf217e322a0dacab3092a127465081b50d860f4a0dac0bd192607dc0da8c8a892f125c64f449d8fee1e6c24dcc9f0d7a485a24ac0bd19262acc0fb926f193d123e2c68c8a842f085c34742bd817a324c2a38549057a3282246c65d05b90d168f48344880f02f464984af080e21549c483d2880f02f43bb8c92879b02f42d0434b8696320a0d7c64b035d0d2e1a58ca1193e02f49078c92869748c464f80bd19262acc1a58c991b72215438584af274d0d2e3658627069614248f6434b8b8e189c75c93d323cd0af69188ab2817b02f465082bd0396320a15ec0bd1942417427980bd1942) (ReplayFast.packedGroup 6 0x12fe00a8a8a893f0054693447b802a203a231c01514890f2e00a943086e7005424f4129802a04a21a8c01527f50d3600a940c85ff005470d42bf802a5022127c0151731093600a8e14846b00545364199802a1f82090c0150469032e00a80ca8067005401940f9802a46ea061c321222902ce32a80a3058d01ae1b0809480d300548ec4067903e06ba032c01506a1016e1f992448073485c3128e1d0d0500967508164804309347ad40158166009400a8ee70f8e206a00ac05b004a072c02d80b3004a0bfc0618021002a1ed403280670ab600e42db81490dc203e440a8e9327b60f2441482bf0ca202a2033c35b0049019602d8025097e1a8c00a80210f6a00e423181430242019c032800910fe3a4c36486cd00d6257c765852920dd00e6012803900d2019436f827c81f3016c17f8f1b0ba61bca02dc0251ad2162401c80b300b60cf41b987eb0791016e07c84be807311ec01c805b12be00940e588f70c5a4e3a02dc0250d9a12fa01cc06700b6019405d8039004a156c76b819900b700e4279847b004a093c2ad805a849f13cc23d8025049e016e36a805a849f009437386e30d460d3401cc3cb09e611ec01080150072052427b8e93097e0094364847b00d6093c76f86df112e3b2c450862120e513de23d80b305fe00549ed857f0792376c3288dfe897f2a54012447b804a1ed49188039079712e4012434d8baa0532133c5c52241093e0598a2f004904c67c18189212900961278267004a04c40cc83ca849f093c17f80250b061bcc0618f2e84cf093c1a680250b06099c098881b05fe149441f860708f617021a6c05b04ce206c059830f02620bdc1a688a110ca3bac32686250a8e4e64346434d90361a64012819980ce019405d8edf09ca0d32012c131033215ac40d8699049e0bfc035806501de3c5c8eb80248333099c098819910fe15041e5c86f09ee17b20ccc24f0afe0bfc3798f17018606641a64267849e04c40338065114a099c25f83cb027e159c05d44bf84ce288c40d80b3061e241c53d864d0262229417b806700ca008400a83c5079602ec1c8814909ca1b141a684a10932196c539434d8f5201ac0328ec30f72104c21593be84cf206c059830f120e29ec3268131114a0bdc035806900ce008400a84bf12f60d4c1a684f70da61eac1e583910a3e16240a487bb09ca153c13387a90d3210a476144bf8262229412782ff097e28242dc857f0de63c5c3d483ef110a27c22dcc131114a206c035806700ca1a642b580ef00123c5c73a8024897f093c40d81311c4604fc34c883c849f04c425f824f10b621bc25f824f10b6206c098806700ca008400a8edf028a02ec2a78699107512fe00a80210262050c1e5824f026201ac0348067097e21a4732834d09ee1b4c2f685250a3d12fe00a80210262050c76f424f802a0084098824f02863b7c25f8015004204c41278143007201a403385b9069a13dc2f685251e421e922f6c06900ce0d4c1c8813100d6200c368861b25ca195c30e90228b73399443444bf802a0084098824f02860f2e0988edf1149093e15b824e864b05ec0bb8f92849f04c44bd824f10be0c9425f87ff0f360f2a25fc131107d0f2e098881b0166228418788650d6a0f2a192c06900ca3962127c97b0f0a02cc40d830f116a23ac4af89770a7219341c793728333221425d4131849e06643c385b90c3a206c059830f04e212fc09883250e4a17b2192c24f033214943de832500711c96741882f0d6a1c9409c80388e4b281447c88c30c9a516c4c24131849e066409844bf903616e413880b3061e093c0cc87870c3a12fc098c131007112fe02d853d1d0620bc0dd879b097e044c2f6c343007112fe35a8a47144223ec1e588c8849f16e440d80b304e21f2c2dc861d0f0e06649a785251d0620d438d881b01660c3c12781130f660bdc17f8f310afe12fc50288f90c9a1a3425586f30ca2275a25fc8350e3620bc0dd80b3061e241426d8a2111f60fbc326857f0c3a0bdc17f86f30c5219444f589df0d0e19644f24199901217b402d87870b7218740cc85470e4a25620ccc7870b72187402d853d033204c435e86dd105e06ec35a881b097e12bc13888db0686044c4d084db28b60fac3218ec6897f1e1c2dc861d0a7a1af436e88370e16206c2d7858906e609c419e419981f2016c3c3853d0b721874035806900ce01940cc8113111e12fc34b85230b12212c1c883531045223e2dc861d0f0e14f44b347878b72187440d82f701660c3c53d89070c9a4d3c447926d12860e2c3c3855700b612bc6ee478780ca019c40d80b30f0e06640898a09061e241c4478943071649b49a7852514f6193451184c116d51e1e447934f0aba1e1a447d34f0a4a206c0598a7b061e241c32685b904e2187417b813106860cf45af88e102261abc504825320aa1adc40b8b6b0d0e13043dd8a22900f130410745b98b72206c059830f120e01a4032827d047a250c1c5926d14f6193411388430f1a093c089829f134d16e62dc934e8f7f090c3298e7a8b7316e403480651cad16e629280b305fe01ac03485b9100e093c3d981131e623a1c2bf83c50b120e4492984f725ca1bcc78b92391096213c3df878b0bb6089c14f86231329201e4478563100e03e402d895911221af4411c82312ed2246033806528c516e617f80c31dae12ec32885b8911f)))) (q (q (ReplayFast.packedGroup 6 0x4a72210ccbd06c230e2201c38f07162cf21e1c0cd0b79011e02381de86bb0fd49dc42a98c620252061c5c71d720f5c980405d907a200a02cc3f92771009602e80250c3a0adc154805928820fdc06142a98c4a216a13cc23d1029038e03c861d1036038c27440c38c3a01e42e3825d262206ac9a892090bae12d44098423003a1bc4065801505ce030a02ec62500b90666196838b0f1d01761b1805c82230e349b540e389920246265827a80bb038c0cc82790c46038c0128df51b9a01741fc87971b26191c048837f1a71024629a832d0d6a20241fc8d9307d601e404881330b0608d40ef8deb01163952048c3f90c3a02444b8830f104e1f82048cba51b260fac4b08c291d02024c20e84a9205e15746f5405d81c6373429a80250dae1ad403c82a9047e08c407c805d0122486a02ec42100b902461548239185201e45d281110ca208d46c98deb05d216443fa809082230aa41188079047e03e430e9143057e044413d42a980f218742ed85df0d5a17242e586f10ade13ba0ccc0250c3a066413cc623162d06662a98e310fae1bc48a140e3804a01e430e85c7262201640d5881326a2032c8a183f705ce1bc427792090187144c4b240258c4a009441f82b70dae066401280e302da151442d861d0da2171c12e931100163ae425a881326a20d742b3801d07ae030c9dc8c6b015212ec81540e38c4a0094201802503321874368825d26223ae425a80c301c6189463c40e3a622204c03c80cb05ce4cfc31293110c3a1b4412e8eb90b8e06649a883d7277212ec005801d015212d4061835d004a1b5c55a8c6b04f215042b1902a804b18941b1802501c60e2c1c286231852265c6bc40e3804a066407183c30c461af46e684c10a5637d41548d9307de121a154c61d0afa194415488031a2644b2154c4c10a560aa471d85c3108d038e01280e30787188c6da42a98d6a4b1a071c0250c4606648de86bd0c3a37346f5859109e2190c40182390bbe0fac5f8841d213d00960cc80790c3a1b442e3825d262212d440980cb267e0b9c071802504f31874368825d1d72171c03c878504f20d4c4b2827b032a0f5c9dc85d704bf12ec34740e3a6220b9c30e85c7033246f407183610786355a071c25d01c62c0458984c10b220aa2071c25d06a625940ca825f21d2358c0718d72833318940cc485b8c46326a41fc2b718f106660cc80590807188c15b8c9a833318940cc80590c46100a41ec6450c9a309a411cb1b0c922a82400cbbd070231323e3c38b06fe2f92190c38b06fe2fa20ccc321046208fc11e815f00b201e430e87c70aae187c30d91e10bae066441e47c780b2200432887c690030c8411c823d02be016430e880107d620fc2eb48018c4a188c6f58c9b1b6a377c6fa8c290a8e130c1c594108643057c02c86d300f2187419086ed0ca2216c2ab861f0bb64de4411807310020afc42fc3d70c35216e190865100b21f1e31286230f8e47046f547c78c4637ac6da8d93271a377a190c85b064228e409287c690b718742ec815f107f513435783912766189402c86b510124d6c1848623193637d469c9419185120f631288098c46202202cc0790c3a171c12e931109f212d49ff883d04f60164339427b847e08c4019405985ce302c02c827a907b0974988883ba67e4fc23ffc0f90ffd0296052822c83331bc41e483c503321702411c55716dd207e32994649037176c2ef86ad240d205603c861d0bb6061c407c5c90b9613aa404d21b1935200e6fa864918511db62a3876c8fd7499c3f547ff8ade51723f5caab06ca315a3f0c2390501033e81e8fc52172033c87143218c3a4b5c03c8321047a47942ec83410b9213aca3047d7898e0dbc862431f8c3a450c03c85d70d5a172c18f47cb80f218742ef85d907fe11ea3e3c0790c3a177c1fa824e8f7b154c05c461f8b92187a088c56f251e04423ddcadf06c6317a3dcc647088e4a7a3dac38525c51ece1c6811f041d1eae1b08ab08f530d8464045e9876a16c212dc25b0bd20e0c1c78bda8f4b1af44f447878aba056a309c05303bd13c62c886b52682116c3ed870509824ed477444eb82821e1a1f9c58107f613ac27483f30add0fee2c084c901f215bc1fd84f08bd30e2412d44ffa14213aa02cc05926ed100e1b18b1686b317a464a414f9d2e358a071c4c10b2214c436882a90d5e00341ac8391029e038a154c6bd0da24b9430984030cae13fc1548f0285db193c1764787825a00ca0aac4c102a90e8618a83c084bf0e8412f83c1051f1b4417282e7051d1e16194944e8ee7192c9d544f787124152266c4cd09ed1dbe32d81ae84171574105475b8b120db62bd836c8eaf0fac303c54f0c0d1d563e383c88e4b0c3c5c89258894f393c253437b85120dea110c22105310dee22384c5035a0dec2bb4467861a032a22fc6f105910096012835286230c2c18880ca84f7031417892a504f50086125817b00423c6422f84671eb91b8e27786e30ee511f609985830aba077c2e0847d0ee51b8e26385688dbf0bdc0ba46d584fa09e402687d68d4704fca1141ab8d5a06aa00ac0150ead18ee00a876e8c3700543ad460b802a1d5218fc015063d17b600a863a8adf00542b745b9802a182a253c015094d082e00a820a80df005403741b1802a06c20c5c0150315080e00a82028483005412044f7802a40320f5c01503d5) (q (ReplayFast.packedGroup 6 0x230c464825119a5232600e88bd07de21aa331c01d02fa1bf440882431d920d0c1f581131192337c3318cd091933b241f588c3118f191447048c3803a22f41a2886b84a24dba408c6d7260a2e3492e864707de0d1237ec08d0dfa1e161a093810f091bf60be801d0a2221ac4088b8d00161bf43c788190f363a2a408c86b102214f41c28cba90d733041c28c3c822322443a38c3302222d520bec08d003a05f473c886a910b09443a1486b8dae4c145c686470a8e125237ec6d700160c140d7878e82fb023400e8655245204cc3c291b1006a194c0be800b047223aa32ac2c709da0ec64488c33071a2d521a0c8c910d50b1e461888482fb1af41c28c39187a14c42c883b1109504e6454813902f909160438083058d080e2a086fc831709e40464125918e090c0c58135024a080c1fa890a8317090c32a834103161abc9ba418b8486231c1a0818b0d5e09124afc4af106a1c6c3cc495792ae181a1e8cd571a960f446b64959902e247a4abc3f708aa262c4a8c3a50045253e36b93050a7a49724a6c5111179250e6a08f851a8924f62a0853518dd24e629a8da29267151c29a8dc4924719245e0491f8cb61a0a1fdc65111520fe4893936d07f501be2e2820c806b01bc4638243006a359ca1e83ff06991c7638e932c923b196c01c49198afe04cc2ae9358811b517c046891d1232150455f4919923a2aec04685250d6a247c05c8abd12322a141c492df04a22b1c3dc8ac2923f24749fa808c923b153404649198a4a223c96f49158a6a2b9a0bec17d067d242e1a6833c91f712a46354263950e098c56b413d827a04ac23d408d811a517a475ccc3198e488c32286590dfa20d4141871b12ae0b0a448c389070a2cea046c01d25be09444488e83105a46fc47588fb011a0bec183408d811a44ba47dc915196923ae5e38cc7198623ac6524891a5be094400e829d0d7a3a0c41a882d0e3646fc485889106fa23ec48acd09072e4a1a485c94f12a61a1466346f5870a0e1c5d646858c8a196c183912f263a1bd434249078c9219145fc49038c8e2fb2480c4ab08dd23ee32288bc91f312bc3cc48f78ca224c2479c6471a9523be5498363176123ae14486fc835f19640d748e18c8e335a46fccf119da1eb45e648db88b2234e32486471791233e171826091930e241be8b5291870e241c38b2291434a8445048bb8cb21a0a407c96f1152203c79e40358eea080c02f86af0069187e2e3861e82231ae4088428f85c60a3a238c55d08e11676362859c848300a4120424f86ba093a201c381080500ee01d8ff891731bbc9a2435d8b920d723b0c07d0ec10d1629e8344897f1b4c25f420d8c46083245ac645123d22be35a92fc80c3191403042db85b63b62351c6a3281501be463806e8407231c10142678d8e099a452c38b178d22867a08b48913712ac8ad46a38a82151c60440579a32015c3ef42ff8b8e246209fc13f0d46426411e82fe912f18a4605489186ca2ae2447c13f0d464f22442cb55071e2f1a435cca507062d5217fc86b05fd21be2a6886e8c6318a4318409d8caa02748cb45f7809e01242fb827690ff0b2416384df86160a6a128c6290b8e08f49cd8f0f0ca209445af89c7068651841eb862909be3ae2128c629047a0adc2e3939b1a32495447789c700ae094436a84dfa66e48521edc6b307b6137ca30486f8a6a2b62434c01d09291db636b876c90cb15042a68af890b702ec439450b8272508ca2e417d8d62142c0be412189d604841a1417d864613ac0be834c908f196c40b884f136e1a1a414c34d105101a62648068907f0e041c58c508cff08e418782808cfb19f433f47b58f6a4bbc971448797de2ed41c38c5686430c84243483d8cb6145a414c463005a01a240ac4c50b26102a11dc23b1c4d1dae3b58b2107022cf2408cc3d0a7a30da404d3d509a5200e917838d070a2dfa3f0cf011dc908be00d822f28d51f5e722827e8e871afc3a1478f99860d8461f413b90222dec19f412982520cf41a1813b06991e163c2838706fa2f123c2cca507022f1a288caef0a2250fc5d8476b871e0e0c5d74767a54e2eb200ec01d0c4a188c0128d088e871b0467646ff82ba187a36dc6db070e0e145e046db97f20e2c63142858b8e016200ec00b003909e611e93ec803b0074142807904f23464347d25509e30fdc19184ea850b0a1431280250527310c1b18aca850b007473c861d003a171c02c8625004a0a142c192290266077c14981d8850b300435a81992682498c6868bd718862d9465a8285035a33ea134cf451d0a3ea42148fb280a71af437f401d80160074312802519c90076278823d003a1874278832d0c4a1d9c2a08c0b07d61a3c029837d070e2fa2029cbf90702347200ec6db09e209a411e861d18163c3c328920300a600741e48dff249e394a134c4f1047a1b6c27886d70c3a302c7878651096e01e430e93ed067a0d0c2b5813b04a20f743a1826907911b6e30e84f1065a189436d87678c8645cc78746db8c4a13c401286db17ae0e3c5b246db8a82187411e8c0b07d61a3e69e83428c6308f43b340538ed6518402988288a8b051c00044f18db61514012862509e1151631280250b8e18742a28d0d17ae192495e8cfa8a8b0fac1f793b919ad13c627884868a273e1464644f187162f5a243cbc1070231420ccc78f03320e3c5a7442386c2) (ReplayFast.packedGroup 6 0x5c01384d3074a030402481450af6153c2d2806907860e4a034c4d300ae0e940608049002e009c0a284e5018e00a411e88970ecd015e25c806909a60e9411e8057112e19b40308d6f060243d47d38189159901a601a80bb00d21ebc19f4069817600d42bd812d00d21a3c2744121a2ca3e8420f915880d31ac403440bb9a3200d42a784e509ba0504096823d101e225c23d833d069a0dac1f4403589a600d406086090a32007c2d088730f0603f4724898f1325012600f8083010a26bc4ff839510c500d6024820b0092226411b8d31030e00d4024c1210442346426980bb0a32012474c80e90fbe09cc0308813271e2bd41a28d108177134c030870f017612e45664221824212e42b54121847a0d0c19e8121030f1abc35884f10cc5048619e86ab0d621a9411087750d5e0d0c26983a500c213940908519051603ac074881312de061c44b862d060235bc8b591371ce60432090c34309ca0cf4191877502421abc0a084d312de061c703862d096e15a4217806107f60f7c1d5442f8a1e10ba3c1c783031205dc7bb4783a11205ec7c344198a320a2c07480c505810fee1d2841907f627fa3b3c31724c90fa69ef83e88ea737c42c88dd08e3b4f6400746fd93f2283452c8527144d1bd637a8022891b1b0c24646f58cda069c138826f05191a062568ddc8a331dc4952804906850b068fa82c08863012421842e587920f141728e4f0302032a24ec4af19ad0fee1fd849c89171bbc376802307b2122a129c78304a62dd2215c42b0a4510be9ef9446885b46b46cd84a91be510ae0c98518836310bc0d88439085a10cc7d644198dea1a0420c842b22ad1bd68aa8f9b083e454a266c753099a00ca34bcefd20d6106483645f39df23dba21ace331c4241a2217c1b1086a10bc2138fc0886b3ec421a91828863060495241b18be606c4214842b1f8d06c67df84312341061e0c3814103611a067ce84131f3d195632a8b1309562baa1d5c48319b2008456642ef85de0eaa33ec5c71b1e1bb42eb466389d21bc42ee449d9e7212740bb8f351ef5195625484af15d90ec657f83b0864b0c947ca85e31f3117ce8c2917f086e3eba192c5e514910346068929682630c9409845ad9b4237442948dba814f194c053453d9636193454f453787062052245c48b27bd14ae3ef834289db494425e44d98ca20fd476344d3847a1fc43aa40a7868604d4092881f0586029c06291f486f70e3c1bd426984d216b21fdc17b07f6429224ec7a721490fee215841921550eee32d82dc87630ec42a4852f16050ec658a85371b910d1e1fc84b6868b19f48d3914f0d024682083d3a9020d0d061448e38820f371c2c98106852f4e74346425189560fbc1d442439b2e04946cc40359d92139401a420b9d92090c02b41ef895e244209cc47b057e3a22046c6bf0d82357a037c6c100dd018609c8061198a05f45b18389011a007435a81ef19aa04945ea82511a1a341c326865d272507be09c81ef00c233140be8b63071225d4046820b04a2338c6868d070a8212720f7c061198a05f45b18389011a007435a8d0103de04e40928bd51a1a0bec257864d1bb907be0308cc502fa2d8c680808d19aa04e40fc81ef17aa0e2435a8547251507be00e84ed19c614f40f78e8b0016341a0f7c8370e1641020bec061011a09e4883413980c2441a088c3b30d0d0186046801d0d6a018409c817d024a0b1c98b8459022105f609c8061003a1ad40be82c711b6044640b882f1d06044400e82510316150465d8bcb0f5a33820c5c54119c905f6463813900c2044435a82431d920d0c19e83eb0682044c18c934124c607bc2a08a608273062c030c111003a1b5c030820f262e49742a0849480c304e43298061011a155c088801d0dae49741828541001608e432d86630cda23ac1dd910482730a5c088801d0d6a0d1444283b1058e4c5c22c88bd102e04e40be834687630a5c44283450222023400e86b504860494764834307d6044c1a088c708b622f438293e309b20d1e29a8cda868b062c14bc111003a1b5c210925d0d8214ac14b83b10cc60d1a14bc1110dae497421084c10a561b0414b801d068a083c1a3d31711790d166b581131c810a5e088801d0dae108492e85f30d8214ac38e420f8dea2294619411180c20234285808d00c2083c00e86d70d6a0a5c3de83450222205c2f9891f06090d163218956852f0234030855d07f60a5c469820f0caa007421086c1068d0a5e0468061041e195400e84210a6a198a107d229123107be65d8b59195233740d6829682fb14ac12888de827332ec2958cbc8223044422c413791523cf44b78127026e11ea030c17d011a1b5c0308139228a134c046817d00c204943c2801d262e22f40f786bf04a233fa0f7c651068a22f41f58697041e044c11e81ee89a702340be8061024a1e1409c801d17964d8c324886b117901860be801d0dae134c982894f24ba018433186fd0c921d9a37ec8bd068a1afc1f5878f0b8e18a49dc46638dae002c182878f0c8a4bda030c6d7260a144400583050f1e488c2578e1d00c1134e0be808d003a1b5c3de84d3260a10843608531117a191418244d387f2160432a851102662074a1e927882fb1b5c0be91450dfa05f400e86b51022198c469845b117a1c1434b88c319be334446484d2918700740be86fd1022198c46988bd0d7e))) (q (ReplayFast.packedGroup 6 0x6968e281a51cd500f601e8bba815b2ee41c78b4680c71504031403780c200dc32992590612002c18780ac831731e47358c8c80c709e41c6838b165500de03180370316018c6008037003a096c14886b50a821164665895919c50a461c6838b0a822caa12dc063180200dc0308031003a025435e825b0a8209e65da838f1685096e35a8459108d018e6008031003a09e40308c01075a00c400e88690542018c1c6838b16521af448e40638d7a1b74031825b1681018e48e82a0806f00c4148803719ae066460086b508ae199c6868b6517ae33ec0318093088e109c2354291806e30040308031003a0ab41538031006e00740308c01055a034c14842ad85820ab466a85350d6a11644278ccd0eb64c72160c8ad046a0ade2a682b7071a0e2c54042b7951e0e3c54142ad855a12ac35a865b1cc50ab629a84ab0d6a115c6778bd516c6199c30383eb07510a9e2a38cd081a7151c0698b3107162d22069c38f01a50a8604a838d054d0a4614886b508ae199c34e82a1088e246c156889707d64e7a156c54719fd0a862a38cf48523151c6804037980200c400e803704f3066424a4037806e3004018801d05223a0c5ab882f180209e49a5429180c20eb4018801d1d0620d438d8291054212543b782a7a5e60252148c82f2696096e41691bf106a1c6c1c7838d11ce239414840d3871a2eea01bc01d006200dc35e8199180222f2031c46d088e33ea01bcc0100c20eb4018801d04b624c444b83eb1d061af44178835105a1ccc32f871b237e4d2c159803704f22d041c58b28806f00e4255846f0b1e1a3421f82ad006e018c16980d3071a0a46342809484b7018400e8031075a300474188350e3619bc41788050d7a22f4148825b0eae0a9c15b838b165a2ccc1338b34856f025449f8b4a854f0e3c1c68095127e2ef2148cb5704f30e3c1c68bb284b71b7441a871b0cbe20bc3998039095610fc346846f006e0b4c15680d3071a02543cc8bbc8487151c9e2423da7ca0d8449e423b9a423ba469142379b6a10146d1422d8a822ff2114c5331859088e41186450a7908862a98d1a8417196422388b480cf19640fb8067136907fe2ad9232828b19340a241f5a4421ff20f7c54903dd00c615b803083c312bc2558b8683a714d40c4c547142d008e1b38022830f150449c415b895a28fa02bcae500ae2e120a2c3872725048696b804080e314943fd83b080d343b41de9140806b493c0ec4031806a01c40188e4f025100c625c8031024219b401a84d302fa0e9403885a71ade0c0413c8069047a0cf435286b122160d0c13c8f250382194c20c887f1f4e074c86b90f503c206240ff406982fa35bc1d280310afe0a6403490f502ee06248518fa7051650e40ed4121a4aa18a482e803509a6051409480c702fa19cc09041458c521abc0a283d727350516314861127a60f72090c0790112021c1d28a771ade18d2038c03509a601c4094883902fa161473884b914ee290c4f98a590ae2283205dd1c31b6501c603883e307ae02ec9cd40c99362431a053c5e50bc64462038c0bb09a60e9401a817d00e2032409f84b904f235bc18080a68193184492a40bb80e200d431484b909a605f41d28d6f060204fc13c80a78ad62bd48b74005845200141164071806a134c038812902fa051482e897e80e3029c01a807107ae032426983a502fa19b46b78409017501c626983a500e2008c01a87ef024101c6090803509a60224094817d005e19cc33682f1030e056c31586c900e1056e26983a51ade056c8eb4187a49e11e4729415b8d5612d41488273067905164aa8128824312e40904141818a19d2090c03504f20482092c2e7062d048601a8125111e2bd425b812110261462090c4d3074a048409dc0611add049601a813f0ad5029e82e866c8077029c96c803b2306106c8bd40a78ec61d948bf841d22f100ee2138415231900d601a803b047608dc0928653025a226419186a50d561ac426f80a6826b3e948b4841f22b904b698a82c28177158c6cf859f1b8645b2056c827060500ee01a84d3074a08ec01d8061097208f431884d9060235bc19e866d10523c8c18c8a771356088c484403b806a00ec28584d304b60e9411d80ad097208f41a1833d0d4a1abc191806104860a646b780bb0cda0c047919029226e442c9a082a7237e389461540bb912e18a4a3083d72671029665d8397195100ee25c803a80e317348fe933880830a04467827c807708f401d833d064600d41a1813500e2134c1d280bb1ade344414c80410c62136468783010cda118c89b8a5d1211010625b80ad235a44248b2902722660a9c351403b80e2158c01a8343032e0cf419186a50d6204d426983a5065a02ec6b78d11053200ec31884d90b420dbc215403b896e02b48d690ef2212409c8998f9f0076010415380a48177134c03040719cf200d2034cb1d15a62c7c6f28aa280af07dc0fa8d74809337b42c88dce806b012428c807100d200d4024851901d6056c024851900e2015c034c23d0a55015e024851901d6134c9eb828b091603140748057113208dc35886a50581015e92a80490a320304038834d006a15eca1e80490a32031435880eb09a64f5c145848b0d4a3dd4191813b006a153c0b4855b09ca0cec44b8061102609846b78301226e43d485190d7223e05dc3ca404980ae007c42d803500ae) (q (ReplayFast.packedGroup 6 0xd8c29c8c38841b03ac25d403da85a00f2014c02f28a1006e00d802880b7132402d41d580aa17da0d7c645124905562968154834b0e0c20540658b8e1bfa014c02900c903a636282bc81771b04106409f8cba1a0a011c54126fd0036011800b006e0034011808b8c520d3412e931104fa03a40924077812a0d840ea402380ee022c04f800d0045027e0068031003a1b5c04f8aa902f21afc39480bb056e1b7401c88350cb219bc38d81a503a902ee045800d0062027c05d81af02f21afc00e860707be25320eacae1012904e61b093c281771b5c01b808b013e00340188485003a02ec1ef8139056d06961b083650b7e0d040cec267012902ee0bc86bf035e253204fc08b00ee48a40068031013e11f41e1409f8062003404580772452023400e83511299022e04f800d00620c3404f808b001a00dc018823d0176067a04fc00d0062007436b86b5013e1fac55481790d7e0aa436e882f03760fbc22c84db066a02542e786590071027e0458077006e067402f86ad0d5e172c32986a714b621fc122809f03aa51120cec031001a00741a88511092902ee0af82e70aae01d412f85dc81170034018808b061a022c0068037006208f40ce819e81170fac0068031003a1b5c04587eb155205e435f86dd105e20d40dd871b09b60aa41818335012a22ec2e7408b801a06941dd80310552194c1f5801d092a3a0c41780bb0e6606ec17b83b904f20b244a1808b120102ee417883503761c6c13c86870d1a02ec7c28572834b4de403b83bb0ca60fac0068037006200742bf819d0552023436e882f0e6606ec3e8887f0116069411d849487c73ba426d8f85066a31f21ddc031001a0d441f58037003a0eec288819f117a1afc18183d1a3f631d21ddc3bb047a067418643bb8a220d441f583bb07a206769bc855702be2dbc0ce804d28c200ac42f43d1811a22f21ddc7eb035e0c0a011c65305fa50bc011427984f20d841e8413987ee0ffc263854f08aa50a41fb8023027108ee480823a813f194c04f412f825e184a04fc05f0b9611ec04f887e834b0f441b081a4847708ec1bf837d18a905e63d587ba80ef003403b817907be00c400e86bd07750f7e018854d0a8e2b7455743bb8552074a15bc5350a9a21bc1b08aac835f1b5c554929d0c96496a03bc077001a00dc0188179055200c400e822d011a0f0c0e94179801a00c401b8077069e00741ef8179055202345c08747100606bc25586610b8a14d41dd88b5075e111c6ad41798552023435a845726821c6c8df82b706c202549e88179076624d21efc00d006e00c41548077069e02341eec01d03a50f0e8d9836104850d462118350876f1b0435f8a1c872b507c0a64393874627ba1a8d43b12062fda116c55304590d3e2bd8e3106450ade29a82b686832c0454c889b15cd0ade6b18d5f1a860adc4c84077806200341548077011a007411e81d2862b436c04a41d38fc222f203bc0770062003401b801d0fc20aa424a819f03a60c362a087ea85530aa41b0830d11e635f2186c64b0c8a3522181c6b508b220bc70486dc856f358c3258d4283a7194c173805f26f2183c069882710fd06be5c190ce80ef01dc00680312536007436b87eb1552150435e88bd253a191c32792f4811b1b0435f87a90119067e36b90f280ef01dc1c8800d00624a6c00e8c01092a035436c8c010d6a27a206ac541017501de0068031006e007436b813d00ee43cc06a4187a536125209ec23d01ab1af4600929b117901de369815f0aae01d49f880f704b201dc28f40d382be155c0cf40718d5a04f484c40638b8a0d02006c3c9061e06bc29283c9001a1b5c0318037003a300406a80d30b060eac44a8aff00e232b41ff83f702560afc1a882ad08f64ca4376924c81a71db44928dac80c738641db400d87920c3c1e481af0a4a00dc0188063030e034c1a781d3112a2bfc1ca83030dde0adc00683910582151c2a691d116210ade26383f728520ab61ff83f70271074e0d7818700c60f242928037062a0c341ca822d03a6032a006c81b04d61a540068662845b131c283815f06de187c1fb8662830f018c1e482f7035e149401b8031003a1ad42bd8393056e0e546008303055a462c39f406387920bdc0d78031003a08b4031818715ee05e44324187806206bc031822d07920bdc00e81871b5a05e43b64187835e08b41e48525006e00c400e83c31b4224940c341798cb605e21e1c2e705a62dbc30782750bb50eae09991eb04b50d3e2a38bfe84b7160c98941af87920c3c1e48037072a0d3c6008031003a06bc60086bd092a0f141c886dd1096477c41a85890e363a1c250845304b620fc5cb4395a6220c3433943939c321e1a1a7c3c9061e00c41a7801d180212521a7c76b08060e3437c434d8c5241f21a2c4cd00661ac42048522868716941a7433f898e154c8be4303898e32b427f8302864739dc26784c70a9e0c0e0879429028506be35a8e83105e20d438d8459035e0c82178d35b28560d52173c15f0aae187a169c55702be0672160c6b50f490ab62a6891482fb0c24187840e806f00dc3aa817c854f34e46998d350cc242fa12dc09506fe34ea0d7c25b06fe0e2ca1687c717ce06bc5ee425b812a00f412d81af1001069e18781a685430fac44b41a5991a31ac63c81a501290a462c1805f027a4f2a13cc51318f1096e5d983811891) (ReplayFast.packedGroup 6 0xad43268d710d6a12542278525033e12ac02d8d4681f74b8401283c301f60d8401e8bba81f700945f9803d8c9a1252007d46d001e03ec5dd864d04864d9401e4243867e2abc2a6803d807a009424a40fb801e51b41b180fb0266090c156838b004a1ad424a85411a5236ac22b869d043636b2156c0250d4600f424a42438266009419f8b0f153a0e2c35a8495089e149402d8654801f04cc0078c7f1922090c91e88350cde0672007d46d001e03ee985864d1841003e012800f071603ec6cf849481f704cc01286bd0d6a116445e88170a4a14d4499805b07f5003e01286b518261b0429a86dd105e06945f14007812251b464b8c250d720e2c32680fb1aea122c17d800f064e0ab415a80071bd90ad6314808b04ba08fc25f4007984a325c1c5864d1aea0d7c00342ad82be1ef42a985ed085a187c37886ef27fe0ab418f8ddc801f3094326838b0d721164427800e83531ae43108506801f37243628dc3001e36e432b93111bd903ee612838b0d720eb4612864d14ae294c0998459268237b440b884f0c6e1884227865d0d0e36e486384b3094a0be40f9873d01f60e7c10d8df0824b18a42e3835d26a10266310840281230244092809880d701ac29641258a8e0094257946d024a1934906858d035104962a38025095e04949888657183904960128547095e125473687b481330244257946d056a1b4431485c72622022c12e84b50c2e126c13d840907c20d7470584b70b52204c99f85a3024a0d4c92f8dc321be44a48b3913f21d6026215ad46d25ce12bc6cb82b50d72319499d8c9d091a0e5c62942b5895e0b446bd8c2b0602125a048c133095e51b4048933b068219345e1854705690d061a08547095e22bc736880086834cec2578c9d0cba1b0c909858d191d04ce31485c70c3102462578091004a151c09982b580ba3a0c41a871b056a4802099c547095e22bc73687c6812351b46cb946d01221ae425781330a7615241a0862107020efa1a0cb19067e36da099c4af28da0d0409943bf8602398a1a0c58d07021ae46f082d1895e14aa099c6b900861de41c58c2a8123024401285470d7a483c36e882f105a46fc099864d0c8a0d0215ac65d0722227434541338d72069422c838b17bd024604884af28da04cc32682b50a5e305a099c6b9095e0b442928d9f0a5e04cc6e782970a550b4635c84af056a0e2c1684091895e51b41d880910c9a0ad41b186bd1e222a6215acc2b0162305a048d46d07621ae42578091004a0d8c741882f106a069438d868d05ee0f041c8848d15a10246a368091056a0ec435c84af05a31de42958048856b0e2c2358c0e812315a426f805b80b619c40489126842714ec2c8851d07d23adc42a87dd0e6a12c4251851710ae06ec3fb8669148e16c408f8ea4822b163402140b18b22010a003c65d0d86188405886b7089e1df44f4845708b212cc38d84db0d0e27044e1836905a2001c3c840b198e6354435c8506812f0d2c3cb85d6808716bc4f08db8802714a426087b30d8a0bec9c38e3b08b6115c2398453100e0fc41f68707037e1c6408a83370e720ad4109801308221d043958097007e010c05883bf092e37740a886fb082e1412226c65d0899127e42a87350fee10aa0b0c019005e05841b2849e840b0c6c1cb82048a5b241c5fb864d1af914ae310844e8a3f19b483145198d7214da220c3f507fa0afa0d1d18103450a5e7af92ea8023163414b84a1095a31b44b5801107d6110497d4513871a4be2285c527084e0ebc50d4507870a0dc2124c3910491101e087840683df227c526899f03de236227fc37d06fe3192278cb39022e2a8a194c32928a5139634b85f287cb0f9422a44df8b3e370c25b842d076215a48cf44dd8a9e129c19144db902e213c1ef44d98e6e099a267d3ef02ca0d4a266c6011a3d13266438b0306be359225ccb191af60d7c64e448b8bfe35d2241cf55012911e65518bc306be2fea238cafb279e3562237c55702be0dbc07b90c484f300c42ab84a704f110be294842e88db17ac290446b87160cd46158c25182e30c432e8d3688cf1d14629838d16e90e062338bc30702314a233c38b06fe2faa231c4c10f65100e20188f888a7130495d880686e31b0c32e845706e227a2227c65d1cc510fe6ae838518fd10be26086c7089d10ae2c885e910ad0f7e32e83de884f1b142c893952511108e64b83851ae9106e6fc866b1bcd10666bd8385193910566ac838518f5103e6c083851945102e3cc84038c66099a1fdc09f1b090fce2548bf087d314ec260859124690f7e08890c68283050409243bb841a17021d5c3ab06c622cc489892f0a6e24a21d5c889111a21dc29b886283bb020c042858503b90e9e2988993145a14dc468439b879206042334341984e30849c48c1482670eac1f9802d026600d62c18034864f0c9c1a04383a37202521bbc57b0266011c238424984924eea1b2c5b9074d0b068e989ba857b120c47441eb84ba155c9f8860903d503de1d380f6835b19740d641fd9b4636bc9498856835b4c241d982c0827304e415e41a586fe1162068c45b0e1211cc38a870d08b2213c0d681a503fa0ddc8e381cf03e60e6c068434da2ba17bc88e40ad815a0e34056838b165d0d0612b93b28607350c5078d4085a7181474142bda4ee317213cc55705a62dbc01480730295097e10687cc8477))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c00986d70332022c0bc80451552197404d864d0d7a009400384ab0072484c2a0858901721faa022c013073600940a68e83105a46fc41a871b0cde20bc402809b0c9a01120ccc01307361b5c0cc8aa9004a0adc74188350e361ca4012809f0d0611440bc419980260e6c15b812500260e6c04d87290c9a0094741882d237e20d438d866f105e20140bc804587be48046dc81f3008a01da0a6c0130a4a016c186409b91de0d849de40138736004c04d808b8c52066404540e385ce00a4039409b800e51b41cd801325ce026c193855705ce08dc01490cd01924c6c14f84570e36038c0a6807302cb15fc1dd8b6e829b51b42ab86f10602051424b84a10b8105166fc8de71b361ee46fd4073846e057c2ab874b01a601cc019861b07ae177413985d681c7068c61840c9864e155c5b780c38ca201cc019835d07ea09cc2ee409b800e51b41cd801325ce1c8423c84b90c9a1884361809b155212ac22685890172433422740b98a9e181c26391e11aed026e39084b908f213cc97385a701224334238865d0d861884326845708b6113c3be814513d21c6c38284b3094a31944e889d315ca07cc343811b0a860be410340918a9e02e2009c0070736004c368825d0c524c4404585c71d7212d411f8231093600cc1ae83d70bae1bc412e933f0ce6204c1a9828f097605944b281950b81004e009946d0736026c63d8ca318ca327404892e72676415426d40138186026c003839b28da004c6e98df9080a36041b5866d060243ec1de83b522924d4c8af4013a8da05b486692e7019230ac6e78d7b1b6e2174532864d00250326a3680c9182e359432681a8819303242d3946d219a038c1b5814d0d8a101431082fb0cba11b41da90fb0282439a0a6c1c102da0da4202872f0cba1d64100866d21f5038e32680e30c420c040a240e39ab211842318b84819351b45fd836b0cba10143368c2f21f6099c1da80c881870e6ca36809b09921c8425c865d0ace0b64202836b0cda464a04dc00703fe0e6c04d8bc31946319404882fb01c61b4412e86292622022c2e380c300b206ac32b822718da053404a84ab0aba13343448731055d038e00381ff01362f0c651839b18ca321c64e933b01c6157402d8c6d0956456c40c87370339038e00381ff0136321c64e8ca326762f0c1cd8c650d8e07fc32e846d072e133204dc39b000e07fc973809b0da20974314808b018606ac113823f0cfa0dcc0a6831902261574266833908f2120c3c4828924c60dd41c884ce81370e6c00381ff25ce15ec143855d00b60ddc98d86b9053e4c6c35c822301c6026c0d48dd281c74c6c22b8667185637e46ca82fb0956462c1d483eb01c5026e35c931b0446026c35c931b08ae19bc20281a91862366c04982a701c60fac3cb8e81086640ba153d3d9255e37ea14fcd7b1b02055c6a64287800e07fc1cd92e709921c8423c84b90d8a1884326865d0d72141c4f4877d08ae07cc337869d008a35fa11bc57b0bd9088e5d38bab1716055e310865d02ad081e735859a8367159c30182d9028e0c04336907e8347301461581338c42027a04dd331034502465e1864d19450116179806d012201142064091843601b4143839e80930c046cb845908ae213c34e93d90efa145c02487531ba6305c10d8d2a802b365c35c8459109e0c0438e4007802a024404d800706b1026e00a8091000e32541b18b13026637ac611802501360cfc69a876d1d1620bc4028def0e024c2c737409b826637ac35f80251b8e14d474588350cde4abc6f740158122009435e80150136001c39486db038606cc10392292151081e003809103861af42a383dc838714b403583611245066611f831e8137024401285471d0620bc35a800701360c8460084588137024401285471d0620bc3e881bb013604cc00a80070b0a0c840cc833f092a306c1038c0c83330c84111409b800e06640488547004a125400a8e83106e1c2c41691bf105e1f440998237067e306c02e8c0d129242fc33082d30136070c5d44237800e06640488547004a088e24a8e83105a46fc1118c1b00ba0d8c85f86610129062e38585170a3a10ac2fd4107820e15a402d4107855a172c02c4015812200942a380070d7a0054368825d0c52171c09980c30db64ee415488bc802b001c04880250a8e1af436e88370e1620b43ed91bf105e06ec3c5946d0b3e041c6f1818b053e00542b185af046e0dac8c74237846e104c4044015820e005404a895d19350a7e1a08d92802b19442c083f9026e4db4113823f002a044c14f82a71a750d066c393fd1b19062e2a386bd0dba20dc38581071bc620bc0dd85690682016c90583bf06c6060c0c543bf9602147457c434198d60d8c5764091a8da02440038df2863f097427c82bf28aa09ea15ac5c51c71090e36292c113624aba0cfc52f2885015e57a856b00ad0246003946d0122328a02bc4710bfa180c0a38f2900ae418207dc62928810246003946d01224b9c0cf80fb04850ab61ae856f0efd090e35c8de70b1a365c6c084590896109c42783b51ba60ad420d41ada7fa1c1c24f419fa8da001c39040fb8a7614bc6de833f1ba50246a3680071b2e30c41c586b91bce04cc2c684591bf2213c9608dfa801f04dc00640078122001c007813925c203ec0cf8bbb18ba0ad432681ad1921067e007813901f64b84012836117e6) (q (ReplayFast.packedGroup 6 0x8f4046800d004a194c0228315029e191418386df03a501160128e83105e06ec35a804521523ba448284c107d617742e1882506620e0c05d8c9a808b0094741882d237e20bc0dd86b5008a0f44774890509820fac2ee85c3104a0cc41c18c5f012a014c1d98306808b009474188350cde0114092400580b6001c0028997257e002c11c80731946103c07a8df91bf617146e98dbd0ca60c0433685290982101436386b908a6366407c85dd21360d2c30e80d881f310141f5879702a210ba07ac997257e36040058df90ca608e42ae808b072a36646fd83ff07ee171407c82bf28960a0c18082051a7d03c6141806c81b30544222407380b6001495f80d9000e265c329800b047205b40398d9901e2321c6e781a91ac903c6336830127b203c42ee80f50bbd01ce02d8005257e036400389970ca6002c11c816d022237446438dcf00e63592088c66d06024f6407885dd213603d62e1834b0c3a048c07a81108247433407a8df71b6e327420c812281eb433409e8405098244342f884450cde1cdc19788531032319404a864507bd03c618093d907d603c42d690f10222191429480f482a30cbc88640f5835231ea078c0f51bee36dc20c80f081eb1884202813d09823ba41a4843b0faa1f3c2cc84b30cbe19bc8df87db087a099c07a90c70a064a0c1cc8d7e827b43346ac84151b7619141b841118a5236da06cc05b000e001495f8653001608e42ae839527b2044406c86b9190d0446003800b0472194c002805b0aba0e543cb92bf27b20c0433680d90d723cec2028c9c81b3001c95f800b0602022c6cc89970ca608e41ff80f9005a1f2c069845913d20a7c40b811081a713fc9348c52800b51b4003800b0472016c09e8d9f000a03646e98da31b9a3214012800d029e3a2c069882f172606ec27d83eb02a103660b28025000a51b409e8d9f000e002c14e80d91d0620b48df88350e36372c42e8a1919020d8434240d9804a3a0c41a871b2402036418a88f924310596002946d027a158c6cf90cd000e321c6e4800b1b9e08e432e8dd10cda1914888833305a10016a36813d000e00142b18239001a10b46cf84b700160c0433691a2824b099c8d441238c8a114a078c4c102490016a36813d1b3e016c0b6800700160014078802527b21b7441b882d237e20bc0dd812307d605440c5835882a3194c11c85dd0d421abc9b682f10611048e77490a9061e07f2078cdbd194629e453e8df3042637e2002d46d000e002c9ec813d1b3e001401286dd105a20dc8df8123072203c442683d10a3a1c7a078c0250dba20b48df81232712036473f80458982011206cc39110990016003800b0cda51b409e90cd0ca608e4180800501b235ec6fb8db71bda191428540d99b3e158c07885dd06960362078c5631b3e1e5c06cc40523250016a36813d1b3e158c00382392222016c0b6829d075a0c3c4b880d306d2454405087930f22165423b92b30e4e001406c83371f9241fc0c8814b1e1642ec0f480f102a1053632c8e62827b04f4003823900b604dc006946d001605346b28d891ba6321c6e48dcf070a192c35c82d0829b51b409e805b000e08e409b800d001605346f98df91b0214bc0d68de6829b51b409e800700164f6402d8239026e003421684b71b3219b41808f4d1e960bf40b7845913d20a7c40b83b30d1104f602d800728da08e409b814d0c3a0c3c006842d001604f46c48dd31b9e192c949848c827b08e409b814d0c3a0034005813d1be637e46fd859104850536184830f046650ac1e0413d80164f641878239026e0034216861d1b320c0494982dc824b191471d41238d8a215c86389351bd1032626080c881a716140518d6b03b6048c92740c9880a197431086c527d60e5c42788510f3a1cd439b85b50f6e140c3ca80f480e719140d4405b800e08e4005946d00b60034009807509921cb455486210956102c241406f8ca60c3c184884d030208bca15405ba8da001c0058239002601d4396862100b60dac0ba82f70cba01bc16c85670cda464c20284c9060e01da037c3f90521016ea3680070026016c0a3856705b217f400580750e5a188432e81b30cda3a0c03b87eb00de41fc417864509ee098c62c405ba8da1cb4003800b00ea08e41fc805b1e7a25bc84d85250d5e1a840398391218e480442884c909b2120a03ac179097101ce1aa835704d603fc0ea81428027194c009406b85360c2202bc2390ca60c24392825704b20a6a025c1470916180c02b906111423192021c591007312bc021401384720c249ad8724800f001c03580390aae03240b280c9000e00e4035815f0aae004c006804b064e186c8ff839b253608dc03a81eb004a1ad437a802905ce3d94305807301a61f0c32180cb04de099414c858908b219b417a884f072248e2064c00700d600e41cd81eb0137155c01482e7019101ae1cd801300d60d44009806b0736001c01c809b08fa009411e8e83105e06ec35a8459090e0f8c1f7934906c20cd4181406b8736004c035839b0026001c01c809b08fa08f40928025011a253204dc39b0072004c01280070136003411f8231027a03e62bd855d0ffe03e41fb84e881370e6c01c8013004a001c045809b00d7070c322806a813708f40c3408b8aba016a022c6c10a6a485c41687db106a19bc01284052402197428182490be900e6009839b0e52) (ReplayFast.packedGroup 6 0xb1204cc35d04f6093a039c6c90d9e159a02fc6530472017c84d80730de6120404c409f8c420c1202fc05f013e02ca05dc5291dfd00a61cb8028816701cc4208239017204dc005862d0056021c018800526ce02cc18240b98c5a00d204fc5cb061250ac426402b932e00aa02fc23900e6194c02f809f0de61204164409f8472194c04f40b3a60a0f342578114814301cc420409f848a0c42039c6a90d3e1a9c355800b047219b403983d9034e0d9a04dc0a31172269204cc23310fd0236325815a8113193c0e84087800a342a042c93b05d901de06b87a280eb00143aa40738bba1bb4359406f800a339a036c00524b901ae2c88ecf0a2d018e002842119e5016e14b8f5f16a1015e32687b2808b0c3c11c804480a70f9c22a404b83be076c0808b9c809310d40b9824a806b00c400293268057001403040298d720df4322865b0c7206949a0884f24c61c0c2b685b4804f13042948158804710dc20e8f9c802f101c0cd401587f2426a004c64d23dd00160188009002a005c011800503d6031c015846e804700140638be1000a00ac1b7815f00e616846964017800a00ac07d80150012008c00b8005257e05b401380790112020c11e808d058221ec36e882f106a06ec32f932d11d215f432887b1091212841f591ab126e0d844e4402794fe251c4ea8a6b144e26ac50685290191005e00292bf1152393c002802900f2005c04682c10a6a074a011c0150012001401580fb006a0014a3680790182022404184bd004e0b0443d802307d60fbc15e4035800a00ac07d800511521d2401a4027804e29aa01ac005005201e44f180270786023473881d2804f29dc5138a7f0132296200bc9ab128e289c471851914850056004801504ba4c4441d801504ba1b443148eb91806001200ac005002a393c00b834f04f1005e0028015132e393c456946d0686047400b83b701821694013852515b5009e03c88bc802f009c00b814b018e19dc0418085128e283418088f111c50056a368005002a057c0438309067e05c48668035023a00ac1b780790b42146c24a4035823a29ac4d58a7712120c040314015800a51b4043830902e201e408e8015219a1bf401a83b7117900d60248a58802b021c184811d02e201e4041825b002a1ad41db88bd074e062200ac171002a251a004c03100120014a3684848013002400280c717c10026269800880530e8c1c9864714e100260028087061251b4004802909ba393c4418027002e050c060802b254a0dbc01a84bb0802139201ad0cd1c9e220c0138017028605c43d8857d009616ec250811d018e19dc04180850b1223540eb90570392035401a404b894243340138017028604740b880790a4a075c24a8035823a01e42278a6a805300140138017005205247388142805351b400280870612031c33b80c10056005c952836f097a00a457a856b006a077420080ee806b020c042888303921d7483f4029804e00ac1b788a9098e16846bb8525006a278c08e817100f2075c0db86b908b207bc40b882f0f323a0c2164009800a51b4043830902e2009c00b80090292050c08e88a91c9e01e426f83b109290026002808706120474a3680091c9e00a486683ab036500a6002946d0012169406088a90af612ec2de4009802e030495280c71d1e020c04285690b460ec400480cf063a2222002c031000900960e290c3038a38f4829401183c22e7a003c58d245a39aa002c005000e00440128997005208e4005804b001a1ca40bc809101661fac03b8283040500a60038011132e00140e5804b00521cb2025c6530aae057c30f805b225900a60038011132e00140e580291552192c00580750d86188404f84ab0e3611342c480b9219a034c22b4029800a00440e58007001600944cb80750cba08e40ba80b309060bdc14186210c8a1a1c924806c804b004400380050052012c01282390016194c006805301221ca40bc87eb00ee150435f864503a5012e01480050022072c003800b0ca6014c025872c80a7155c19380e28097012c003800b0052001400881cb1552072c325807502de0c8c86681568097001c00582390052001400881cb01220c04336809b0e5a43340b78075028e180c241862120ca1b0c32285c508ae11644f4844f09b61df471c871b03e6129425989d11d461a1a014c005000e00a403740118022001c0028239001a00a4005802500960c9c11c865302c221fc050847b26ea00ca025c1390e5205e403b854712be48f2014c2390ca60c3c4b880a100d61c940298277064e11ec0614011800e001411c800b00ae00a4918822d009602ec21684b71b3243343368301221e041406c84150846103c20c8333077214ec3108011191d03661808d9908b2051440b884f0d120ecc74a40bb801608e4918842d096e08b433683011e9a161c52d404b84720c9c0af8653009617742ef844304d6096414d82c28097015c0af844107ea0ff41b28ba28053001c00280570052002ca36872100ea2aa421686210e42120c2e28659116a111c5864029800e001402b800b04720274a3680bb15ea15ac025802902ea02cc127830b04d609349868352817725bc353822a80af0c2402b8327042a0a6a035c25704b201aa039c61501ed016e5b7827504e609b416193b305d64fc2029c6d3065101160ba800c800b001c11c800b00b6265c002800d026e))) (q (ReplayFast.packedGroup 6 0x32fa004c00500e600dc00b809b06ba161403b820f007a07ec1af8c37175a1adc29f8009188501de41c8128802f00dc03b8073000a005c35b86b9010a32ec09f8c32810b00dc03b80170d721adc0398035001a00140fd8031186e06d40528591011101de0028cb906be00c461a4017806a00dc006800500ee07ec0c68017011a0014254808500d5024642c9070802f01cc09f801680ef01cc01a803700ee02441af80a5002d02ae0188c38814b00140da813f1871005e00b8034812300d40068005011b32f40da938e80ef01cc01b85330b2216c43f991bf0a2e1fd40dd8005265a01dc65d813f010b0214107819f178d0216005940080ef14cc2c886c514020d7c1d792890c8e00c404a4073806a00dc006800500e601dc0da808503f60d7c0188891186a30e4999859101121dcc62140898b463af2042c03500ee06d40398037000a32e45aa8cbd03ee08a429985910d8a12a43fa87f70e661cd40428c330f7e2f1c32782e907521a4c9da8ec0810b00145aa81f70d720e343b98cc680ef01cc01b8005010a32e465d8b550d6e04640fb80890f7e051c03b912c81132d541638089178d02160398031006e0d7c0028c37167630d435b853f011a310a039c03500e6005a03bc0050b8e500428f4073810a00d201ec05907f222a40384037806e00d40028acd007a003456280730a8e21a201bc005006e01dc55e80858ff2016203bc005006e1b9c292800d158a06d456084a900d62b24002865b159501ce0028ac90c8a2b2a022c6c50b22130429386b72512201c123845b0efa4c840f280df0e0e124c16f8c1f0a0100f60028031007a2a9201bc00d000a005c01a8acd09a62a9401b803d871a0e2c5428045152100de2b58acd157e2b1429d8acb095e18948d084b700be00f45484017a71e00360028017001a2b3437286e7052a1b843648ac10a4a2afc35086bb158e101401b909f0b262b0a01bc3eb07de4ee455e400d8dae00d42698017000a00dc55e8073001a08e45488227150a1ad436b8085006900de01b8017000a01cc542838d10e221b436b8035075a1ad42d3805f15962a4455c864d06361af456185371582024455f84c3023e034201bc0d5002f005c3728005006e25fc00b86e5006a060405592a50032026400b86e500ee00dc01a81810ebe39dc039828b014a038c00280ef012625c45ec40ab806e005c372803500ee0604039867f015621040488603028e0a92055c00517b2038c05580ef012602940738e7702fe063c3878f5881df001466c40e7800a029473b854f0e1e3d840bd8ff6814b180c2a24037802e1b9401a8077030201cc071800506c6243c2a680370cfe2eb405280ab186a024c00e8077002e01cc7b1903f030a153c2a240a5908200741464037a54a1dc400c8099006d01de00b86e509a600d200bc07709a6039c00b8073014a038c0028cf301de002c07b8bd881f3089c15040f7850a311465b831b19b2343c1bd8cfc81df001407380a5188a001407380a5002e002c03980e319e6339c1c68d972551039e03980a501c600141b180ef0dd2039c99e8c39186e1ff43828837242e0a4a077c0e706c601cc0028017014a038c11d800b050a2eb461a838f0c9e21a200bc073014a038c03b80050062005c3a18363047630fc0098bad0c460e3c9b88292802f00c403980a501c600146228117002e051c00286e919e6021c2b3840506d641ba00bc073014a038c0188005188a045c67980870af6005c20280ef20e603d63108d1081df0294043800502ce03bc6888621026103be218807681cf134c03b40e3800a2d9c1b180311675029603b8073000a0a5490f84d3028e02945b08b5b16b22cec202811b06d641cc3108b64814b01cc14a807709a6051c90f80050192038c67680a519e1038e0028077243e134c0398295028e032437386e101c61a8429280e71a12338426087b30c9a44b45e940e7800a01dc90f84d300e60a540a380c90dce1494202836b20e618846728e670f9e1f6c9fe8cfa81c730fc61c8c43080a18841b590728193046408b8c36814b188432e866d210101de03980350dce0a5437086c90a4a1aec018800500ee0d7c59d8c3f186e30e420287fd0f9e1f6c0738a2880ef00146198cbd1976330c83884050f9e1f6c2ce8cbe80e70b9401a80a5018a03243b886e5000a05a437380730b6e01dc07e803101c60014073cc390b2630ea071c00506be32f42c98cbe80ef169c0e082e5006a1b9437086c900e61b9c2db836b014a0b2c0028169018a03243b8807701c6188456540e3800a2b1a03bc0050262444c4388ac1158e101438b919521f2079c2cb807681930b9401a86e10d4a0cf414a857f0192012c14040c985ca00d437080a50d420b8c36a85da814b0014172803500e61b8436480a501da03ac3eb40a58afe0b9401a80730dc248ec31d81db043a039c064404b8516012a039c005251a0f1407186e10dce0a5403986e506d600140b480a513fe008a052c6e5052a1b9c29286e100e60dac07180a4804704d40119157084a3e7a052c3c5000a3a1c4d787830b12044c0dc8cb1014a130405d84d704d1038e14a857f051600c402540d9800a310a06bc005060903560028aa481a71b8437386a10d9601642b240cf8dc21a842fc40cd800a337a064c47f019a375a063c56b0b061b8a061d23b0dc102cea038175042e) (q (ReplayFast.packedGroup 6 0x26e41cb8988817f01f4040807f138628ac02c80cd248623fa051c0e7014601f4040807f01be28ac52580bf0c7a164c069880a81bf020406f89db1c02279a073ca5100fa020403f89cf134628f433288fe81bf01f4040807b1396037c3e29437146d02fe03e89dd1496294405f8a2a81a71c2450a884507aa0332067d25f23fe1b2c05dd0010a4502564ce88ff1399012e0258a69010201ec42480950a96392a04ac8490e46028c04a942b28910256424808100fe0252025c08100fe012c424873b012b152c77b404b806203ba012c09501760d6c2b0855b09a600942bf804b010203bc424854b0571009604a80bb06b6134c2b0852501a6009406a88b102322db4496402581f6033c1ad85550ac2149407391cd004a03d2073c07d00f622ac43380e711f903ee9478848804b0094430927f1115009603e807b02362db401288cd0fb21c3424740f580fa01ec460887d13b2039e0fa848e81a7025405d835b0ac2156c26980d2819f0d6c269855b0ac2033c069c0131101033e1ad85250ac2155426980cf053a156c07388610afe012c06980ef85664f6a069c07f10921cec15540cf871e033c3a787d301a6047c26a84c10026221a069c0d50ffa249a067c07d00f6123c0e7811901a902ee04a807d010229040678709017615dc2ba8a0b098a16241b68a24819f29f453a808100fe202c31e40bb80fa020438488451481025607780951352020403e80ef012a290405d8a0b108a1fb438a87c901a502ee077809501ce229c73c8945148201f40408b730fda1c54067409589a60d6c292807d017603d404a80131102154444384c50b164d543f38735246a03da04ac2b306b6149403e808100fe21148d787e907d61a7407d80950c823cb442e40fb810201f442287ed0e2a1f9c3e98d830f9221d207ac0bb0026222a05dc0bb125a0d6c2af89fb2462284428e87a10f92263205dc35b0abe48c407a87ed0e2a02ec3e480fa817703d43f38735124e02ec49040fb81ea1f9c39a8987131202ee2c580bb01ef417442e40f580fa020442291b713ed03be03e808114ae28ac0778a15098a134c2bb80710fda1c543e4805881df0d6c29284d30aa248c403880cd1126046c5b640e789a6004a071c00512f9037e040807b00fe272c603863c81a7134c4a240cf8f9226a2027c005116d00d602980948027034c00940178c563382009c013002e0d8c0b680070c52021a009c0d3000a005c1b1816d000e344436180350026013c326838b0d72187432e80ce81a705b405cc62d000d005e0b68007017205b4003862d000a05b400380170c52036461f854d10624802068c4f11785031606284bc8187030c087836e8187030c0a340cf93d2116418940c98c9a0b42063c00519b5030e26382d4808714bc021408b9152022a052c3ef07e502161c3808481330014991401b805a006a048c0050799023632783a88113191c23440858c9a0ac2041c561094d01de17b864b0d0101ce1878309047224aa038c005187901be35c838b0c9a116a02cc005195d014e32d806a809f00145ec4049800a33f201ec117174100ee0028acc806f192c128402587de3bb2011c3a50372008a010c5c90bb9005e01880051889001e0068005006e001c0128d05002e4c8c0104025800a0d8c0104017801a00140038017019e2f441c58021806230f200bc6e10d4217e40068005000e2f440038005001a00dc2698c3d0d721b843658ceb0d42487c67f801708b24aa440b80cd00b233440998d02802f0014004c64d1a05001e00384d30011005635b86b9186d00260048007006e003400280170dc21b9c9c781b50d4214940108015004a05a401e8e5d0bb500960028009002e00dc00a86e7001a4e3c0da8021243e00140b48109059a0dac1344021801a12da00bc0370012005c003800d000a12dc2a48015004200ec01280490e1e41da024c18321f900960029439001a15ac16684e102fa01240ec800528720092024c1d912c100ee00693df00760a2c0d882690a1e15a201dc03b22fe40dc232919a80770034002870f000a50e40638025804a038a010c00d096e00dc00b8021051600f4218804923fe00ec2b4856b098e13bc02486f100a500f601e82cd009e423c0b9905e809f05dc0c19044807b42cc0bb90fc8043003425b8037002e19fc15d810900420b347bf90fc8043003425b8037000a06c413485690ad6142428691ff0042020c8c0804f025601c4098801b068a01ba00bc005186a0d8c66c401589521272004c037001a001400480150b02051c069856b228a038c0fb80c920c1005600680d3001a00247238099006e15241ae8651000a038c0fb8017007a1dfc02c80150996041c07f86a104720dbc291858900de49043fb879b1d0631146cb86b90a2501be00e80f5010d00f601b80e3001a00140a380c90ad639a43794017850a051c064856b20c1002600280090b0a19440618c45002e1af49078292802f163461d4009806e19442c280c3007a0d8c037803706c6001400480170b1a33f47778ce8802f00dc29f8585000e19441b1800500e616bc00b87cf237e260435d86e1095e3442039c5850ca21fd40dd80179dda0fac68985d6801314fc0424007806e0014039801706ba00f42c28077001232ec619811b000d02162c886c520e202440dd81771c5d001e01b8005197614fc66384af000e) (ReplayFast.packedGroup 6 0x9e3aa8060803b00740218005197d0076025802b0092007454a86bb0d960f141e4839105ee009c0228da900ae3702022c64b0cba1262013c01d004e0f141c88a950d964174025835b0a4a375407480ce8057134c009801d06b600ac9a685510089012e013804b00910116024802708ba00741ad85250089015e0138049014a3762025c4a909563762013c4d300260074015899706b6156c04185550092134c54d80d516162bcc57e838b004d0126024801d017a00aa024c005199d01165828afd16162ba425680531611010e0188043000a30ea021c043003a00ac9a6800519f63374021816d070a0eb400e802b00922f3c04d8ccf0c96011404d8a6927be2542024c01d079e193466e816d003a011667a80450095010e196801300f500760248005008633ec00e81af19f100e6057803a8057015c015803900620f3c0484057815e01ea025d23119d100ae02b800519ea33e467d802b006230ec35c804b109e004c5619231107a33a202bc039008700c40484039800a00e467e899700b22f3c32680430d7a00c401c83d30056116441792170a823372021c05900861af4015862519ea2f3c2a3937080870164018803907a630ec5e7804306c6022c56140438c9a18940158ccf08b212ac40b937d19f100e6021835b007215840578b0a8087010c1ad80390aaa33a2021c35b0072156c66e80390056009c260835b0a4a15842ad85550086333c05080af1512015c54d4043806200ac5a380d518e231f40aa80270c9a319c0508bb8807300c401c923119ea01bc63e8c8d20ba010c644406f99ea00e4918816d00fe01bc82e8dc1147601f46ef406f807233d403f86b9246200ac82e807300de033c0648c1080df1474021806f183101fe918807f1b3a41746d480431b4d00e64e28ce9015a16441ad8525015e41745838039161502b60188013160900ae01880e7071a0e2462d80ad00e600ac64740e7800a2d7201fc153105600fa071c08100e1037e005830901e2021a069c013157d00f601e8070809f0c9402740a7814e179a034c06907660ed4873409583e20252067c00519d9029e053834c80db00c40098ad700da355c3169231194e353c066852f095e014c6aa40bf87ee008205dc78121b102de288809b0fc1003e0078c1e808b003c02240b3801e0e72051c00f0ed102560078e0e810b157412f8786810312bc47d407f8abe0d6a03ec00f042501ee0028ac280b3001467d404f9f2e3ee42f78fcc804b31b45a880931785003e002800f004a0d8402c404b8c8a1162007c00512f2012c012804f000a00c4009887100f6007400786dd0a82256a03dc031121a009435a807b00fe089c11c88ed0c9a0e2c68b404f8d7a0092025c0b7009620bc002879d1346134c3e4890c809700144178973100a416a012c0250102012c0578878809700c4040804f00960094071807d2632273c42e865d137a1f9404a404f804a020406f804f11ea0e3c3a8870d0d3a02cc4e64081809e020400288ec8103037c071807d00f601fc0188081014602ec042877b0e221bac41081cd00e2123c066931910ba197429089690c3a4c3a05dc03112820204528800501be073435c86eb257225ca051c0a3015e228a051c0810062037c012807b00fe02143bd86eb039a0264038408181be038c03e807b00fe020405780a3010a1dec375848f017622040ff8870817701ec03f80850e2220842b08ca725fe187442e865d0a41028e4bc92bf11450206002805980622432025c04b004a01f403d88bf122e123c4d9404f809e020405180cd145600944e180e300fa01641cb92ed07aa2852051c02509a202fa04ac3d51371020604a880b0dee012c07d8081147a02ec42089da8103037c071809510161c240518805102e203438a8637009e009403e8081108a15dc34980e70ab64bfc06980cf02662172073c9b3140e0e243229340812b038c03e808100fe0254051863d0c82217497f8a3d0ab6211450340a380fa020451b88450af215d4501875b143d02563f68715004a01f403f809501c6020403f80a281bf012c040807f01be1fa434e88d70c7a237206fc0e30096233403e8081108a15e446283d51195013e025804f00fa020406f81cd0e9a1f8c5b9800512c5037e01289bd139a00940408e01139d034e03e807f134623fc4e740cf819e012c07d8025135a47344e140cf810201fc31e880d0e2a012c07d807d11fe01648e689828177020403d89be8147190407b404b81c6009402580a2815f00c400940a3800a254c01880a30a22028c00288ed00fa01ec03f80af12960de43cf81bf010a25e205bc00512a502ce040807f0c9218fc3488472815f254c1cb894a8147028c059807b010201fc80e80af146a4092057c081016601ec05180af206a168406f40af814602cc3b0925f0b42020403d9247204a033c36580bb09e6020403d876124be3fcc03f901d041202bc05b808100f6178430682db202d033e051807b010202cc3b09247204a497c7f985a12066034c27e902d0f820dac3298f2c8167168405180ef01ce01ec03f9247203202cc03f807b09ea497c7f7901f23fe033c33d84fd01a5039e05184f500f601fc72180e726a60e9470882c50d9a0f92073c07b014601fc81085a101cd03be9f98a350a961684051807d00f6401480386fb1ff9039e80f86fb2031037e37d903281a7)))) (q (q (ReplayFast.packedGroup 6 0xa6313801e804f0d6c00f40258c5a007a010c52f2511007e00f8021003e000400280f7000a01bc2978059095e014c05040218002045c010801f0116045a010c0050109007e010801f09a6037a00fc00500c600ec002803300ae009c35c801f06fe00a4239871308ae1a74333831b023e0ce400280a100c2009401b80f4806700844cb8032804f007c4f6869d004200a401380a0806700841728039006600ee0028082807300a42578038806700cc01cc00500dd00ce35c832d022a00cc31485c7003e02bc01d845b0e0a008429d8049022600e411f803d0bae0fac7c2801c807b1bc432880a903bd00e649888970de219441e481df025e37fa019c029003e14ac0434029800a0162010c0050122018c010812b003a00a40504025844e086c08c40218062029200fc04b00be0112000c3d5003e39dc67b84b7021e00840198553016a0884378801d07fe0fdc00085d90072028422a8065233a11ec22380fc8003007c0198221016a11d41ea801f19ee39dc25b810f004200cc110801d07ee009491480010472258481c803d216a00c402d8f4902da13cc8ce80a101e604142248447017a039c06480f1007e377417c808f012a16ca01ec15d037a09ec87081c701f5009600f8033044201e41fb827b02ba007c01982210aa639dc0614001803e00cc1ea92290aa6008473b8cf7021e12dc0029079004a00e411c88270002047402b4039803e00cc05a86f10aa600842ec80650f9500967b79077087241e2010c3d5003e008405a803880430f5400f80250baa0082012c01d0b061bc430e83d5003e39dc67b810f096e02fc0188043007a01540288025044225c40508455088e10d4818809301a1014600f8cf707aa001407a402580aa1874021803d07aa007c01886f119ee39dc01280d900a2496403f4051821e12dc0498001066e4052012c3eb07aa007c0188e7719ee043c325802500e21ae41c680731bba0bdc22f402587aa007c018801d0b0639dc67b810f096e009406f845f0d720e3403b402580b60094028405587aa007c00e85830de2187473b8cf7021e02f4056805507d60224050403d8b060f54002803d00ad01562ee89310b8602841058086807b007c67b858307aa00c437880bf1cee015468d82210a4a00ec49880a108aa021c03d810b007a019c077407b803e00741ea8e7719ee043c25b8005024a41d202ac01f0b0633dc00283ff1066039492883c680a3048c108404387aa00c43788931010e007c00283d51cee33dc087858302020232010c2210071007e1ea803907aa008400f805524521ef4093804307ee08c411c827b0796014403d80c101fa03ec07c84bb003a028404984ab088e40c200fc01f026e00ca046c04b01ae027c22786b90149007e1ea801f015e00ec0108553011a010c061c4c70b42478a046c5c1041a0682019c3d50071007e1ea810301860fe41ff833d020e48a4088801f0ca604b406f800b05061ae40258128803f0f5408180c307f20ffc19e810724520444002801f01fe11ec1fb84c7020a00cc928942507b60b5c35d8109014a1ae41d0813b13d100ce1ea80c307f204141ff8103067a041c914918102220644002801f01fe11ec1fb803307d6032c11281ed04fa0bdc17083170c3a08d41a3810f004a116c6ee86f701ce01fc04680ac81970ffc002801f01fe0fdc01982550195041e002870e8207030c002801f07fe0fdc07f870f032200cc10f86ab00421bcc2e9827c818700841ea80430071008600284c70de2160c27384e3021a040c33180210d42172c2e3801f0ade13ac0614103821a03fc27386f1000a015408185d7003e11ea081c2390dde174408185830b02460430e8106821b138c27385810b061bbc378861f0bba175c30e81312302040c083c03104e216041ea857b096e043c2c18025021a041433681090252041c81d82a32299040e00284c70d9e0bfc081821906760caa098c4e30c3e139c378924a8253021c09480a082570cb406b407380e60322094c1090569041e03f81071cc5049622380f4815306040544123888e028208ec061012603d2044c08920ce047208bc00d007103be0778117017901f603e90f721fe10947c6407d80fa107c20e8f9280fb3e2c21b90f880e73a0403e402780e6009a08ec64526f9005e00b80828237001408d409f800a027a08dc0131595046647b808681bf001405240258d72009472640a1800a0282013c02701bd00f6013803c804b009c01240d1804e034201dc0270075021e0138086822b009c1c0405b804e016a088c02708cd043e013842c821b009c129410b804e042a084c0270601041e013810c820b009c98d4101804e05ba07ec02713e503ee01388e281f3009c53f40f7804e33ca07ac02719b103c60138c0481df009c63640e7804e366a064c0271b2102f60138b8a815b009c5d540a5804e3112050c0271a1d02460138cc88107009c673407f804e30c203ec027184901ee013890880df009c6824063804e32da030c02717b101660138d1080af009c5b3404b804e3662024c6b910861f4c3c68a6101f21a6a022c0271b2d00e601c8027800a009a006c00d06b5010e2a987fa801b1584316800c805700ac0578ad9079e00ac021861d008a487c0674045808618846b140439aba010c0188c5906fe3452021cd630062316435c84af0c5e3582015c03100c5) (q (ReplayFast.packedGroup 5 0x3cc00784a301b9000e013801b002a05b400882310472001c012800d005600fc005803d07d601842028047086e036c01b800304c21f5c019806d26c23d0c053400381b6003400384f3004a0b2c2d1919503e2124405980030145011e00386c7080a003401280270a4a3ee431080419a06164484f8ce4807f004411c8025001a00fa00dc01104720094006801b00ea00fe06280528057001c010c4f306d5006e006801100621dc407580128023009400885d90d420122008c0250072001c00680270a4a00c432186f10ca619440248067096e1a8400585db01c60fac35c802b002a006c22d80410e0a065c0238ee900420042015c00d0ca2012a003c025000e00fc0154053806a1f5a025c031096e004a003c039004e001c0678057009500fe0298048800f0094013803f00ae001a01fccf100be01bc012800d0cba1884257800b018a19d47a9803e80df0034675405f801a00c41c2838900de017c5a2809b00e501d601880138026002a01ac0ed006901ce01884b70102002a030ccff095e3422008c011095212bc5c440138026046c06a84af00c1018e0b5806302c5006e0128231003501c603a80b680df01d421f402380ea008a00fc5f9003d01b603a814080d701d4296406780ea1442032d38f003d018e918801e80c301d404c405f80ea2eda02dd1f3003d01662b0801e80af156400f40558aaa007a029c6cb003d0146364801e805701d4015403b80ea01b201ac075062d005e03a8cc2802b157c00f400b803e002c0028035002a015400b921e802b0144002800b006200d461b8385002a3394310862f19c500d600f862d0075002e00f8031000a012c0058c432462007c005804b006200d41e78070806b001405585290069002e00f905d003e002c002804b00ae14a402c85610c5a016c67f80531a0d016e27984050c421dda02cc01f0c5a007c005852900ae01441c286b70096001465391a10c4233fc213867900d5002e02b8051070a001402286b7007e033c0058bcd092e196c677403f8c4200fc6774057803e00140258057246233c202bc01f0a5201440258005004a329c68180e9072e32d202ac00519c101460288075000a331a028c01f00ea01440258039004e1564015852500ea00140588cc280a3007c03a804b004e15840028cc0809702e400f40498dc2007a010c049000a012c0108031186d008603a80cd00da07e41c486b9004233943228ce28097007c1e78031000a034a024c0c7008b271400f40438396007a01fc6450299006e120801a801b003400f403d8a2a10dc214841d1f5100ee00f835b0abe001a01cd05d003d00de857841f216900ce895841f2249) (ReplayFast.packedGroup 3 0x1c11c800e8023066c017816a801f190c006c039004a0482003c003004e001c02c804302d1001e0128027000e000402b8064800f000c013806b000e00260ca8168800f001c0048bd0800f001c006869926c2168c005807d076a16ac8b884371f45003601c800302d609fc016800704c20bbc062805d00d2101401140078c8600e404b40038072001c006802100060314007800a8007000c008826504de001c2798025001a003c00584ed0b4619d400e85931daa43ac00b400f804e006c001819700220994137800d002a05b400380250a4a018420286c7001e18842148040801f03848579147224a43e483982cf03c6))) (q (ReplayFast.packedGroup 2 0x122000c0270006003402c801500120004292803106d600940b5802d04c203141718023001600f403083eb240610140388069003a4af401d400d82d2000a004c003004e0654018800900aa004c8ee801900c5001e11c800c8003001c0018027001e0654004805b003e08e4000804d1fe2172404e8400801f) (q (ReplayFast.packedGroup 1 0xc013800d00720044000819300b20024005807d00c209fc13e80111c0a4d8411c806d009e029c20f8437076a02ec839400185de0004014800100a2) (ReplayFast.packedGroup 0 0x1402280250002009c00680590012000c06284b70ca209fc00380348007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38000 : (runProg 6 (evenMask 217) (s38000,get4 s38000 0) p38000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h117 h120 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z6927,(R u1 Z4 1)⟩,⟨Z781,Z4571,Z781,Z781⟩,⟨(R Z1760 u100 100),(R Z5264 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,(R Z5894 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4011,Z7172,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4734,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1968,Z5385,Z1968,Z1968⟩,⟨Z2888,Z6216,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R Z4240 u117 117),(R Z7483 u80 80),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z4873 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R (R Z5490 u27 27) u117 117),Z2212,Z2212⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6492,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R Z4369 u93 93),Z7809,Z557⟩,⟨(R u62 Z1509 62),(R Z4987 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),(R Z5650 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6761,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3832,Z6981,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4610 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1826 36),(R Z5294 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2672 36),Z5980,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z292,(R Z4038 u120 120),Z7241,Z292⟩,⟨Z1078,(R Z4781 u120 120),Z1078,Z1078⟩,⟨Z2030,(R Z5413 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6281,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4275,Z7612,Z461⟩,⟨(R u121 Z1265 121),Z4921,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,(R Z5532 u93 93),Z2240,Z2240⟩,⟨Z3351,Z6596,Z3351,Z3351⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4410 u93 93) u120 120),Z7844,(R (R Z597 u80 80) u92 92)⟩,⟨Z1584,Z5040,Z1584,Z1584⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5757 u117 117),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3595,Z6852,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7038 u80 80),(R u1 Z41 1)⟩,⟨Z907,(R Z4643 u109 109),Z907,Z907⟩,⟨Z1871,(R (R Z5323 u27 27) u117 117),Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z6052,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4079,(R Z7301 u80 80),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z4804 u27 27),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5436 u27 27),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6341 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z486,(R Z4303 u120 120),Z7698,Z486⟩,⟨(R (R Z1339 u94 94) u122 122),Z4941,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2256 36),Z5598,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3424,Z6660,Z3424,Z3424⟩⟩,⟨⟨Z652,Z4441,Z652,Z652⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5205 u120 120),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5793 u109 109) u120 120),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3663,Z6876,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R Z7078 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4699 u120 120),Z969,Z969⟩,⟨Z1927,(R Z5348 u117 117),Z1927,Z1927⟩,⟨(R u63 Z2836 63),Z6128,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,Z7390,(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4834 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z5468 u27 27),Z2173,Z2173⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6424,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4336 u27 27),Z7785,Z535⟩,⟨(R u28 Z1407 28),(R Z4961 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2287,(R Z5621 u117 117),Z2287,Z2287⟩,⟨Z3489,Z6727,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),Z4535,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z5830 u109 109),Z2613,Z2613⟩,⟨Z3722,Z6894,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z6934 u80 80),(R u1 Z13 1)⟩,⟨Z811,Z4582,Z811,Z811⟩,⟨Z1805,Z5270,Z1805,Z1805⟩,⟨Z2656,Z5910,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4016,(R Z7193 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z4743 u109 109),Z1032,Z1032⟩,⟨Z1975,(R Z5392 u109 109),Z1975,Z1975⟩,⟨(R Z2902 u64 64),(R Z6236 u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,Z7534,(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),(R (R Z4879 u109 109) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2220,(R (R Z5500 u27 27) u120 120),Z2220,Z2220⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z563 28),(R Z4387 u93 93),Z7823,(R u28 Z563 28)⟩,⟨(R u62 Z1516 62),(R Z5009 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z5723,Z2401,Z2401⟩,⟨Z3563,(R Z6785 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7008,(R u65 Z29 65)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4622 u109 109),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1830 36),(R Z5304 u120 120),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6004,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z296,Z4044,Z7267,Z296⟩,⟨Z1083,Z4788,Z1083,Z1083⟩,⟨(R u36 Z2041 36),(R (R Z5421 u27 27) u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2959 121),(R Z6296 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,Z4280,Z7624,Z472⟩,⟨(R u121 Z1277 121),Z4926,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2244 36),(R Z5544 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3357,Z6612,Z3357,Z3357⟩⟩,⟨⟨Z603,(R Z4415 u93 93),Z7852,Z603⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5051 u117 117) u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2461,(R (R Z5765 u109 109) u120 120),Z2461,Z2461⟩,⟨Z3611,Z6856,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7050,(R u65 Z63 65)⟩,⟨Z917,Z4656,Z917,Z917⟩,⟨Z1885,(R Z5329 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6076,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4086,(R Z7306 u80 80),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R (R Z4809 u27 27) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5441 u27 27),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6356,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z490,(R (R Z4313 u27 27) u93 93),Z7717,Z490⟩,⟨Z1381,Z4945,Z1381,Z1381⟩,⟨(R u36 Z2260 36),(R Z5604 u117 117),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3443,Z6681,Z3443,Z3443⟩⟩,⟨⟨Z663,Z4452,Z663,Z663⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5211 u27 27),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5800,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3674,Z6880,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,Z7146,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4703,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1945 u46 46),(R Z5369 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 Z2843 63),Z6156,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4192,(R Z7440 u80 80),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z4851 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u122 122),(R (R Z5473 u27 27) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3192 62),Z6440,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4343 u27 27),Z7789,(R Z544 u79 79)⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R Z4966 u93 93),(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,⟨(R Z2293 u100 100),(R Z5627 u109 109),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3501,Z6736,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R Z4540 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5232 u93 93) u120 120),Z1706,Z1706⟩,⟨Z2629,(R Z5843 u117 117),Z2629,Z2629⟩,⟨Z3738,Z6898,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z6942 u80 80),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z4591 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u103 103),(R Z5277 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z5942,Z2660,Z2660⟩⟩,⟨⟨Z264,Z4022,(R Z7198 u80 80),Z264⟩,⟨Z1047,(R Z4769 u27 27),Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z5398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),Z6248,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z436,(R Z4258 u93 93),Z7563,Z436⟩,⟨(R u84 Z1220 84),(R Z4885 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2225,(R (R Z5506 u27 27) u120 120),Z2225,Z2225⟩,⟨Z3323,Z6528,Z3323,Z3323⟩⟩,⟨⟨Z574,(R Z4394 u93 93),Z7828,Z574⟩,⟨Z1553,Z5022,Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z5736,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3581,(R Z6790 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7022,(R u65 Z33 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4632 u109 109),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u36 Z1834 36),(R Z5310 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2729,Z6020,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z304 7),Z4059,Z7278,(R u7 Z304 7)⟩,⟨Z1100,Z4794,Z1100,Z1100⟩,⟨(R u36 Z2048 36),(R (R Z5426 u27 27) u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2963 121),(R Z6316 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,Z4286,Z7631,Z478⟩,⟨(R u28 Z1291 28),Z4930,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2248,Z2248⟩,⟨Z3382,Z6632,Z3382,Z3382⟩⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨Z1609,Z5195,Z1609,Z1609⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3642,Z6861,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7062,(R u65 Z67 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4663 u120 120),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1895,(R (R Z5337 u93 93) u120 120),Z1895,Z1895⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6092,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4096,Z7340,(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z4821 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5457 u27 27),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6380,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4318 u27 27),Z7729,(R Z514 u27 27)⟩,⟨Z1387,Z4950,Z1387,Z1387⟩,⟨Z2271,Z5610,Z2271,Z2271⟩,⟨Z3455,Z6708,Z3455,Z3455⟩⟩,⟨⟨(R Z678 u46 46),Z4461,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5215 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2590 114),(R Z5812 u117 117),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3991 u27 27),Z7155,(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),(R (R Z4712 u117 117) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R Z5374 u109 109),Z1951,Z1951⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6176 u80 80),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z387,(R Z4200 u93 93),(R Z7457 u80 80),Z387⟩,⟨(R u71 Z1174 71),Z4859,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),(R (R Z5478 u27 27) u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3207 126),Z6460,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,(R Z4352 u27 27),Z7794,Z548⟩,⟨Z1461,(R (R Z4975 u93 93) u117 117),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z5633,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z6744,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4546,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1727 36),(R Z5239 u109 109),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2634,(R Z5848 u117 117),Z2634,Z2634⟩,⟨Z3756,Z6909,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z6973,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4601,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1822 36),(R Z5287 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2664,Z5964,Z2664,Z2664⟩⟩,⟨⟨Z270,Z4031,Z7208,Z270⟩,⟨(R (R Z1074 u93 93) u117 117),Z4775,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5408 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6268,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,Z4264,Z7598,Z453⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨Z2236,(R Z5516 u93 93),Z2236,Z2236⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z4405 u93 93) u117 117),Z7832,(R (R Z593 u80 80) u92 92)⟩,⟨(R u63 Z1562 63),(R (R Z5032 u109 109) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2420 63),(R Z5748 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3586,Z6817,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7029,(R u1 Z37 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z4636 u109 109) u117 117),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u36 Z1838 36),(R Z5318 u27 27),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2740 u61 61),Z6036,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4064 u27 27),Z7287,(R u7 Z314 7)⟩,⟨Z1105,(R (R Z4799 u27 27) u93 93),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5432 u27 27),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6332 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z482,(R Z4298 u117 117),Z7672,Z482⟩,⟨Z1313,Z4935,Z1313,Z1313⟩,⟨Z2252,(R (R Z5578 u93 93) u120 120),Z2252,Z2252⟩,⟨Z3388,Z6648,Z3388,Z3388⟩⟩,⟨⟨Z625,Z4435,Z625,Z625⟩,⟨(R u28 Z1617 28),(R Z5200 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2491,(R (R Z5783 u117 117) u120 120),Z2491,Z2491⟩,⟨Z3653,Z6867,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3914 u27 27),(R Z7070 u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4668,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5343,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2826,(R Z6112 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R Z4108 u117 117),Z7381,(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z4829,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),(R Z5462 u27 27),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3081 28),Z6404,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4330 u27 27),Z7778,(R Z519 u27 27)⟩,⟨(R Z1391 u92 92),(R Z4956 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2278,Z5615,Z2278,Z2278⟩,⟨Z3471,Z6714,Z3471,Z3471⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4519,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5220 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z5820 u109 109) u120 120),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3715,Z6889,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z3999,Z7165,Z194⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4721 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1960,(R Z5379 u120 120),Z1960,Z1960⟩,⟨Z2879,Z6192,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z402 1),Z4214,(R Z7472 u80 80),(R u1 Z402 1)⟩,⟨Z1186,(R Z4865 u120 120),Z1186,Z1186⟩,⟨Z2198,(R (R (R Z5484 u27 27) u109 109) u117 117),Z2198,Z2198⟩,⟨(R u63 Z3230 63),Z6476,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z553,(R (R Z4359 u27 27) u120 120),Z7799,Z553⟩,⟨(R Z1471 u61 61),Z4981,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2321 u61 61),(R Z5644 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,Z6756,Z3531,Z3531⟩⟩,⟨⟨Z774,Z4556,Z774,Z774⟩,⟨(R u114 Z1755 114),(R Z5244 u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2643,(R Z5866 u120 120),Z2643,Z2643⟩,⟨Z3762,(R Z6917 u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z6928,(R u1 Z5 1)⟩,⟨Z782,(R Z4575 u117 117),Z782,Z782⟩,⟨Z1765,(R Z5265 u120 120),Z1765,Z1765⟩,⟨Z2651,Z5898,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R Z7173 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4735,Z1023,Z1023⟩,⟨Z1972,(R Z5386 u117 117),Z1972,Z1972⟩,⟨Z2897,Z6220,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),(R Z4243 u120 120),(R Z7484 u80 80),(R u65 Z421 65)⟩,⟨(R Z1204 u20 20),Z4874,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2213,(R (R Z5491 u27 27) u120 120),Z2213,Z2213⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6500,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4379 u93 93),Z7810,(R u28 Z558 28)⟩,⟨(R u62 Z1510 62),(R Z4988 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),(R Z5713 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6762,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z6983,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1827 36),(R Z5295 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2674 36),Z5984,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z293,(R Z4039 u120 120),Z7264,Z293⟩,⟨Z1079,Z4782,Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R Z5415 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z4276,Z7615,Z467⟩,⟨(R u121 Z1270 121),(R Z4922 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z5533 u93 93),Z2241,Z2241⟩,⟨Z3352,Z6597,Z3352,Z3352⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4411 u93 93) u120 120),Z7845,(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5047 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5758 u120 120),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3596,Z6853,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,Z7041,(R u1 Z42 1)⟩,⟨(R u114 Z908 114),(R Z4644 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1873,(R (R Z5324 u27 27) u120 120),Z1873,Z1873⟩,⟨Z2772,Z6056,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R Z7302 u80 80),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R (R Z4805 u27 27) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5438 u27 27),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6344 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z487,Z4306,Z7701,Z487⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4942,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2257 36),Z5599,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3425,Z6664,Z3425,Z3425⟩⟩,⟨⟨Z653,Z4443,Z653,Z653⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5206,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,(R Z5794 u109 109),Z2507,Z2507⟩,⟨Z3668,Z6877,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R Z7081 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z4700 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5349 u120 120),Z1928,Z1928⟩,⟨Z2837,Z6136,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4116,Z7392,(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z4835 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R (R Z5469 u27 27) u117 117),Z2175,Z2175⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6428,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4339 u27 27) u109 109),Z7786,(R Z540 u79 79)⟩,⟨(R u28 Z1410 28),(R (R Z4962 u27 27) u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2289 u100 100),(R Z5622 u120 120),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3495,Z6729,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),Z4536,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5228 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2619,Z2619⟩,⟨Z3733,Z6895,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z6937 u80 80),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4583,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5273 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2657,Z5918,Z2657,Z2657⟩⟩,⟨⟨Z247,(R Z4019 u109 109),(R Z7194 u80 80),Z247⟩,⟨Z1034,Z4744,Z1034,Z1034⟩,⟨Z1976,(R (R Z5393 u109 109) u117 117),Z1976,Z1976⟩,⟨(R Z2903 u64 64),Z6240,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u27 27),Z7538,(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R (R Z4880 u109 109) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2222,(R Z5501 u27 27),Z2222,Z2222⟩,⟨Z3320,Z6516,Z3320,Z3320⟩⟩,⟨⟨Z564,(R (R Z4390 u93 93) u109 109),Z7824,Z564⟩,⟨(R u62 Z1518 62),Z5010,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2402,(R Z5725 u109 109),Z2402,Z2402⟩,⟨Z3564,(R Z6786 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7012,(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4623 u109 109),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1831 36),Z5305,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u84 Z2701 84),Z6008,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z297,Z4055,Z7273,Z297⟩,⟨Z1088,Z4789,Z1088,Z1088⟩,⟨(R u36 Z2042 36),(R (R Z5422 u27 27) u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2960 121),(R Z6300 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,(R Z4282 u109 109),Z7625,Z473⟩,⟨(R Z1282 u93 93),Z4927,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2245,(R Z5557 u93 93),Z2245,Z2245⟩,⟨Z3372,Z6616,Z3372,Z3372⟩⟩,⟨⟨Z606,(R Z4416 u93 93),Z606,Z606⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5054 u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2463,Z5769,Z2463,Z2463⟩,⟨Z3613,Z6857,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7053 u80 80),(R u65 Z64 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4659 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1888,(R Z5333 u93 93),Z1888,Z1888⟩,⟨(R u62 Z2786 62),Z6080,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4087,Z7323,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1129,(R (R Z4810 u27 27) u120 120),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5454 u27 27),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6360,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z491,(R (R Z4315 u27 27) u93 93),Z7723,Z491⟩,⟨Z1384,Z4947,Z1384,Z1384⟩,⟨Z2261,(R Z5605 u120 120),Z2261,Z2261⟩,⟨Z3445,Z6685,Z3445,Z3445⟩⟩,⟨⟨(R Z675 u46 46),(R Z4453 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,(R Z5212 u27 27),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5807 u117 117),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3675,Z6881,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),Z4704,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1948 u46 46),(R Z5370 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2848,Z6160,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z367 71),(R Z4194 u27 27),(R Z7441 u80 80),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z4852,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2185 u122 122),(R Z5474 u27 27),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6444,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4344 u27 27),Z7790,(R Z545 u79 79)⟩,⟨Z1450,(R Z4968 u93 93),Z1450,Z1450⟩,⟨(R Z2294 u100 100),(R (R Z5628 u109 109) u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z6740,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4542 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5233 u93 93),Z1712,Z1712⟩,⟨Z2630,(R Z5844 u120 120),Z2630,Z2630⟩,⟨Z3739,Z6899,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z6950,(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z4594,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1819 36),Z5278,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2661,Z5950,Z2661,Z2661⟩⟩,⟨⟨Z267,Z4023,(R Z7199 u80 80),Z267⟩,⟨Z1049,Z4771,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5399 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),Z6252,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,(R Z4260 u93 93),Z7566,Z440⟩,⟨Z1222,(R Z4886 u120 120),Z1222,Z1222⟩,⟨Z2226,(R Z5510 u93 93),Z2226,Z2226⟩,⟨Z3324,Z6532,Z3324,Z3324⟩⟩,⟨⟨Z576,(R Z4396 u93 93),Z7829,Z576⟩,⟨Z1555,(R Z5026 u120 120),Z1555,Z1555⟩,⟨(R u63 Z2413 63),(R Z5744 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3582,(R Z6791 u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7024,(R u65 Z34 65)⟩,⟨(R u114 Z897 114),(R (R Z4633 u109 109) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1835 36),(R Z5314 u27 27),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z305 7),Z4060,Z7283,(R u7 Z305 7)⟩,⟨Z1101,(R Z4795 u117 117),Z1101,Z1101⟩,⟨(R u36 Z2049 36),(R (R (R Z5427 u27 27) u93 93) u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6320 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z479,Z4294,Z7655,Z479⟩,⟨(R u28 Z1299 28),Z4932,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2249,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2249,Z2249⟩,⟨Z3384,Z6636,Z3384,Z3384⟩⟩,⟨⟨Z620,Z4431,Z620,Z620⟩,⟨(R u28 Z1611 28),Z5197,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5779 u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3645,Z6864,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z7063,(R u65 Z68 65)⟩,⟨(R Z943 u27 27),Z4665,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R Z5338 u93 93),Z1897,Z1897⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6100,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4103,Z7342,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4824 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),(R Z5459 u27 27),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3060 121),Z6392,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,(R Z4319 u27 27),Z7769,Z515⟩,⟨(R Z1388 u92 92),(R (R Z4952 u27 27) u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2272,Z5612,Z2272,Z2272⟩,⟨Z3456,Z6709,Z3456,Z3456⟩⟩,⟨⟨Z683,Z4463,Z683,Z683⟩,⟨(R u1 Z1677 1),(R Z5217 u27 27),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2598 114),(R Z5814 u120 120),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3710,(R Z6886 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3992 u27 27),Z7156,(R u84 Z181 84)⟩,⟨(R u84 Z1012 84),(R Z4714 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1954,Z5375,Z1954,Z1954⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6180,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4201,(R Z7458 u80 80),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z4860 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z5479 u27 27),Z2189,Z2189⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6464,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4355 u27 27) u117 117),Z7795,(R u28 Z549 28)⟩,⟨Z1464,(R (R Z4976 u93 93) u120 120),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5635 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z6749 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4548,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5240,Z1743,Z1743⟩,⟨Z2635,(R Z5850 u120 120),Z2635,Z2635⟩,⟨Z3758,Z6911,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z6975,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4603,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1823 36),(R (R Z5288 u109 109) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,Z5968,Z2665,Z2665⟩⟩,⟨⟨Z288,Z4032,Z7220,Z288⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4776 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5409 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4271,Z7602,Z456⟩,⟨(R u57 Z1242 57),(R (R Z4898 u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R (R Z5517 u93 93) u117 117),Z2237,Z2237⟩,⟨Z3335,Z6584,Z3335,Z3335⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4406 u93 93) u117 117),Z7833,(R Z594 u80 80)⟩,⟨(R u63 Z1568 63),Z5037,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2423,(R Z5750 u120 120),Z2423,Z2423⟩,⟨Z3589,Z6848,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7030,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z4637 u109 109) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1839 36),(R (R Z5319 u27 27) u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2741 u61 61),Z6040,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4068 u93 93),Z7289,(R u7 Z315 7)⟩,⟨Z1108,(R Z4800 u27 27),Z1108,Z1108⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5433 u27 27),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z3018,(R Z6336 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z483,(R Z4299 u117 117),Z7674,Z483⟩,⟨Z1322,(R Z4937 u27 27),Z1322,Z1322⟩,⟨(R u36 Z2253 36),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3412,Z6649,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4436,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1618 28),Z5201,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5784 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3656,Z6868,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z3947,(R Z7073 u80 80),Z88⟩,⟨(R u84 Z950 84),(R Z4695 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5344 u109 109),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u63 Z2827 63),Z6116,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4110 u120 120),Z7384,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z4830 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),(R Z5464 u27 27),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u28 Z3091 28),Z6408,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z522,(R Z4331 u27 27),Z7779,Z522⟩,⟨(R Z1392 u92 92),(R Z4957 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2280,(R Z5617 u109 109),Z2280,Z2280⟩,⟨Z3472,Z6723,Z3472,Z3472⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4523 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5222 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5821 u109 109),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3716,Z6890,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4000,Z7167,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4722 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1962,Z5380,Z1962,Z1962⟩,⟨Z2882,Z6200,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z404 1),Z4218,(R Z7473 u80 80),(R u1 Z404 1)⟩,⟨Z1197,Z4866,Z1197,Z1197⟩,⟨Z2200,(R (R (R Z5485 u27 27) u109 109) u120 120),Z2200,Z2200⟩,⟨(R u63 Z3231 63),Z6480,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4362 u27 27),Z7801,(R u28 Z554 28)⟩,⟨(R Z1472 u61 61),(R Z4983 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2386 126),Z5645,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z6757,Z3533,Z3533⟩⟩,⟨⟨Z777,(R Z4559 u109 109),Z777,Z777⟩,⟨Z1756,Z5245,Z1756,Z1756⟩,⟨Z2645,(R (R Z5869 u117 117) u120 120),Z2645,Z2645⟩,⟨Z3763,Z6920,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z6929,(R u1 Z6 1)⟩,⟨Z783,(R Z4578 u120 120),Z783,Z783⟩,⟨(R u36 Z1773 36),Z5266,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,Z5902,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,Z7176,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z4736 u27 27),Z1025,Z1025⟩,⟨Z1973,(R Z5387 u120 120),Z1973,Z1973⟩,⟨(R Z2899 u64 64),Z6224,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4244 u120 120),(R Z7485 u80 80),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z4876 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2214,(R Z5492 u27 27),Z2214,Z2214⟩,⟨Z3317,Z6504,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z560 28),(R Z4382 u93 93),Z7813,(R u28 Z560 28)⟩,⟨(R u62 Z1513 62),Z4989,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2394 126),Z5718,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,(R Z6764 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7003,(R u65 Z27 65)⟩,⟨Z859,Z4615,Z859,Z859⟩,⟨(R u36 Z1828 36),Z5296,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2683 36),Z5988,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z294,Z4042,Z7265,Z294⟩,⟨Z1080,(R Z4784 u27 27),Z1080,Z1080⟩,⟨(R u36 Z2036 36),(R (R Z5418 u27 27) u93 93),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2957 121),Z6288,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,Z4278,Z7616,Z469⟩,⟨(R u121 Z1271 121),(R Z4923 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R Z5534 u93 93) u109 109),Z2242,Z2242⟩,⟨Z3353,Z6600,Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z4412 u93 93) u120 120),Z7847,Z599⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5048 u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5759,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3609,Z6854,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z7048,(R u1 Z43 1)⟩,⟨(R u114 Z909 114),Z4654,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1876,(R Z5325 u27 27),Z1876,Z1876⟩,⟨(R u62 Z2774 62),Z6060,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4083,(R Z7303 u80 80),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z4806 u27 27),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5439 u27 27) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6348 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z488,Z4307,Z7702,Z488⟩,⟨Z1378,Z4943,Z1378,Z1378⟩,⟨Z2258,(R Z5600 u109 109),Z2258,Z2258⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨Z654,Z4450,Z654,Z654⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5208 u27 27) u93 93),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5797,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,Z6878,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,Z7094,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z4701,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z5350,Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6144,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4189,Z7396,(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z4836,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R (R Z5470 u27 27) u120 120),Z2177,Z2177⟩,⟨(R (R Z3121 u92 92) u122 122),Z6432,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4340 u27 27) u109 109),Z7787,(R Z541 u79 79)⟩,⟨(R u28 Z1413 28),(R (R Z4963 u27 27) u120 120),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2290 u100 100),Z5623,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3498,Z6731,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z4538 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5230 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R (R Z5833 u109 109) u117 117),Z2620,Z2620⟩,⟨Z3735,Z6896,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R Z6940 u80 80),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4584,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5274 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2658,Z5926,Z2658,Z2658⟩⟩,⟨⟨Z259,(R Z4020 u109 109),(R Z7195 u80 80),Z259⟩,⟨Z1044,Z4749,Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R Z5394 u109 109) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2904 u64 64),Z6244,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4255 u27 27),Z7551,(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z4881 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2223,(R (R (R Z5503 u27 27) u117 117) u120 120),Z2223,Z2223⟩,⟨Z3321,Z6520,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4391 u93 93) u109 109),Z7825,(R u28 Z565 28)⟩,⟨(R u62 Z1519 62),Z5014,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2404 63),(R (R Z5729 u109 109) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,(R Z6788 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7016,(R u65 Z31 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z4624 u109 109),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u36 Z1832 36),(R (R Z5307 u117 117) u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6012,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z298,Z4056,Z7275,Z298⟩,⟨Z1090,Z4790,Z1090,Z1090⟩,⟨Z2044,(R (R (R Z5423 u27 27) u93 93) u109 109),Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z6304 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,(R Z4283 u109 109),Z7627,Z476⟩,⟨Z1288,Z4928,Z1288,Z1288⟩,⟨Z2246,(R (R Z5559 u93 93) u109 109),Z2246,Z2246⟩,⟨Z3373,Z6620,Z3373,Z3373⟩⟩,⟨⟨Z609,Z4427,Z609,Z609⟩,⟨Z1606,(R Z5193 u27 27),Z1606,Z1606⟩,⟨Z2472,(R Z5770 u117 117),Z2472,Z2472⟩,⟨Z3619,Z6858,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7056,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z4660 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z5335 u93 93),Z1893,Z1893⟩,⟨(R u62 Z2787 62),Z6081,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z334,(R Z4091 u109 109),Z7337,Z334⟩,⟨(R u7 Z1132 7),(R Z4811 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5455 u27 27),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6368,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z492,(R (R Z4316 u27 27) u93 93),Z7726,Z492⟩,⟨Z1385,(R Z4948 u117 117),Z1385,Z1385⟩,⟨(R u36 Z2262 36),Z5606,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3451,Z6688,Z3451,Z3451⟩⟩,⟨⟨(R Z676 u46 46),(R Z4455 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),(R Z5213 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5808 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z6883,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z3989 u27 27),Z7153,Z141⟩,⟨(R u84 Z1006 84),(R (R Z4709 u117 117) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1949 u46 46),Z5371,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6168,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4195 u27 27),(R Z7454 u80 80),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4856 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),(R Z5476 u27 27),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3197 126),Z6448,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z546,(R Z4350 u27 27),Z7791,Z546⟩,⟨Z1455,(R (R Z4971 u93 93) u109 109),Z1455,Z1455⟩,⟨Z2310,(R (R Z5629 u109 109) u120 120),Z2310,Z2310⟩,⟨Z3505,Z6741,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4543 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1714 36),Z5236,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2631,Z5845,Z2631,Z2631⟩,⟨Z3741,Z6900,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,Z6954,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4595,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),(R Z5281 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2662,Z5956,Z2662,Z2662⟩⟩,⟨⟨Z268,Z4024,(R Z7200 u80 80),Z268⟩,⟨(R Z1072 u117 117),Z4773,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5400 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6260,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4262,Z7571,Z450⟩,⟨(R u84 Z1225 84),Z4887,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2230,(R Z5512 u93 93),Z2230,Z2230⟩,⟨Z3325,Z6572,Z3325,Z3325⟩⟩,⟨⟨Z581,(R Z4402 u93 93),Z7830,Z581⟩,⟨Z1556,(R Z5029 u109 109),Z1556,Z1556⟩,⟨(R u63 Z2415 63),Z5745,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3583,Z6811,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7026,Z35⟩,⟨(R u114 Z899 114),(R (R Z4634 u109 109) u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1836 36),(R Z5316 u27 27),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2735,Z6028,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4062 u27 27),Z7285,(R u7 Z306 7)⟩,⟨Z1102,(R Z4796 u120 120),Z1102,Z1102⟩,⟨Z2071,(R (R (R Z5428 u27 27) u93 93) u120 120),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6324 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z480,Z4295,Z7658,Z480⟩,⟨(R u28 Z1300 28),(R Z4933 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2250 36),(R (R Z5569 u93 93) u120 120),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,Z6640,Z3385,Z3385⟩⟩,⟨⟨Z621,Z4432,Z621,Z621⟩,⟨(R u28 Z1612 28),Z5198,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5780 u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3649,Z6865,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7064,(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z4666,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5341,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 Z2818 126),Z6104,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4104,Z7363,(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z4827,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),(R (R Z5460 u27 27) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3069 u127 127),Z6396,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4320 u27 27),Z7771,(R Z517 u27 27)⟩,⟨(R Z1389 u92 92),(R Z4953 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2274,(R Z5613 u117 117),Z2274,Z2274⟩,⟨Z3458,Z6712,Z3458,Z3458⟩⟩,⟨⟨Z687,Z4464,Z687,Z687⟩,⟨(R u1 Z1678 1),(R (R Z5218 u27 27) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2602 114),(R Z5818 u109 109),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3712,Z6887,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3995 u93 93),Z7158,(R u84 Z184 84)⟩,⟨(R u84 Z1015 84),(R Z4715 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1955,Z5377,Z1955,Z1955⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6184,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4203,(R Z7460 u80 80),(R u1 Z392 1)⟩,⟨Z1177,Z4861,Z1177,Z1177⟩,⟨Z2194,(R (R Z5481 u27 27) u109 109),Z2194,Z2194⟩,⟨(R u63 Z3228 63),Z6468,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z551,(R (R Z4356 u27 27) u117 117),Z7796,Z551⟩,⟨(R Z1469 u61 61),(R Z4977 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5636,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,Z6751,Z3522,Z3522⟩⟩,⟨⟨Z770,Z4554,Z770,Z770⟩,⟨(R u114 Z1744 114),Z5242,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2638,(R (R Z5863 u117 117) u120 120),Z2638,Z2638⟩,⟨Z3759,Z6912,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z6976,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4604,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1824 36),(R (R Z5289 u109 109) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2666,(R Z5972 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z289,(R Z4035 u117 117),Z7222,Z289⟩,⟨Z1076,Z4777,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5410,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6276,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z458,Z4272,Z7603,Z458⟩,⟨(R u57 Z1253 57),(R Z4899 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2238,(R (R Z5518 u93 93) u120 120),Z2238,Z2238⟩,⟨Z3337,Z6588,Z3337,Z3337⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4407 u93 93) u117 117),Z7835,(R (R Z595 u80 80) u92 92)⟩,⟨(R u63 Z1569 63),(R Z5038 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5753 u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3591,Z6849,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7031,(R u1 Z39 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z4639 u109 109) u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u36 Z1842 36),(R Z5320 u27 27),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2743 u61 61),(R Z6044 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4069,(R Z7295 u80 80),(R u7 Z316 7)⟩,⟨Z1114,(R Z4802 u27 27),Z1114,Z1114⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5434 u27 27),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6337 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z484,(R Z4300 u117 117),Z7675,Z484⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4938 u93 93),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2254,(R (R Z5582 u93 93) u117 117),Z2254,Z2254⟩,⟨Z3413,Z6652,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4439 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u28 Z1623 28),Z5203,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5786 u120 120),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3658,Z6869,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R Z7076 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z4696 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z5345,Z1924,Z1924⟩,⟨(R u63 Z2830 63),Z6120,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4111 u120 120),Z7385,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z4831,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R (R Z5465 u27 27) u109 109),Z2166,Z2166⟩,⟨(R Z3092 u64 64),Z6416,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z523,(R Z4332 u27 27),Z7780,Z523⟩,⟨Z1393,(R (R Z4958 u27 27) u109 109),Z1393,Z1393⟩,⟨Z2281,Z5618,Z2281,Z2281⟩,⟨Z3473,Z6725,Z3473,Z3473⟩⟩,⟨⟨(R Z703 u94 94),Z4527,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5224 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z5828 u109 109) u117 117),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3718,Z6892,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4007,Z7168,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4723 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1963,(R Z5382 u109 109),Z1963,Z1963⟩,⟨Z2884,Z6208,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z405 1),Z4219,(R Z7479 u80 80),(R u1 Z405 1)⟩,⟨Z1198,(R Z4868 u109 109),Z1198,Z1198⟩,⟨Z2207,(R (R Z5486 u27 27) u109 109),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6484,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R Z4363 u27 27),Z7804,Z555⟩,⟨(R u62 Z1504 62),Z4984,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2388 126),(R (R Z5647 u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z6759,Z3534,Z3534⟩⟩,⟨⟨Z779,Z4562,Z779,Z779⟩,⟨(R u114 Z1757 114),Z5258,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2646,Z5878,Z2646,Z2646⟩,⟨Z3784,Z6923,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z6931,(R u1 Z12 1)⟩,⟨Z784,(R Z4579 u120 120),Z784,Z784⟩,⟨Z1791,Z5268,Z1791,Z1791⟩,⟨Z2655,Z5906,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4015,Z7187,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z4738,Z1027,Z1027⟩,⟨Z1974,Z5388,Z1974,Z1974⟩,⟨(R Z2900 u64 64),Z6232,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,Z7513,(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z4878 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2219,(R (R Z5499 u27 27) u117 117),Z2219,Z2219⟩,⟨Z3318,Z6508,Z3318,Z3318⟩⟩,⟨⟨(R u28 Z562 28),(R Z4383 u93 93),Z7822,(R u28 Z562 28)⟩,⟨(R u62 Z1515 62),Z5005,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2396 u109 109),(R Z5722 u120 120),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3550,(R Z6784 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,Z7004,(R u65 Z28 65)⟩,⟨Z864,Z4616,Z864,Z864⟩,⟨(R u36 Z1829 36),(R Z5303 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u114 Z2694 114),Z5996,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z295,Z4043,Z7266,Z295⟩,⟨Z1082,(R Z4785 u93 93),Z1082,Z1082⟩,⟨Z2038,(R (R Z5420 u27 27) u93 93),Z2038,Z2038⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z470,Z4279,Z7622,Z470⟩,⟨(R u121 Z1276 121),Z4924,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R (R Z5538 u93 93) u117 117),Z2243,Z2243⟩,⟨Z3355,Z6604,Z3355,Z3355⟩⟩,⟨⟨Z602,(R Z4414 u93 93),Z7851,Z602⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5049,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2454,(R Z5763 u109 109),Z2454,Z2454⟩,⟨Z3610,Z6855,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7049,(R u65 Z62 65)⟩,⟨(R u114 Z910 114),Z4655,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1879,(R Z5327 u93 93),Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6068,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4084,(R Z7304 u80 80),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),(R Z4808 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5440 u27 27) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6352,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z489,Z4308,Z7716,Z489⟩,⟨Z1379,(R Z4944 u109 109),Z1379,Z1379⟩,⟨(R u36 Z2259 36),Z5601,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3428,Z6680,Z3428,Z3428⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5209 u27 27),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5799 u120 120),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3672,Z6879,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,Z7145,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),Z4702,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1937,(R Z5365 u109 109),Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z6148,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R Z7437 u80 80),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z4850,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,(R Z5471 u27 27),Z2180,Z2180⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6436,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z543,(R Z4342 u27 27),Z7788,Z543⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),(R Z4964 u27 27),(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,⟨(R Z2292 u100 100),(R Z5625 u109 109),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3500,(R Z6733 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4539 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R (R Z5835 u109 109) u120 120),Z2623,Z2623⟩,⟨Z3737,Z6897,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R Z6941 u80 80),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4590 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5275,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2659,Z5930,Z2659,Z2659⟩⟩,⟨⟨Z261,Z4021,(R Z7197 u80 80),Z261⟩,⟨Z1046,Z4768,Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5395 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z6245,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4256 u27 27),Z7560,(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z4884,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2224,(R (R Z5504 u27 27) u117 117),Z2224,Z2224⟩,⟨Z3322,Z6524,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4392 u93 93) u109 109),Z7827,(R u28 Z566 28)⟩,⟨(R u62 Z1520 62),Z5019,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2406,(R Z5734 u117 117),Z2406,Z2406⟩,⟨Z3570,(R Z6789 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7018,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z4631 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1833 36),(R Z5308 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2722,Z6016,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z302 7),Z4058,Z7276,(R u7 Z302 7)⟩,⟨Z1098,Z4792,Z1098,Z1098⟩,⟨(R u36 Z2047 36),(R (R Z5424 u27 27) u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2962 121),(R Z6308 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,(R Z4284 u109 109),Z7630,Z477⟩,⟨(R u28 Z1290 28),(R Z4929 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2247 36),(R (R Z5561 u93 93) u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨Z615,Z4428,Z615,Z615⟩,⟨(R u28 Z1607 28),(R Z5194 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5771 u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,Z6859,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7059,(R u65 Z66 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4662 u120 120),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1894,(R (R Z5336 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6084,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4092 u109 109),Z7339,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z4813 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R (R Z5456 u27 27) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6376,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4317 u27 27),Z7728,Z493⟩,⟨Z1386,(R Z4949 u120 120),Z1386,Z1386⟩,⟨Z2269,Z5608,Z2269,Z2269⟩,⟨Z3454,Z6700,Z3454,Z3454⟩⟩,⟨⟨(R Z677 u46 46),(R Z4459 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5214 u27 27) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z5809,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z6884,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3990 u27 27),Z7154,(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z4711 u117 117) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1950 u46 46),Z5373,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6172,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4196 u27 27),(R Z7456 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1172 71),Z4857,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),(R (R Z5477 u27 27) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3198 126),Z6452,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z547,(R Z4351 u27 27),Z7793,Z547⟩,⟨Z1459,(R Z4972 u93 93),Z1459,Z1459⟩,⟨Z2313,(R Z5630 u109 109),Z2313,Z2313⟩,⟨Z3506,Z6743,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R Z4544 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1723 36),Z5237,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2632,(R (R Z5847 u117 117) u120 120),Z2632,Z2632⟩,⟨Z3754,Z6905,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z6965,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1821 36),Z5283,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2663,Z5960,Z2663,Z2663⟩⟩,⟨⟨Z269,Z4030,(R Z7201 u80 80),Z269⟩,⟨(R (R Z1073 u93 93) u117 117),Z4774,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5401,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,Z4263,Z7577,Z452⟩,⟨(R Z1232 u120 120),(R Z4895 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2233,(R (R Z5513 u93 93) u109 109),Z2233,Z2233⟩,⟨Z3326,Z6576,Z3326,Z3326⟩⟩,⟨⟨Z587,(R Z4403 u93 93),Z7831,Z587⟩,⟨(R u63 Z1557 63),(R Z5031 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2418 63),(R (R Z5747 u117 117) u120 120),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3585,Z6816,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7027,(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R Z4635 u109 109) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1837 36),(R Z5317 u27 27),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2738,Z6032,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z310 7),(R Z4063 u27 27),Z7286,(R u7 Z310 7)⟩,⟨Z1103,Z4797,Z1103,Z1103⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5429 u27 27) u93 93),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6328 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z481,Z4296,Z7659,Z481⟩,⟨(R u28 Z1302 28),(R Z4934 u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2251 36),(R (R Z5577 u93 93) u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3386,Z6644,Z3386,Z3386⟩⟩,⟨⟨Z623,Z4434,Z623,Z623⟩,⟨Z1614,Z5199,Z1614,Z1614⟩,⟨Z2485,Z5781,Z2485,Z2485⟩,⟨Z3651,Z6866,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7067,(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z4667,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5342,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2825,Z6108,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4107 u117 117),Z7369,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z4828,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,(R (R Z5461 u27 27) u120 120),Z2160,Z2160⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u27 27),(R Z4328 u27 27),Z7777,(R Z518 u27 27)⟩,⟨(R Z1390 u92 92),(R Z4955 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2275,(R Z5614 u120 120),Z2275,Z2275⟩,⟨Z3469,Z6713,Z3469,Z3469⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4514,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5219 u27 27) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z5819 u109 109) u117 117),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3713,Z6888,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3996 u93 93),Z7163,(R Z189 u100 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4716 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R Z5378 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6188,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4211,(R Z7469 u80 80),(R u1 Z398 1)⟩,⟨Z1182,(R Z4864 u117 117),Z1182,Z1182⟩,⟨Z2196,(R (R Z5483 u27 27) u109 109),Z2196,Z2196⟩,⟨(R u63 Z3229 63),Z6472,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4358 u27 27) u120 120),Z7798,(R u28 Z552 28)⟩,⟨(R Z1470 u61 61),Z4980,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5643 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3528,Z6755,Z3528,Z3528⟩⟩,⟨⟨Z771,Z4555,Z771,Z771⟩,⟨(R u114 Z1746 114),(R Z5243 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2642,(R Z5864 u117 117),Z2642,Z2642⟩,⟨Z3760,Z6913,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z6979,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4607 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1825 36),(R Z5290 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2671,Z5976,Z2671,Z2671⟩⟩,⟨⟨Z290,(R Z4036 u117 117),Z7231,Z290⟩,⟨Z1077,(R Z4780 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5412 u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6280,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,Z4274,Z7604,Z459⟩,⟨(R u57 Z1254 57),(R Z4901 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,(R Z5519 u93 93),Z2239,Z2239⟩,⟨Z3341,Z6592,Z3341,Z3341⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4408 u93 93) u117 117),Z7843,(R Z596 u92 92)⟩,⟨(R Z1574 u27 27),(R Z5039 u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5754,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3594,Z6851,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7032,(R u1 Z40 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4642 u109 109),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u36 Z1844 36),(R Z5322 u27 27),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2744 u61 61),Z6048,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4071,(R Z7298 u80 80),(R u7 Z317 7)⟩,⟨Z1118,(R Z4803 u27 27),Z1118,Z1118⟩,⟨Z2083,(R (R Z5435 u27 27) u109 109),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6340 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,(R Z4302 u120 120),Z7679,Z485⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4939,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2255,(R (R Z5584 u93 93) u120 120),Z2255,Z2255⟩,⟨Z3422,Z6656,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4440 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R Z1630 u64 64),(R Z5204 u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5792 u109 109) u117 117),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3661,Z6874,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R Z7077 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z4698 u120 120),Z961,Z961⟩,⟨Z1925,Z5347,Z1925,Z1925⟩,⟨(R u63 Z2833 63),Z6124,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4112 u120 120),Z7389,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z4833,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z5466 u27 27),Z2171,Z2171⟩,⟨Z3105,Z6420,Z3105,Z3105⟩⟩,⟨⟨Z529,(R Z4334 u27 27),Z7781,Z529⟩,⟨(R u28 Z1406 28),(R Z4959 u27 27),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2284,Z5620,Z2284,Z2284⟩,⟨Z3488,Z6726,Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4534,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5226 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z5829 u109 109) u120 120),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4010,Z7169,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4724 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨Z2885,Z6212,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),Z4235,(R Z7481 u80 80),(R u65 Z415 65)⟩,⟨Z1202,Z4869,Z1202,Z1202⟩,⟨Z2210,(R Z5489 u27 27),Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6488,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4364 u27 27),Z7808,(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),Z4986,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2390 126),(R Z5648 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z6760,Z3545,Z3545⟩⟩,⟨⟨Z780,Z4564,Z780,Z780⟩,⟨(R u114 Z1758 114),Z5261,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2647,Z5890,Z2647,Z2647⟩,⟨Z3787,Z6926,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38000 ok38000)
