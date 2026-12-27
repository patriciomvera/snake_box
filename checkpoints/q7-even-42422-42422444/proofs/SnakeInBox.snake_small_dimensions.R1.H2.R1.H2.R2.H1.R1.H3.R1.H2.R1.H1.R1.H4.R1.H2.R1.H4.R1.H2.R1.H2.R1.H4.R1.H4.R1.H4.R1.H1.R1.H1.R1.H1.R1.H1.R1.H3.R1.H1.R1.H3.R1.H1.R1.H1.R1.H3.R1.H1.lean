import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29465 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105558888153099) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1117012562409111592) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947084) (lf 1026940568922259546) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1121531563521802424) (lf 6272613637970259607564) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 106507) (lf 1026906483658555416) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 738671711003901972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 111060607123476) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 139646433312792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 981890277923455040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 104464611000356) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230797) (lf 1144000075715493916) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 1144030862041055308) (lf 55531042021381) (lf 55531042021381)) (node (lf 13503584176538181550126) (lf 5903633718300100444168) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 122060286967896) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204363) (lf 126453166161996) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8412553061706957799468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 8191120057635816423436) (lf 2007277) (lf 2007277))) (node (node (lf 95118293082253) (lf 1035922479140667416) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 900822185827434554) (lf 11879686289) (lf 11879686289)) (node (lf 136354006204616) (lf 1130488178931875862) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309863) (lf 7453367393773962166294) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 8486276978811053899804) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732417495893935505438) (lf 12885770304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1603340847750348836) (lf 1130525563669954602) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3473755) (lf 12349390886) (lf 3473755) (lf 3473755))) (node (node (lf 6375596055) (lf 1144000075715657756) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 125351439925324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 8191093033839028895752) (lf 974931) (lf 974931)) (lf 10469212171))) (node (node (node (lf 11074084997) (lf 14630838362) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 9371846803936382615596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 138001058430984) (lf 14295916739) (lf 14295916739)) (node (lf 1148555360443678942) (lf 828744804740546580) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1140957193) (lf 1026930672914726936) (lf 1140957193) (lf 1140957193)) (node (lf 12819308723) (lf 116560715481146) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 1130494776270176282) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 7453250302382673575962) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 7822284264148849655836) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 8043735289215570313288) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 138001460625470) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391851) (lf 11811815472) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 981886979388424232) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 126458065109076) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 7969885227341442498568) (lf 2023635) (lf 2023635)) (lf 900814492534374444))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 9150539918246993887276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237843) (lf 1130494775330652172) (lf 121510599237843) (lf 121510599237843)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765))) (node (node (lf 792721505079361672) (lf 7114244120) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1107989974287171734) (lf 126456320278586) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853149) (lf 1130507970812559392) (lf 14832853149) (lf 14832853149)) (node (lf 3440961) (lf 118757993938976) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236557) (lf 85769021128732) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 126457259802696) (lf 14161584323) (lf 14161584323)) (node (lf 109412288167125515646877738) (lf 138003608223824) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 7969885260326791331908) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565667) (lf 622632) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1144034160575987798) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 81373255860236) (lf 8523800679) (lf 8523800679)) (lf 954865384912748602)))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 16643981352) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1144034160576118874) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 87970325725196) (lf 1007707) (lf 1007707))) (node (node (lf 1155211) (lf 116553870016536) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1035922479409578028) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 138001058529300) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 6272586621870053474326) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 954848888546983964) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 1116998268757835840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 8191246171619522560036) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939732) (lf 9371927859933582409756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 139646433149004) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718415) (lf 82472499068936) (lf 17114718415) (lf 17114718415)) (lf 85771235328024))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 864785691555921964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396576851988690042896) (lf 1144050653250650218) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 774704907278172292) (lf 981886979388424216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 483379) (lf 900822187169611834) (lf 483379) (lf 483379)) (node (lf 52233044189259) (lf 1130496975025029142) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195179) (lf 10066984982) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 7379535384781250838556) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 9150620994035402981440) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 1130507971886301232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 900814488306286632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486430125394151096454) (lf 136347495776332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007667) (lf 91268592222216) (lf 1007667) (lf 1007667)) (lf 94567328481320))) (node (node (node (lf 13221601413) (lf 1035947770391609434) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 11543347244) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 137997836746760) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 622616) (lf 2214731785) (lf 2214731785)) (node (lf 16577454265) (lf 9371900854828492554298) (lf 16577454265) (lf 16577454265)) (node (lf 9224371956933029675162) (lf 138001058578458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 10335420442) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 8486367050803601473564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557105825) (lf 954873079279550536) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 1130534361105285182) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539307) (lf 12752191550) (lf 3539307) (lf 3539307))) (node (node (lf 15235080355) (lf 1116994970222805032) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095304) (lf 8486529211176512684116) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056371) (lf 999873890375827464) (lf 2056371) (lf 2056371)) (lf 11543830572))) (node (node (node (lf 40134926082057) (lf 17046683659) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 94565114232876) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130512367516958732) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326221) (lf 6494019607249497178132) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 1035947767908483096) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1026922976736215098) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 16442982432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227973) (lf 828755800930730020) (lf 3227973) (lf 3227973))) (node (node (lf 10478164982626875818004) (lf 8043735265026314502172) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 1130534363252768862) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 118760409858116) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 139646433067048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516682) (lf 16643981398) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791)) (lf 981886982677020730)))) (node (node (node (node (lf 1138821) (lf 1117002668079775816) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508168) (lf 1144040757645852712) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989323) (lf 136354743648356) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 90169349013516) (lf 2056379) (lf 2056379))) (node (node (lf 1155085) (lf 837764092583575576) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 1144008871808679980) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426865737) (lf 1130512368053829652) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 6272631657866327261206) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 85769020833820) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 999889283538616356) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 136349911810076) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404162) (lf 119853881704524) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960177) (lf 7305631303900850290696) (lf 16040960177) (lf 16040960177)) (lf 196619))) (node (node (node (lf 1409359877) (lf 1144030862041055243) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 864785693569187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 69826975096895) (lf 7453340366678639755276) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433745) (lf 954868679756480536) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 102260353368122) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 1130512368188047382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326251) (lf 6272613645666841002010) (lf 3326251) (lf 3326251))) (node (node (lf 48930482233367) (lf 8043618171436002656284) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551866543) (lf 981894675969966152) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 138001998348358) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 108863060230186) (lf 3424613) (lf 3424613))) (node (node (lf 105563922071696) (lf 981879282806915112) (lf 105563922071696) (lf 105563922071696)) (node (lf 1646665) (lf 1035944469373567060) (lf 1646665) (lf 1646665)) (node (lf 13651140118577370775602) (lf 96766150443016) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1105960))) (node (node (node (lf 1105927) (lf 1144034160575987723) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1116987273641558060) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 16845438984) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 139646433067032) (lf 5436088337) (lf 5436088337)) (node (lf 12819259543) (lf 1116994970223034426) (lf 12819259543) (lf 12819259543)) (node (lf 1810525) (lf 1130514567479771162) (lf 1810525) (lf 1810525)) (node (lf 3473723) (lf 91270202834976) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 900805692481929244) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305052832) (lf 1026930672914841672) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720617126) (lf 138001997496390) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 13557497930) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1026926274868150312) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 9371981933915436531796) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224480056518695862450) (lf 130851011411976) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94565113888779))) (node (node (node (lf 110510650499205) (lf 1117019160754192486) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 8486484153190006341676) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1130525561656688652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 972878684514615316) (lf 3260687) (lf 3260687))) (node (node (lf 10403094675) (lf 868376) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9372062984415078187066) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382309134366) (lf 134702523777060) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260743) (lf 93469494558756) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397525) (lf 954848890023739420) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 1144024264971468872) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315497005) (lf 7231754255613330292744) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 118760544075846) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 116555346772008) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 136347495776342) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655)) (lf 12483387450)))) (node (node (node (node (lf 1138823) (lf 1105996) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 139653412798566) (lf 13893198023) (lf 13893198023)) (node (lf 208915397443676) (lf 7010528436916257636364) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 80999653353768227677749252) (lf 94563771711512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 8412580091001303466042) (lf 11879702701) (lf 11879702701)) (node (lf 136903762026697) (lf 972858891627593748) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 90170020102166) (lf 3244321) (lf 3244321))) (node (node (lf 116558702747794) (lf 774704903586414620) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 8412697187890150195264) (lf 1564735) (lf 1564735)) (node (lf 1603340847750594628) (lf 1130511270018580522) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408215) (lf 130852890460196) (lf 3408215) (lf 3408215))) (node (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696404100) (lf 868428) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1949872) (lf 6272631650169745866760) (lf 1949872) (lf 1949872)) (lf 837755301926486044))) (node (node (node (lf 2483134469) (lf 1138774) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 900814489246040108) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902398014) (lf 111060070252556) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433735) (lf 105560230330392) (lf 1433735) (lf 1433735)) (node (lf 20669939748) (lf 102261695545402) (lf 20669939748) (lf 20669939748)) (node (lf 122610379350227) (lf 16442900502) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522861) (lf 6272640667264605274138) (lf 3522861) (lf 3522861))) (node (node (lf 48929945329673) (lf 9150422815860589019164) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 109958276939848) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 2056376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408231) (lf 12349472816) (lf 3408231) (lf 3408231))) (node (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 8412697198885266473044) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 104462731952136) (lf 2007251) (lf 2007251)) (lf 136348770959400))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200349672429731860) (lf 1130485979237498892) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 7305631310497920057364) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 116555346771992) (lf 11879456909) (lf 11879456909)) (node (lf 855785096216887446) (lf 981886980462428218) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241820749) (lf 1130534358689366042) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 104464342564896) (lf 3309887) (lf 3309887))) (node (node (lf 8043618171440365453450) (lf 954848888547278876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 8486484168583169130568) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 14899675230) (lf 3252619) (lf 3252619))) (node (node (lf 55528357437477) (lf 13422362664) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746287240) (lf 14630469718) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543)) (lf 864793387331960843))) (node (node (node (lf 109960357789828) (lf 774704900767711256) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1130485979774369812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 882786896194338836) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 125351439925272) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9150485886046581620800) (lf 105015911276715) (lf 105015911276715)) (node (lf 17047478490) (lf 1130525563267301412) (lf 17047478490) (lf 17047478490)) (node (lf 3244363) (lf 96768029491236) (lf 3244363) (lf 3244363))) (node (node (lf 86322065875085) (lf 10469687324) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1026937269984591948) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 118760812511306) (lf 3539325) (lf 3539325))) (node (node (lf 88859811084653856798556166) (lf 704552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 14630600794) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307161176) (lf 8191048000041778364428) (lf 206716307161176) (lf 206716307161176)) (lf 102263910383674))))) (node (node (node (node (node (lf 286725) (lf 12885426183) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 15301640232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 9150612001129799385178) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056315) (lf 7305631306099873546252) (lf 2056315) (lf 2056315))) (node (node (lf 221195) (lf 85769020735512) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1026915280154820652) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1130493676355878932) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 9932767252) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 12885524544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3539277) (lf 8191237164420267802660) (lf 3539277) (lf 3539277))) (node (node (lf 121506840682645) (lf 119857237147676) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 704588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 828744803935240200) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 1335435) (lf 9329000524) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 8486340038001930223660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1117018059967381604) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 93467883945996) (lf 2007261) (lf 2007261))) (node (node (lf 702640716170477700) (lf 94565113888792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460881) (lf 8043681238323460374586) (lf 12953460881) (lf 12953460881)) (node (lf 16644776136) (lf 1130491477466808342) (lf 16644776136) (lf 16644776136)) (node (lf 3408169) (lf 882787995705966614) (lf 3408169) (lf 3408169))) (node (node (lf 84023517438318590189256710) (lf 774704904928591900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575611) (lf 136352327729216) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 16845717546) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 108862791794726) (lf 3490139) (lf 3490139))) (node (node (lf 6375858207) (lf 9372062967922403770396) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 1117018059967332428) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 90169080578056) (lf 974899) (lf 974899)) (lf 1026906483658555403))) (node (node (node (lf 13221568645) (lf 14630469643) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 954857684640301100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 1130507969201946632) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678910) (lf 7969669061156398088212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214731789) (lf 1117002666804314136) (lf 2214731789) (lf 2214731789)) (node (lf 12416606375) (lf 8412670162993851039802) (lf 12416606375) (lf 12416606375)) (node (lf 122610245001371) (lf 1103475377529241626) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 972878684917268506) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 864776896133988380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 116561655005256) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 1130525565012131902) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 118759067680816) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 12482723880) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 14227947604) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 108860778528776) (lf 2023603) (lf 2023603)) (lf 900814492802809900))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 9371900847131911159852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530437) (lf 1130496974353940492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 7969732111551181389844) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 139646433148952) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 12483117114) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832803997) (lf 1130514567882424352) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 122056528871456) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 1116978477548535836) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 13422641224) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176132714901618730) (lf 2056272) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473785) (lf 108864805060676) (lf 3473785) (lf 3473785))) (node (node (lf 125905692565637) (lf 125351037075496) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 15301640278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 6051207673089068548108) (lf 8523800663) (lf 8523800663)) (lf 102260353220619)))) (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 828752500785184780) (lf 1007675) (lf 1007675))) (node (node (lf 1269899) (lf 327704) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1103486372243030036) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 828750302432985110) (lf 3293467) (lf 3293467))) (node (node (lf 5704458261) (lf 85767678656540) (lf 5704458261) (lf 5704458261)) (node (lf 12953559227) (lf 1144019866924712000) (lf 12953559227) (lf 12953559227)) (node (lf 15369789635) (lf 1130525563401519142) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 108862657576996) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939724) (lf 125354795368476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 14630469708) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718383) (lf 6272586614173472079880) (lf 17114718383) (lf 17114718383)) (lf 116557561364504))) (node (node (node (lf 1597603) (lf 14228217940) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 105564659515436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513254010252525584) (lf 134700107522068) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1810621) (lf 7969786150348663422988) (lf 1810621) (lf 1810621))) (node (node (lf 81605370723245044590002182) (lf 12482723864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 417827) (lf 9150485882748046737466) (lf 417827) (lf 417827)) (node (lf 52233044189211) (lf 1130500273559961622) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244331) (lf 118757322850326) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 837755297698627612) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 1099004218327990436) (lf 138000521101360) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 96768432144426) (lf 3514795) (lf 3514795))) (node (node (lf 106113677893777) (lf 94563100622888) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035937878814244998) (lf 139646433312844) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 6494019600652427411464) (lf 811091) (lf 811091)) (lf 102263909990440))) (node (node (node (lf 11074183301) (lf 119856096428122) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1026915279751970860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1130522262853320712) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7969687075554907602964) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 125351037075480) (lf 3288473609) (lf 3288473609)) (node (lf 12416508055) (lf 981886979388653626) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029609626) (lf 1130507970409906202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 118757591285786) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 864776897476165660) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 9150539933640156676168) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 1130512371275055172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 13154844740) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 1144016568389681192) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 1026937270387376212) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859795) (lf 9127460872) (lf 1859795) (lf 1859795)) (lf 11543085067))) (node (node (node (lf 79790579942186610048679940) (lf 125351439925259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1116987273641639980) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 1103492968776024076) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 7969759133148945661972) (lf 3162383) (lf 3162383))) (node (node (lf 3422773267) (lf 119853881704472) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 9150620990736868098106) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 1130534359092019232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 7453250307880231714852) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875817996) (lf 116558702215196) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 1026930673317609544) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 6051162634893771505672) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 122058944790596) (lf 3219847) (lf 3219847))) (node (node (lf 125355399856260) (lf 14227767336) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860392116362) (lf 17046683734) (lf 119860392116362) (lf 119860392116362)) (node (lf 2040055) (lf 7453160222693544607756) (lf 2040055) (lf 2040055)) (lf 12482723847)))) (node (node (node (node (lf 1204357) (lf 116553870311435) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 136347495776296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 139653278580836) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 7453232280287582666764) (lf 1007725) (lf 1007725))) (node (node (lf 42333143965709) (lf 864785690750451736) (lf 42333143965709) (lf 42333143965709)) (node (lf 91880723694654925561987088) (lf 9372062976718496792620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972287513) (lf 1130514567077117972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 6493992586751244533782) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 7379472334386467536924) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 12885606464) (lf 12953559197) (lf 12953559197)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 11006509092) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 139648446742556) (lf 2214846487) (lf 2214846487)) (node (lf 954873085387358340) (lf 1117012562409111628) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1949932) (lf 720650712538939400) (lf 1949932) (lf 1949932)) (lf 1138712))) (node (node (node (lf 2483101701) (lf 119855827861590) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1130485978969063432) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 107761535320076) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 981890277923356696) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 981886979388571706) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 1130514567211335702) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391789) (lf 7305631313796454940698) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346057) (lf 102265050841116) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 13422395464) (lf 17114325167) (lf 17114325167)) (node (lf 56631493189671) (lf 16845832272) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 111062083518506) (lf 3457381) (lf 3457381))) (node (node (lf 12886220944) (lf 11543085096) (lf 12886220944) (lf 12886220944)) (node (lf 44535120453701) (lf 116555346788436) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 891813890416492552) (lf 2023669) (lf 2023669)) (lf 327691))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1144008871808434220) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 14227767320) (lf 5436219409) (lf 5436219409)) (node (lf 12819161239) (lf 119859250413626) (lf 12819161239) (lf 12819161239)) (node (lf 6241869909) (lf 137999044706330) (lf 6241869909) (lf 6241869909)) (node (lf 3506491) (lf 96767761055776) (lf 3506491) (lf 3506491))) (node (node (lf 837755303000948874) (lf 109961632350236) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 869299194036617376) (lf 109958277021768) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 1130525565549002822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 122058139484240) (lf 3359091) (lf 3359091))) (node (node (lf 2751766563) (lf 105560230330408) (lf 2751766563) (lf 2751766563)) (node (lf 118760746303684) (lf 1117009263874359380) (lf 118760746303684) (lf 118760746303684)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053)) (lf 94567328989228))) (node (node (node (lf 79174032212100) (lf 136348770959466) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 981879283881033772) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 16845471756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 12349243412) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 16643981336) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 900825483691229248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658223678075989245982) (lf 138001058660388) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 9150539909450900865052) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150531) (lf 9372062992111659581512) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941733) (lf 7453115184498247565320) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 122059079008326) (lf 3441021) (lf 3441021))) (node (node (lf 56627600613411) (lf 1117009263874179112) (lf 56627600613411) (lf 56627600613411)) (node (lf 51132458688581) (lf 139646433312854) (lf 51132458688581) (lf 51132458688581)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929)) (lf 1026922976333217803)))) (node (node (node (node (lf 1204359) (lf 622603) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 837764093791649836) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 16643981418) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 7305676342096147333132) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 981879282806915096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 9150449853951027707962) (lf 12953460911) (lf 12953460911)) (node (lf 136354006204616) (lf 1103503964429336596) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 6494019608349008805910) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 8043555121041219354652) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 981890278997311552) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603340847750594596) (lf 1130512369530224682) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424599) (lf 93469628776486) (lf 3424599) (lf 3424599))) (node (node (lf 4228112411) (lf 9371972895929856196636) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 16643981388) (lf 1630279) (lf 1630279)) (node (lf 1933488) (lf 6493992579054663139336) (lf 1933488) (lf 1933488)) (lf 85771235721244))) (node (node (node (lf 4630683653) (lf 136348770959446) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586627) (lf 1130494775062216712) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544365527102) (lf 8781559983183671934988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695879) (lf 109956263641112) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 1116994970222952506) (lf 20669939732) (lf 20669939732)) (node (lf 122610379350171) (lf 16845553686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211569) (lf 6494019610548032061466) (lf 3211569) (lf 3211569))) (node (node (lf 48930482233353) (lf 9371783744745506291740) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028272) (lf 1117002666804346952) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 1130511271360757822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424615) (lf 104465416306736) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 1144008871808172072) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 981901274113589332) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219)) (lf 139646432772107))) (node (node (node (lf 1122439) (lf 15436177510) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 8412670155297269645356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544182333624451366932) (lf 1103466580496564236) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 10805715081) (lf 1117009263874179096) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287270054) (lf 9150566947541339553850) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241820701) (lf 1130496975696117792) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 107762877497376) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 10469605404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 981894677043822664) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609034) (lf 1130525565817438282) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 15973417070) (lf 3375481) (lf 3375481))) (node (node (lf 6778331173) (lf 116553870311464) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 1026940568519524438) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079)) (lf 102259682131979))) (node (node (node (lf 109960827576454) (lf 864776894657298456) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819243183) (lf 11543593004) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1103466581033435156) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 107762072190996) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 1144039658134208536) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 9371846814931498893376) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790286) (lf 16443015204) (lf 139652943790286) (lf 139652943790286)) (node (lf 3391821) (lf 909828290805055524) (lf 3391821) (lf 3391821))) (node (node (lf 103914386186389) (lf 1035913683047989276) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 1035944469373550668) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324327) (lf 7305577260705321746440) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 122059347443786) (lf 3359103) (lf 3359103))) (node (node (lf 10847144904496058220550) (lf 7114244136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 136354072559706) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924184) (lf 84671790792716) (lf 25233924184) (lf 25233924184)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 548869) (lf 12886007872) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1035947768177016922) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 7453205258689818394636) (lf 1040507) (lf 1040507))) (node (node (lf 352267) (lf 94560953106456) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 1103473178103300116) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490073) (lf 118757188632596) (lf 3490073) (lf 3490073))) (node (node (lf 1946329107) (lf 900805692213231644) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150619963546) (lf 1035933474257207360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 107763145932836) (lf 3178833) (lf 3178833))) (node (node (lf 6936696433977169445004) (lf 8412697168098940895260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853827) (lf 7114244172) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 1597579) (lf 136348770959436) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 837764095804915756) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998051014) (lf 1144039658134257764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007229) (lf 8781415867995595816972) (lf 2007229) (lf 2007229))) (node (node (lf 774698310208405636) (lf 900822184887795736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 109963645616186) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354006204616) (lf 1130493676490096662) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457321) (lf 108861718052886) (lf 3457321) (lf 3457321))) (node (node (lf 10256777031044682629126) (lf 9150359765465805717532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405487) (lf 139650862661696) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497435301) (lf 1130534359763107882) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539291) (lf 118758396592166) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 837764092583575592) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1144039658134208588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 8781388844198808289288) (lf 1007715) (lf 1007715)) (lf 85769020735499))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 94563771973676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 1130512367248523272) (lf 14698569923) (lf 14698569923)) (node (lf 1148555360443547838) (lf 82473304375316) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3288473613) (lf 116553870311448) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 954865382698156090) (lf 12819308711) (lf 12819308711)) (node (lf 120410684874907) (lf 1130496975293464602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 12349292570) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 8043645193033766928412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 8412670170690432434248) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 16443228222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 130853695766576) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 1026922976333217832) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 136353669906516) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056419) (lf 909801896888844296) (lf 2056419) (lf 2056419)) (lf 94567328743468))) (node (node (node (lf 22541666230281) (lf 16644137080) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719403) (lf 981879282807259180) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1130500272888872972) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 14630469656) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (node (lf 121510666338460) (lf 137999447359520) (lf 121510666338460) (lf 121510666338460)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1144000075715411996) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 136352864600136) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 16443441240) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 111063828348996) (lf 3506553) (lf 3506553))) (node (node (lf 94569074278532) (lf 7114162216) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 15435874390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 6272568601973985820684) (lf 7986798679) (lf 7986798679)) (lf 102263910219834)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422911560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 1035953265466703912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449747535) (lf 126459138850916) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 7969732107153134878732) (lf 2089211) (lf 2089211))) (node (node (lf 1400971) (lf 125351036780568) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 9371981911925203976236) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106505241) (lf 1130507970007253012) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 7969714098252183502870) (lf 3375389) (lf 3375389))) (node (node (lf 5704491029) (lf 10469310492) (lf 5704491029) (lf 5704491029)) (node (lf 12685107373) (lf 116561118134336) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 16443031590) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 8191264186018032074788) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 1026940568519524428) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203773452495) (lf 84671522357256) (lf 140203773452495) (lf 140203773452495)) (lf 9060401176))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1513254010252492816) (lf 1130480481410842632) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1126034063100707004) (lf 96766418878476) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1187979) (lf 1026922976333217816) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 9371846811632964010042) (lf 417811) (lf 417811)) (node (lf 52232909840411) (lf 138001058545686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 122055857782806) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346069) (lf 7822257242551085383708) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 954873077803089992) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1130525564072607792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 972878685991010346) (lf 3375461) (lf 3375461))) (node (node (lf 10805805200) (lf 954857684640038952) (lf 10805805200) (lf 10805805200)) (node (lf 1035941177416278150) (lf 1144050653250650188) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811059) (lf 93467615510536) (lf 811059) (lf 811059)) (lf 105557411561483))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1035922479140929580) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1130525561388253192) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 84672327663636) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 126450682920984) (lf 5435957257) (lf 5435957257)) (node (lf 16577405095) (lf 12482953274) (lf 16577405095) (lf 16577405095)) (node (lf 9224362949183415074970) (lf 1130512368456482842) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 8191093047033168429088) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305118384) (lf 981894675970048072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 1103500669115629636) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 13289062470) (lf 3309935) (lf 3309935))) (node (node (lf 15235113123) (lf 981890277923356712) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 9150611997831264501844) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 118756383326216) (lf 1859763) (lf 1859763)) (lf 1026915279751708683))) (node (node (node (lf 79791760533807327459983364) (lf 1117018061242564708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 119858310889516) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130514566540247052) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 93468420816916) (lf 3211535) (lf 3211535))) (node (node (lf 5570256915) (lf 15301640216) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 1116994970223198266) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 1130496975964553252) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211591) (lf 7969759141945038684196) (lf 3211591) (lf 3211591))) (node (node (lf 10478164980977407000588) (lf 8412670146501176623132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 6272523563778688778248) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 972886377069412422) (lf 3375485) (lf 3375485))) (node (node (lf 1026915284114751620) (lf 1026937269984591912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 125351439925334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783975) (lf 675616915288408076) (lf 17114783975) (lf 17114783975)) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 119852807847947) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 139646433312808) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 15435907174) (lf 6375989319) (lf 6375989319)) (node (lf 1007709) (lf 91268860657676) (lf 1007709) (lf 1007709))) (node (node (lf 42333143932933) (lf 94563100622872) (lf 42333143932933) (lf 42333143932933)) (node (lf 11215841098488869093392) (lf 7379562422871689527354) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865689) (lf 137998642053140) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522845) (lf 7453223278585886048278) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 774704902915325980) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 105560230510656) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 118758262374436) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 8486529180390187106332) (lf 4228128799) (lf 4228128799)) (node (lf 1026930679425286276) (lf 15301640268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973843120) (lf 7969714090555602108424) (lf 15973843120) (lf 15973843120)) (lf 7113736203))) (node (node (node (lf 4630585349) (lf 1106006) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 900814488574951468) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 1130488177992351752) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529118) (lf 7453376395475658784780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433739) (lf 12885426200) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 12482871354) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 137998776270870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440941) (lf 7969714100451206758426) (lf 3440941) (lf 3440941))) (node (node (lf 18143619751945) (lf 8412553052910864777244) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019871287689390) (lf 1026930672914759752) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029808136231) (lf 138003608961118) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 118758665027626) (lf 3506533) (lf 3506533))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1117009263874195540) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056437) (lf 972878683709308936) (lf 2056437) (lf 2056437)) (lf 125351036780555))) (node (node (node (lf 188423) (lf 15301640203) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 954857684774584364) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 1103463281961631756) (lf 51132995510293) (lf 51132995510293)) (node (lf 3449251) (lf 828750302298767380) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 1026937269984591896) (lf 9731940489) (lf 9731940489)) (node (lf 16577454247) (lf 8412697184591615311930) (lf 16577454247) (lf 16577454247)) (node (lf 6241869901) (lf 1130525562596212762) (lf 6241869901) (lf 6241869901)) (node (lf 3522875) (lf 972878685319921696) (lf 3522875) (lf 3522875))) (node (node (lf 981870491076804746) (lf 8412616103305648078876) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 869298094524989600) (lf 119860189937736) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 59930564976683) (lf 16845946950) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 1507408) (lf 3391859) (lf 3391859))) (node (node (lf 6778298403) (lf 1116998268757737512) (lf 6778298403) (lf 6778298403)) (node (lf 110514207752328) (lf 1144030862041235540) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 139647305891946) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 9150566939844758159404) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 1130534357749841932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 104463537258516) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 17046683672) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 109964048269376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 1130514568150859812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457353) (lf 7969786163542802956324) (lf 3457353) (lf 3457353))) (node (node (lf 103914654638235) (lf 9371900838335818137628) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042021443) (lf 116554004594764) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941677) (lf 630578719991365640) (lf 1941677) (lf 1941677)) (node (lf 3473789) (lf 130855172161606) (lf 3473789) (lf 3473789))) (node (node (lf 56628003282983) (lf 1144030862041055272) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 125358956118106) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176)) (lf 1035930178205564986)))) (node (node (node (node (lf 1335431) (lf 1138764) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 8043618180232095678508) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 17046683754) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017446539126980612) (lf 11543085080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 900822185156345914) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564360392) (lf 16442884116) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 972878684648833046) (lf 3162407) (lf 3162407))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705583) (lf 125357211287616) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603336999258325028) (lf 1130514568553513002) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 7969786164642314584102) (lf 3359067) (lf 3359067))) (node (node (lf 6375596059) (lf 1035913683316555804) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 17046683724) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007735) (lf 7453223270889304653832) (lf 1007735) (lf 1007735)) (lf 954848892238331932))) (node (node (node (lf 9463472261) (lf 139646433148935) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8412616112101741101100) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130496974085505032) (lf 6107586579) (lf 6107586579)) (node (lf 140204310257855) (lf 9395896332) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695919) (lf 954873077803057176) (lf 1695919) (lf 1695919)) (node (lf 169328146415636) (lf 954865381355978810) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510733373595) (lf 1130534358420930582) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 828755800259641370) (lf 3244337) (lf 3244337))) (node (node (lf 10330573015638421438472) (lf 7379562406379015110684) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926223028256) (lf 1144024264971223112) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 1130512370872401982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 107763951239216) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 102259682132008) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 9371927890719907987540) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 882780299124572168) (lf 2056439) (lf 2056439)) (lf 837764098019508268))) (node (node (node (lf 1237127) (lf 1106026) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 8486457131592242069548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200348022960848916) (lf 1130488178260787212) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227913) (lf 87970862596116) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 704536) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287270038) (lf 9371927876426256826426) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6241755165) (lf 101165808181280) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 108862389141536) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 1026906483658948636) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 9150566955237920948296) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609002) (lf 16845979722) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 108864402407486) (lf 3408249) (lf 3408249))) (node (node (lf 6778363941) (lf 5771984936) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 1035947767908483158) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 666609716033650700) (lf 8121147495) (lf 8121147495)) (lf 102263910137914))) (node (node (node (lf 109960827576452) (lf 85767007469592) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 136350985551916) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 1103469879568367636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 108861583835156) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 1144040757645852696) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 954868679756578880) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047478478) (lf 16845668388) (lf 17047478478) (lf 17047478478)) (node (lf 3440973) (lf 12349374500) (lf 3440973) (lf 3440973))) (node (node (lf 121506572230805) (lf 85769021210652) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734143692805) (lf 116555346772044) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826438324271) (lf 7969660047360073564168) (lf 69826438324271) (lf 69826438324271)) (node (lf 3383707) (lf 14496235600) (lf 3383707) (lf 3383707))) (node (node (lf 10847144907794593103878) (lf 136347495612456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458639373) (lf 139652607492186) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905708437720) (lf 8781343810401557757964) (lf 136905708437720) (lf 136905708437720)) (lf 1144016568389681163))))) (node (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 868392) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1117012562409242714) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7969714092754625363980) (lf 1007723) (lf 1007723))) (node (node (lf 614411) (lf 109955994943512) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 9371972904725949218860) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1130496974890811412) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 130851816718356) (lf 3195163) (lf 3195163))) (node (node (lf 1946361877) (lf 85767007567900) (lf 1946361877) (lf 1946361877)) (node (lf 9224218816401005428890) (lf 105560230428736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 1130512369261789222) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 7969885242734605287460) (lf 3211601) (lf 3211601))) (node (node (lf 8117288054694580748428) (lf 9150566931048665137180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571876035) (lf 136347495612492) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911023) (lf 7969669054559328321544) (lf 16040911023) (lf 16040911023)) (lf 1105931))) (node (node (node (lf 1335443) (lf 139646433067019) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396576851988690042896) (lf 1144040757645885542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941725) (lf 828759097855049740) (lf 1941725) (lf 1941725))) (node (node (lf 774704907479523466) (lf 102259682131992) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 8412616119798322495546) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1130494776001740822) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 909809593470238742) (lf 3522857) (lf 3522857))) (node (node (lf 10134634630) (lf 9371720694350722990108) (lf 10134634630) (lf 10134634630)) (node (lf 140200686117051) (lf 1026926275271098432) (lf 140200686117051) (lf 140200686117051)) (node (lf 1099008066820260036) (lf 138001058758704) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 828759099868315690) (lf 3277151) (lf 3277151))) (node (node (lf 35736342732825) (lf 864785690750451752) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 126450951569484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007699) (lf 7969741112153366380552) (lf 1007699) (lf 1007699)) (lf 1116978478823964700))) (node (node (node (lf 11074117765) (lf 1026940568519524363) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 981879282807177260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1130514566271811592) (lf 14698569875) (lf 14698569875)) (node (lf 1148555359906676926) (lf 6272586620770541846548) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5435957261) (lf 5771984920) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 9150539925943575281722) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956933029675210) (lf 1130500273828397082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 107762474844186) (lf 3506485) (lf 3506485))) (node (node (lf 85232590957989897477251082) (lf 105563585773596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 8486457146985404858440) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805189808295) (lf 16845881406) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506539) (lf 972881985465417790) (lf 3506539) (lf 3506539))) (node (node (lf 12013854883) (lf 102261695397928) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 139652204838996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056403) (lf 111059801817096) (lf 2056403) (lf 2056403)) (lf 981879286095626284))) (node (node (node (lf 40134926016521) (lf 17046757502) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 11543429164) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 91269397528596) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 1026940568519524376) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 139650460008506) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 91270471270436) (lf 3195205) (lf 3195205))) (node (node (lf 51129505521677) (lf 954848888681562140) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 139651399532616) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 16846143582) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 13153992772) (lf 3539321) (lf 3539321))) (node (node (lf 125355869642914) (lf 136347495530536) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 868438) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114800375) (lf 6493929530858903093260) (lf 17114800375) (lf 17114800375)) (lf 981886979388424203)))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 1333088032240467976) (lf 1117018059967332392) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5302214727) (lf 15301689444) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 8191093036038052151308) (lf 2056411) (lf 2056411))) (node (node (lf 1663115) (lf 7113867288) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 1116987273641803820) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882073) (lf 1103490770289606676) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 87970996813846) (lf 3391773) (lf 3391773))) (node (node (lf 83418980732527781374738436) (lf 1026906483658653724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107357) (lf 8412670166292385923136) (lf 12685107357) (lf 12685107357)) (node (lf 15504007363) (lf 16845684774) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 111061680865316) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 10469851164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 1035947767908483148) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144045712428351662) (lf 828750301493461000) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1105944))) (node (node (node (lf 872488965) (lf 116555346771979) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 8486367059599694495788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728595) (lf 1103463281693196296) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 12349177868) (lf 2089087) (lf 2089087))) (node (node (lf 1187975) (lf 102261695397912) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 954865381221695546) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961290) (lf 1130507970141470742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309867) (lf 130851950936086) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768329) (lf 837755298369716252) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325179) (lf 109956934762568) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820014244) (lf 11812167728) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391845) (lf 12349423658) (lf 3391845) (lf 3391845))) (node (node (lf 12886220956) (lf 94563771711528) (lf 12886220956) (lf 12886220956)) (node (lf 1035941177349128326) (lf 14227783764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 7969786148149640167432) (lf 679987) (lf 679987)) (lf 109960223064104))) (node (node (node (lf 13221798021) (lf 1144034161180262490) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 94565114150956) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 16442785800) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 7114162200) (lf 3288604689) (lf 3288604689)) (node (lf 12819259559) (lf 102261695627322) (lf 12819259559) (lf 12819259559)) (node (lf 9224371956382669815962) (lf 1103492969715548186) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 90170691190816) (lf 3440955) (lf 3440955))) (node (node (lf 120409073885339) (lf 9371810766343270563868) (lf 120409073885339) (lf 120409073885339)) (node (lf 869299194305118368) (lf 13422477384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108012517094375590) (lf 1130514570432561222) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342703) (lf 972888582535184458) (lf 3342703) (lf 3342703))) (node (node (lf 8338730055520019054755) (lf 12885426216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 9371972926716181774420) (lf 119310502125705) (lf 119310502125705)) (node (lf 1728691) (lf 122054918258696) (lf 1728691) (lf 1728691)) (lf 1035922479140667399))) (node (node (node (lf 79791760605864921497911300) (lf 1144039658134208523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 8412697176895033917484) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 137998105182220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 7969786154746709934100) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 15435874328) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 1144016568390074426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382577569822) (lf 1130500274499485732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227975) (lf 8191120070829955956772) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875768844) (lf 8486457122796149047324) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 1117002666804592712) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 6493884492663606050824) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 13288210502) (lf 3391869) (lf 3391869))) (node (node (lf 125355869642884) (lf 1035944469373550632) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1144039658134208598) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089207) (lf 6272586616372495335436) (lf 2089207) (lf 2089207)) (lf 12482723851)))) (node (node (node (node (lf 1597573) (lf 119856096297036) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 1144050653250650152) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 136354877866086) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 828755799320117260) (lf 893021) (lf 893021))) (node (node (lf 42334217805837) (lf 954857684640038936) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 1103500665894404116) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 8191093041535610290198) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 119859653066816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 59930162274341) (lf 1130507971483648042) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 122056797306916) (lf 3359063) (lf 3359063))) (node (node (lf 6375612447) (lf 1026906484061798428) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 15435874380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973843120) (lf 87970057289736) (lf 15973843120) (lf 15973843120)) (lf 85771235426332))) (node (node (node (lf 1409392645) (lf 704523) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 1130491476527284232) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902529086) (lf 108861046964236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695883) (lf 1026926274868150296) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1026922976333365306) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 1130525562327777302) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 87971265249306) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233365) (lf 837755299711893532) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581121) (lf 1035937872303718472) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 2007224) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 122057199960106) (lf 3539301) (lf 3539301))) (node (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 119860995244116) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 12349145096) (lf 2007267) (lf 2007267)) (lf 9329000488))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 8043735273822407524396) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731908) (lf 1130484879725854732) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795))) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 16577454231) (lf 8486484160886587736122) (lf 16577454231) (lf 16577454231)) (node (lf 6241869853) (lf 16845586458) (lf 6241869853) (lf 6241869853)) (node (lf 3277119) (lf 12349341728) (lf 3277119) (lf 3277119))) (node (node (lf 981886983818403978) (lf 9371846795140289593372) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1597507) (lf 8412697192288196706376) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1130534361642156102) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 14497022040) (lf 3506547) (lf 3506547))) (node (node (lf 3020234789) (lf 109956263641128) (lf 3020234789) (lf 3020234789)) (node (lf 118760746303624) (lf 9372062998708729348180) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007253) (lf 7231790286609372577804) (lf 2007253) (lf 2007253)) (lf 1144008871808172043))) (node (node (node (lf 900799099506311300) (lf 85764591550488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 125355869110316) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 1103464382010146836) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 1035953265466703896) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 900825485704495168) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967062734) (lf 1103500666968145956) (lf 14967062734) (lf 14967062734)) (node (lf 3195211) (lf 8191147092427720228900) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682651) (lf 981870486714236956) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 14227767372) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 76974940848136) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 13556645962) (lf 3506557) (lf 3506557))) (node (node (lf 10846892702916925472774) (lf 119852807929896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458688525) (lf 126458467762266) (lf 51132458688525) (lf 51132458688525)) (node (lf 25233924214) (lf 7969687071156861091852) (lf 25233924214) (lf 25233924214)) (lf 102261695397899)))) (node (node (node (node (lf 1597575) (lf 125351037075467) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 102266124582956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 139654620758136) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 7969759128750899150860) (lf 2056381) (lf 2056381))) (node (node (lf 95117487743109) (lf 1026915279751708696) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 7822320309438543102010) (lf 12953460909) (lf 12953460909)) (node (lf 16644776148) (lf 16845537300) (lf 16644776148) (lf 16644776148)) (node (lf 3227943) (lf 12349259798) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747780) (lf 8412490002516081475612) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823216705567) (lf 126456722931776) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134568224772871192612) (lf 138000118448170) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391835) (lf 96768163708966) (lf 3391835) (lf 3391835))) (node (node (lf 4228112407) (lf 1116978477548781596) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 1035953265466703948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 7969732104954111623176) (lf 974947) (lf 974947)) (lf 981870490002604060))) (node (node (node (lf 10000343173) (lf 139646433148939) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 900814490588217388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 118756651761676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 927837190414745734) (lf 13422362648) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 20669825044) (lf 8043735281518988918842) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066955) (lf 1130491477735243802) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 7010528444612839030810) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 864776895462899740) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 954873077937373256) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526567) (lf 1130514569895690302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 108863462883376) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 102260353220648) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 125358553464916) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 107761266884616) (lf 2023651) (lf 2023651)) (lf 864785690750451723))) (node (node (node (lf 1368199) (lf 868363) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 954857686116761644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429617172) (lf 1130493675819008012) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 125351037157400) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675349635222) (lf 125356808634426) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853205) (lf 138001058627616) (lf 14832853205) (lf 14832853205)) (node (lf 3408193) (lf 10738073632) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236565) (lf 1035913683047907356) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 125357748158536) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261412394) (lf 1130534361910591562) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424633) (lf 122058542137406) (lf 3424633) (lf 3424633))) (node (node (lf 6778298373) (lf 119852807847976) (lf 6778298373) (lf 6778298373)) (node (lf 58829979607107) (lf 119853881704534) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479)) (lf 954865381221548043))) (node (node (node (lf 1138699) (lf 10469212184) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 139649520484396) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1130491477332590612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 909808493958610964) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 136347495776280) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 105558888251456) (lf 102816351084699) (lf 102816351084699)) (node (lf 139652943790286) (lf 1130534359360454692) (lf 139652943790286) (lf 139652943790286)) (node (lf 3457357) (lf 1071957877390688292) (lf 3457357) (lf 3457357))) (node (node (lf 103914386186381) (lf 1116978477548617756) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 1117009263874179148) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503516619794991923246) (lf 81372987424776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408255) (lf 14898937936) (lf 3408255) (lf 3408255))) (node (node (lf 15503515811) (lf 14630469672) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114947140) (lf 8486529214475047567450) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905708437688) (lf 6051252709085342334988) (lf 136905708437688) (lf 136905708437688)) (lf 900825487650652224))))))
set_option maxRecDepth 524288 in
private def p29465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41040d48ca921a61a6a365c74b0d591abe66b90370116187c30e860f0c2242940ab818f01221abc62b8c79026a328a357c5c90b7a335c81b82dd0c2216d418c86030c1a240445782a905e21b2c3be875b217a17fc47f463999ae281c86c86af117218e419d820b219d18e630888af0c1a240430186df0dc61dc437286cd0f0a0bc42d190b70c71436681b808b0c1e184486d8135025e436463c50dba06e022c3078611194604ac63f90d981e2056a86bc2a920253f4602d803f1fa1435615482bb0d921b943b390bc8e13037c0d946698e121b6c33450cd84f60cd2357c60d0c224332333c6af0e52199a869c74b0d5a0882868c75f0dc1433e301860d0c22240445788b90636424a866c901115e0c6c45c50cb838a09fc11848d98eba42f2441c883020e042c4b8488391b2043444150c98c1e183427c464f8d5e0034394864ea18f32dc3198cbca18b17dc861c6190eba1dc43b746a58ea21a920acc013007a063c0ac50c18af2154a85fc433092a134c80c46578cae1c4a85ec5db0bed42ee045860f0c22056c0ab861f0c3a009c00980f103ca094c0c750b98ee21c7a85bc60f0c1a240447584e911c142d62bc85948ebf1d843af50b38ce602aa657cccb206e32ba858d05120ad32b66568cc9a06e3322386c7710e1942be15482baa15b0cec801d0030d9542ae15482b899df022c308822f18cb009c8114c5f842a0d2c82d8c5f18ca08e46774c678116183c308802f0062319c64680f102f2056262bc12f025631fc82d8c56a1531df43bd9014a14f33142ab8cd09f4f3e9c61a50a581e2408a851c28b2133186c2cd50938552424a65fccbf194206446514c5fa132317c63150a18c1e34747e78d1aa13f04ac090509d81960314616509b840a082461c5099847a08dc676465d8eb2197284bc0b10365419602a8120824b015405590650249425606980aaa1270ae47fe82f0a1231df4365508f8c1e423604783e8a117033c0658c36a1130ae4843d0110bed421604480a4997f064c0cc8cbea0db1aa4836829498bf08d462f4075807e01d2841c76b0cc53e7e2d886191f3e1d4a813d0270c71196632c877b0d8542063b586a8a0ff107c839507d8156026c83dc66b0ed21982379c92103ba265233ac61f0c3a00f401f818c8ca71bcc05586530ce941e633780aaa0ef1d64377507580ae016468350738c1e183427f5071804e08c281bc08b206d41be7e78d52800301ac000812085270264149866320db1dac35d506ba0c602aa834c7590cf9419e02f8072a0cb19f43ac866ea0c719c47e08120a0c3020c0428cc4a0bf1da433c503580d602ac81a865a9a4f349c1058c40a08318440e2823081470224051469da0821a7282ec1990241416e0b9904ea0b31da434e50578c3e186c308825f04c602341409055837e08c2375c7690dd5414e3b5866ca0a31844306827b068a0cd234bc6110c1a0cd405f8337080a06a405590350d2d413e308860f209b022c0ab504b8b9216f402e805f05bd4126308860d06860cd2823c0d500e54116090806b208719e4820c7690cb507be04681eea07f00f4039503d8efe1d063b887408ca31a8405586510ce540de308860f206d07be140822c83cf079c00a81eea0770f4403c5039811640de07b815aa06b1da43354d5f9aae3f3c6af407980b601e2819c5db0c6e3e3e7c785f4a063186c2c9502f80c20d741d5502d802e40ae01581e4a05318dc813c77b0cb21db63b68618a04b036c03950238c224086307901f8116056a7c8c5db1f2140761448334a037160c3214ffd9ffa1b2a0e3c1c7039217422fec5d3093217f280cc4590e2617e432bc6570ec9405e0a08168a02b176c3614ff79fee1b2a809c2bb20231d74807c7710d814036145833a8c9319243828428a01717ac2e982e50bfd40262f2839d08f9401e19a80bd09f940167dc802ca007196436e5001837e011c0f446c38c0a18e232ac6c3067a19543704fff8ef63ff63be86be9f770aec38ec6191f761b0a387c7610e1d1a3638e877d0d193fee30685e70c851a1632b86848da71c8c39586d29ff31df438e4ff78efa1d6a7fac0df05493fce2e985fc8e2f1df438b4ff18c220c0c18282b504553fbe7f485d08d231a447f6c7610d853fae151829b017d3fa601380290a253f9e0e6828304553f96189862c9fc709fc1154fe18baa149c313846e9fbf12147eec43108ad3f6e009802907253f660e081bf1f953f5e1818fcb011a06fc140822a9fab0c9c1814fd380b63f4606e80729f9f023c20c836507d93f360778114860f184418683069f9718441834fc9816613da7e3c0b303593f161dc8dc29f8701841d3407580b6036c03a4fc18e9619fa7dfc0b7017600b27dec6190e623eee3b087729f7307040e185d09f6f018420c83a69f6b179c27c4fb38b26166c13e8423017d18062f486008857101c2154fb181b606b27d7c0db1f5b016c0394fab80b6037403b4fa98ed21c127d3cc47095a31327d2c61906761dbc3b886de9f47135430483dd0ad212bc7d0c6190e3a3e7e3be876c9f3b0a0c1164f9b8bee146c7ccc75d0e5f1dc43974f978c1213542b88f95848213ae30c86b70ea21dd225bc60909d612dc20986349f27182426a83dd09693e462fb86371f1f1d6c7c6c77d0ef53e2e2ef848f0bf13e2607f81549f0f1104221802c9f0b17e47c1c5a30571) (ReplayFast.packedGroup 6 0x51613880b3016e020c1f783f11a9631a482080491a36434c05240098106014c1cd84090776002467f8273028a350c0ce8c78828b0e6c0048cff04e6102404180530336443a004cd47077610241cd808300a6066c0048273084a02ac0a281b5017602dc307812700520faa0dac0830336014c05586710e961c9c336876b0d0e02f405b90fd027e18442798cbd0cba239c118847b194a06d434f8ca6828b19bc3ac86ef016e0eec20480530c1e1d32004c009016617242de81b306960b6a004c41d0336102487e808300a6183c00480ab04da09c467a8d01208231841f88b8a8013107405d83bb081243f4029866d0cde1dac3ac86870dde00241cf81451977359c23d8cbaa1e702ec0a2c127033602f405b80830c22009c07180ef046205240a282eb21e500260cd90fd010600241ad814905d633d287ed0fd0c1e183488b84fe997f04fc0c88cbf05a6338288cc60f07db023c1f65117a1fa44562119030a227017c13c80bea1ff31bc8208d1e99ff17142de860d19fd000e14380029aab17142de860d04fa163c83f854e9a2309e46aa4cff84fa43fa34fc0530a6a081c0fc46778cde1d6434f8d25011a19dc688831904e6014c67f8207036e07da6a8d1131a9e101c6a85113881e10246ac504184ee4102888c053221f02ac882c66b0ed21c148825103a2060fb23a6c39f06ae0faa339c02f0139160605586730e521d342c0510d8c1a184457350fda1fa40c2885c41d211d43f687e8d66a213101c029835b07760e8232ec0530c2219dc1188d0b037e09c432e8cf8a0973fac1a0904aa1fb183c87e84ad1ab9441e20580cd220b0eec2165103803e02fa880c611011a0a0c118802b0c1e10741f64cf580a6184468e8d59011a19dc14180cd19e943fe2a7858ea1fb023c20e83e899eb08c41dd8d09037e09c467a865d8156081c019866f0cba01ba87cc0031aa132f66b4847b1979352665e90f91a9143ee6588d1b1a7a43e607482eb029134564808d1489df18cc27750f79ad212b46af50c78006354c2058d509abf183c6af4d558006355285bc60f1a7a350c7e784ad1a7d13ce830860f0c1a18442798add029203a486344f3a16e0bac6548d210c6611ec27950f588da1272879ccdb02be321a878c12b0245436e86d8d20a1df0a9419b8320a1db0cdc15250eb802a080a853c063214e33621f2c55707c92626307860d0c6612b44c450e9a0c23314669826d18f1000e3068002a1cf09b41758009001605241ef8222a1cb423c6a750e388f6049234cc12f0d31438634082691a2d437e25690dd85d62b4a139d0dd04e609d468250dd9a2209c46a4506fa0de356a86dc633095a13ba328c55715b107e632881f88eab1dc43aa85b0a1a706ec1758233043d01ae0298207006601aa867c29f06a1428617583208d7b197435e50458c1e13e2694c12f01920824133800099ff34944738cfe8d43021404390a108f620da340c26d04ca34a232fc47b1599000e2a2858e8003014c00087290d4207dc003800320890006029865f0d020002865c8e71a45414e00680ab20a6192a82ac08d20a942ee13e858ea16f42dc66c48e7837e239a85bc2eb1a491a2e0cd80830d1542c602e80ef024d1ba63ac86e8a15b06fc12f507b80ba049a820c0890c22092c116468b8642050c36c87290d153ea685e8d27a02242aa644d07b0155320e0df81e498ff0d2c1734c798156317e2168fa90cd5315e13e85929203023433b48ffa1a20cfa475c0d90549239e308808d049208ba3cac2c506a11dee0a088e68e3f17cc17346cd82563222360c65d0cc91abe07481208d5b0bac10f467981be408c00d8027206e022c2e485bd20a219e4171410f810a087a031ccd700c6319408790370116187c2e485bd0c36408c82d801b21620b8c33b825f01be19e613c8639817e080c2c2903082af022c30f861d0c1e184413c82a501b2055c18fd02301e2063a031c31f00c633cc66b903700c60c7c652810f0116183c308815702e2320c0958cd719de33b44518c5f219d0c7e66b831f18ca079225bc28f067d0c7e045860f0c22004c0ad406399ae022c503860d03a2018c087902320b6009c35681d71521018e031810e83a70c6c19d4063940e075c66b808b03a2416c81180270d5a183c3088a0700c642f43ad877d0ef61d743b8871f0d9a176c01980530c0629cc3e88a2503a60aa417882f5063e0c7411084b700ca228a031ca0703a2335c81b808b00c6180c3068611021e408c82d80270cf2075c3568a91144a2a3c31c82e514611ab630f861b0c22098c1308277046119e62e485bd05ba41446934639863618e233bc611219512de35586a90eb21dac326866d015612dc21d843d001918e6154909305e2082c856410f8c721abc172833700a6335c0458a070c1e180c306861102ae408c0ae80e301e2436448088af0f2a23ac47f82a918ae1a6463f8677021e048233bc1a1033e4054178877f04771dc4366410f80620aa433c867f0ed21d2c33b86ad021e134c85e875d0ee21dbc36086cd0c320ae417882f50476074c18e82208d33014c064819303520484834869898af18e43578cd721b21e5430888af0c1a240481b8a070c3e180c65180c918ae32ac1a8820b0632424a62bccd7206e328c045860f0c22055c0ae8337140e17242de834121760b8c6578ca504f2065418e81d303ae)) (q (ReplayFast.packedGroup 6 0x101405b869f04fa014c30786110c623334042826d206e056c0558cb101c603c43378c910eb204ac33e812080cb00142118273083a101405b869f04fa183c30880650c9233446ad808504da194a032c651120200142118273080a02ec05b869f04fa014c307861107be40dc0ad802701c603c4101853122120194378826d0e9634846548c870cfe11ec8784651800a108c139841d080a02dc34f827d0c1e18443288d090c9233446ad8271010a194a328c005084609cc20280b704fa183c30883df206e056c01382310ca209b433bc2711a0119461ad808707761a7c02980ab0cde1d643778cbb073d0f7e0028cd680171a7c13e80050c3e187430786110016332c6a0808b209e056c00d80f1014a00146578ccb0c1e1844045815b01e232340958c6700c6014c202841d0846108469f8d4307be34f2005c69f04fa001430f861d0c1e184433b800b0857334c1f4c08b209e056c00d80f1014b1bac05f400b8d3e19dc002861f0c3a183c30880a50016000c666808b209e056c88980f10dd5002e307869f0cee33fc7e780a50ca209b4042800500a63554139800b015619ac3b487051aba1a7c002806307ba10aa052c69f0cee19441368085000a014c307840920e609cc05580a50cd61da4382910719aa356c04583e88d3f001406480c1019a3394637905b19a519de002842304e6108420e8405016e1944136808500a6183c30880ab0cde1d6433e869f0cee334c0da903702b632d407180f108f643c464a469f800a014c3078611199a40dc0ad8cb101c603c484f8c908cef0014029860f0c2202946688d5b206e056c65980e301e211ec8788c928ca740dc0ad8cb301c6438a328c27d000a187c30e860f0c2219dc32989011a3e3314328808b209e056c078869f22261bae06c80df031d1a7e0028cc5206e32a430786110116056c0788c87025600c40318053083a108c21086491a4218c41efc3df0cbb0eec23d806d073e1bac32d465384fa194c67f806109e6348a329c67704fa001405b841d0846108432986310c9209cc138865c8cef030406690fe8cbb10140528d628c6300143078611199a18c468d4653800a183c3088cc10c623402324c0050c1e18446688d1d0c6341c40ad40a5800a018c1ee80a484e7067c0d18cb7206e3352052c0870776014c05586490cd5019602980870ca64422002c005019603346958065000a03241394065800a033406080cb21fa183c3088d2b1a8243fc17589c1000a43f4307861100ca22a2002d099000a09e405284050ca218c43288405081e423c6ac4651880a102420684071abe000c8724631a1f240c22acc60f0c1a1844175863315b902960528d62836b108c6b040a5800a183c30680a5036a066c65f905109fe0e9a0dac1b50ab2001430682790c220cd405290fd0c1e048c825829f109608643e346038c1e18446a98d211ad23f3c17586511ab506d60da9031014a344400240eb87e2205a052c00501d60b140529031084234c2052c0a52061156600282c51a2902960758005058a108c69a80eb000a0b4c8288319197e240487e808300a6183c1f280a50156048c10d8bf88247183c3088ad2814b1074075800505a60c648288cbf00a619bc3ac867d014a338c659812f01d211ec09140a58cde1d64377866d0ed61bdc1dd80eb000a183413c861105a60cd405980b700be43f4041805306b644241cf83e10a6211ec1f890eb18b20a7c05243e58c1e32a423d8bd881d703ac81841479a42107c68d40eb800a240487e808300a6183c301860d0c22108c20e8421074e06d469e8d1b1aa6353c175826d15b22b7405585550ab218c4336876b0d0e1aa437b81470292439c07583e0874f066c0ce8d4286af0d2c0d941b5800a240487e808300a6441405581458c1e18343088ad317fa2fe410d831d1a2d00160028405036a40c467f907f028906d6202840920e6002a002c1b50c22001413d860d066a43f43078845209509ce306827b0c220cd41a0905119bd06d6818860d000a09ec3088335068234cc0029051084609cc210861104f6183419a8341036a34c2139c19d0322339a0dac0050c2209ec30683350682340c00280b70c2209ec3068335010644441358611053e08b46914145880a183c67f8fcf1ac210446ac40ed82c22622075c4dd01da03ac7cf4005800a358a004c76b0ded00168648009001600146a3400b8c1e102c203906e800b001400490fd001609cc32e860f1f9e020c0cd8053015619b43b586f721fa18343088c5f06ae05141758add036a066c04190fd0cda1dac34382eb0292038c03081271a910d5e1d8806106ae0e9a0dac3e503690516338874b0e4e19b43b586f7033643f404181450ced1976307860d0c22354c6ab863315ba213c1758d1b04ee13ca005c60f0c1a33fc13e858f00c23f3c29884f30016343c0cd90fd0106014c307861104e202ac336876b0dee357469183e107e20bac63987e901b202fa005c00b1a1d13ce308808d045a13be15080be8017002c0cd808300a609c405581f90cda081c3b58d5d19fa1a1c35490e72195001600480051a7a108481841b58c66356a0a2c4ef1ab634841f0904107e231c2002c00900a643f4818819b080a02f405b80830c2210742108d4f1a0e09c4055866b0cda1da43b586610d0e1aa437b814507c200148738d1b208208b463482330139) (ReplayFast.packedGroup 6 0x426430690450016240483083a7000e34fc6a184ad2062350c208800518860374480805f000635040328d3d028a01641ad80ab0cda1dac37b83e107de34ec0218072800f002c48080071a3a0bac6ad860f0c22443456984e91599001e0058007013a037413c890100be187c30e85c50b7a018c0c580ed073615240ab820280c7037402f903e800f0e9c00582791202418403180dd000613cc2ac85b5043e0a9411981231a66001c0688cde800f02ac336876b0d521a1c69a84ad000e348a091c9010b6a13cc1d38147015619b43b586870245001e17586ad000e0522091cd67074e240425682cb21f6048c17583e4843f24042da8559000613cc0a3821e8b6b09b469084ad0289156613c8405081e431a0a3c9010ab235840a38d1e8ab324040688cdb028e339a279c61100b2346c17587ea80071084001421f824a03741d3890120c20a7c2e285b50c3614a405586710e961b5c336876b0d52240430784f30ab212b410f89fe8ab309e44808d2105d643ba10fc60f0c2212b469182eb0372087c0ec8ad489e7183c3088ced21be33e2216c08d1f3910ae141858e87d3016c020807687bf035c0d9400b80164262169c671015509ce2039094836b00f402d9046824f01047d7412580823f4a076c60f0c2203b417581250c061564498812719d5049630884ad21ee339c638855702c224da076cd2518c6336c0768d20813b001430f861d18a63e9c6268c370ab230f4820818b01da30b2031c0051f4e049461e400ba0621844005808d04ee08c4002809d0166018c0da8c3480c7002c04e84210166184404682770462001403181b518850276308808d04ee08c400e84f280c7020c031800b011a09dc308822d046608c482088e720ea33fc6a880b3036a001404e8c46836b00740abc01500e502760028c3b189230e4616827100720fc40638c890139002e005903100c7055c665806304e5055e1d38063a0fe018a005c5c90b7a002c171412782c231d2005c00b20610496307861121b9002e00580eb00ba049c009902481d70014628400b99ae002c0758cff20fe0e6c13e805d000a18440928fa7216e037417587f1017d049613e805d000a183c09182eb1886037442280be81d7002c092842301d601940ab814719ce03440da41579ab20344671414785d612b409140659a820344670400b8016001461e805d204a19d47d8400b9a3a055c69284131a02015c0028c3d01ba331402e812520c2336c00580650156030c81f8c6280cb183c30684ff0ce21d2c3938d250826436c68b400b99b6347469284131a02015c092800b0156034468f400b9a4a104c6808057000a30f406e866f0eb21bbc005814706b6019468f83a107620ecc68c807d808601f2005c66d0ed61a1c0058d1682af001461e80dd00ba09f40ab8217817e008409341579a3a347c2038d0100ae001461e812520c2108c21081570156031c631803d208d055e68e8d1b06b6331469084ad080e001461e90610cda1dac37b83e107de0fc468c8c630086411a092c12504da09ac68241258cee345a075c42120ea108c2029061015619ac33887690e961c1436b80eb024a335c202842120ea02ac336876b0d521a1c21180b304fa0a94119815705d6351a0abc21f000e06ec0a48d09095a342a092c337080a02cc02e8157214204946694157880a02cc02e8d41024b00142168c51076201ea075c66d0ed61a1c68b8d1d198a3484005c4ad21e50016851842b001603ac81883df01160a1402f904f0c22183419a861f058a0d540d580bf08460b4c0028cab034234b2075c3df001610ac3068611050a0cd419b905102ae445430786110116056c071904f02ba40dc00280eb0d32068467340eb9946065c65b4063884633fa002c005221640c2002c69f001610ac14282d312020fa484c860f0c220494045815b01c6413c0ae800b0c1a0cd419b800500c6414486c80eb0436085c14f8890824b1844005860d066a00140318125198a099410d8217198e18c4825829f0f7918c665086110846108466a865f19990fa6005842b0c1a184414282c5066a017c029861f0c1e0f7c045904f02b6429407183e906aa06ac05f84050c6202ac04280870c9118c600582c500a619bc3ac867d0c621b34090463180160b140028cac87d3183c308808b02b6038c827815d0016183414282d3066a0cdc480805f00a641440ab90d901d602cc20280850d2e02ac1f48ca28857426400580050b9216f4306861104f60cd41a08cc905bd0fa602990628017002c84c431d8d02438468941578c3e1874307861107d1049600290a681d732a434c8cda8017002c81840a5a06e17242de82e280cb349429a8d008017001430f861d0c1e184413e869f0016332c6a0808b209e056c00d80f1014a00146578ccb0c1e1844045815b01e232340958c6700a6101420e8423084234fc6a18d3d06b61972005c27d000a187c30e860f0c2201942158065001600140758125063a001402f800322263fac66680df0542055a18ec0050b9216f4171903719ad04961cd8409077633fc839812481d7183c0458089011e31740758cd0824b0014139890100be1a7c02991131fd6037c150815721d10196005869f000a183c3068611016e101420e842304e618c40328cd3036a356481b815b010e32d4071847b17c22b2c18e81248c63001421182730842))) (q (q (ReplayFast.packedGroup 6 0x32862f58410823f03c40a94119823e004c08c4c95887e11ba649c67d02d932462b9859a991b15cc31643998ba60c542ba862c87230e4400b839899131814643c6770c9531e626f843f08e131d62b3889098e71c3439785190b56115a638c4d906fe100a637c43f08e531a618d82f298cf15ac2afc76d0cba157a630c6470cde158262fc5cb0a52149c0278361072531766268c598d9e3fb48574c538b5e0aea628c48720313136041808511cd312e18c830298931384623c14f099131161c58fe098870a9c15d4c418e1e116261fc5db0bf11c1e14083348c9b0e0c3268706987b1434285802c987710fc26344ef853213ba61cc30d0c591df6269877c986f162c05f4c35821a05b2619c681048930c6243884e985b19bc3234add86320cf2565c6190b3a17e24e0c60b0eda0aa484882f493130a7c2cb48e785520bd2454c1bf0455224604380850f79213e86185f88f8f1d7c2fc47bd8a0a15823bec43309691de604480d7017d1dde00981e48eeb0d741e58fc28ee701240514661a0be1982190c5d503d5018e859806306411dc671d85351c691dbe07b81528ed713041f24769809242123b0c5910c591d6631485928eaf138c316465186d20d9c2e844f18ca213c23a9c6db07250d261a4862c8ea3046c271818a83ef1624297406b836e01ac34e81f68e9f051c120474d804e04523a5c3470c591d1619a830f0e791cfe13e82a481571aac83480aa8e67036402387328e7b0abc7e5473b862a15d4130473384a64212168c2d705a21742398c41f01391cae20f83ac8e530d74393c41f1f851c8e06d81b284af0aa4177425584ae0954316471b80560e52389c5d30c591c16314859a8e030d7404e46678cce026237fc4dd0dc50bb61768f9e8df7011c05146f79f7207b237ac42106ba0ea212ec6930c31096612e862904b11bbe31f84fc8dd73ef428f46e781ae421236cc2650db11b9602280a88dc71864349833c8db70d8c1b085d08db341b411041f9807e3eb201cc267040a031401c823d03f11b5e26a86d58c8a0b867f690aa85b30ec4251429385b2170c17041f981020a4a02bc05703f11b36302902680cb09b403246ad810a1ab2365c6051f21064e3088fd68243064c09046c9832634a2339c0810ce51ae63059092800b00147d346b780960792359c60520651abe1e28fc48d5318447ea406f80a601ba036c05300d9158e30385628abf181c2af45618c0e15822aec6070ab9156e303855a8967182425944af8c1212ba0fbc05703ed08860428220874301641d04099810202621f1c08707c50e7e02c839e83f7015c0fd41fd80ae07f21f0c08707c1026e040809a8c6b181431a42ef8c160bba25ac609096912c630484b085eb182c17a42f38c160bca178c60b05e118de30286368c77181431d46a78ec21cea34fc7610e351a6e3b087308c931dc432446978ee21bea34ac7710d651a3e3b8868e801b1d6400646938dca1b8a344c6e50da91a1e37286c88d031b9435c467f8dca1a9a33ec6e50d2919e639587228cef1cac38946758e561c02338c72b0d2519be3a887448cdb1d4439e466b8ea21bfa331c7510de9197e3a887328c871df4321465d8efa1cfa329c6db0e9d19463a587268c831dac320464d8ed61b9a30cc7790c31192e3bb86188c931dbc30c46478eea1862322c7730c3116c63ab85b08c871d4c2d8400d8c9a0032320c64b001918e6074805520b918c62f485fc8c3f183480d4603811a3f9a300c08d1fc517fe2e986008153022405445298baa14a21f3c08f07cd0fae04783ea8407017c1014231811a08c2114c08d045108ae046822a845b0234116422f811a08ba2dac60d0c8d1566306864286071844181452f8c1a1902296c60d0c8911c62eb84708993183c26444cb8c1e132a266c60f0999131e30784c6875301841d4407b80b601ea053c089014d149e2ea85268a57175429744f38baa14aa267c5d50a5911d62eb847488df175c23744738bae11ca03bc05b00ed10462e985fe8613184418443058c220c12180c61106010f960458f8882ab022c0aa41538116054a1d7c60f099d0eae03083aa875b01841d643a78bd23fca18ec3651f6d09ce0208faa84d300146264223800a312a10fc005188906a60028c3e830f001461e4185800a30ea0adc005187105660028c3282af00146164149848a051e36281458ea21ada0a1c31104b5048e0c3862b03090196042819b05d601940a140ab8336015c357409d80c20eba032c065044501ce7e384fc80cb1b2c34440638e521b62001c0730006022c002860f0c22018c0ad801b002640946238c43010e413c0b8815d20b640dc0028c3f186642746168c3104d201540cf803700ca0264331876b0cda09cc6244065800a08cc11b8cef1879018e00180050246000c002806500e60274480831d0006018c81b8005187e422c6198c37033e0ce48528c310252001481b8c3300aa021c307860d209e05740d4869b0e9619c40558405082213fc626412380c6310a032cc4700c74294032805b0c3e1874823806282430394094812080e7000c33c809d00be000c07580dd00ca01ca076c029072d02960028c40813b02940014065807e022c30f861d0c1e18440ac4063831e413a005c1db1f35000e66b90990016000c07580df04f2017c0318015002218e2031c0df20cd001e0de81ea8007) (ReplayFast.packedGroup 6 0x7c88c90490005406e02d83bd20360ee46e5447988f220d280dc05b1b990d5e05783569b8b15bc0ee82bf1a5214821dec3bd07763df20cfc2510d6d01ae103806a8003067c0004cc9999242f202bc20500ad203e1d8880e9aeb37141fa8d749edb053c15783029ec317bc80d479d89a61e72698cd31215d3ab62368eac901f007c00783928aa3203c7b090a51eda154442b50a580b642cc6e64f6d873a20d27b0c80f00c2016c7b090b31b813d86852806121663d841e08f6ca14b1ebc43090a9214942de2d182baa1671ebc8598860a15342a4859c48b106942a61d8801f001e0e4c236806100b63704853cf6f078a3dc2852d0a500c239f2852d0a51d070eec74150a580b60ec43d79061094635f2850c5050ace146a84fc5090a5136c66d88da8a13b18b41a382e68aa30ef42a88f80a12b403c15f455181763f8c27e454d8aa216fc2a64eb3815e06ca701c01f001e424c1ca4df39be63acc0b18e029be705940af8df2a1271754646508f8bb618d27f1c5ed1fc5422e18d9014a0ff02ec00f83e6a0db1d74813d00f05713ebe0ed90aa9b93435c2fd480f87621ebc25146558caa42ba3ffc05b1b6d1f0602d8d7e8f5f402c057878f0366417402f880f1b92409c097812b20da12643ff8e5d08da1ebc3e082bf201e1b7c7d7833ea0db409c3c78dc9025604bc80580af0366006c007811b1cb9409e6e4880f201602bc3c781b320ba0174747805d0036003c40581350932046c7224dc980ba016c6c4900b015e06cc839880f0f1e417402d801b001e202c0948499023635fa407c78f1b9202ec030805f00ba41b481384fd101e153c2a885cd0c7e0b8a83ac05d00b63622407c7b100d220d44078856a0e7016c6cb480f80c2016c4074fe780d2203e1ce8dc28f8307440ed81d7101e3f9c3e05045861e4112838c5730a4d41be2189008a0db018402d8f730776373a833c5770c59418e085845e9b5f08141038dae8d7b34a415c42958d7a0a52830c78f106a123440550278176409a6e4cdc920bb17ac7f950278bce13f2098cdb50262360a6e4c0bb204e13f46e44f538252360a72ace55025e04d47204e559caa04ac7454ead8036003c08d4dc9815e3d4c82d878f00b6372482e8eaca0bf02bc0d98313035941760978ee29d5b0174756505b85ca06ca825c33b208f1a4c3c24db1840a36c2822c4e1029e062281fd00f0575409e81387b1207e1e3a820c62d09c60e4a81fc05b101601a46e550278932179c813503b86160d42813d01b204d40ce270862ca04f20a43f688350f1e042c85786c70cee346426c8818a04b1c54857501b80be017419782af05c53f9e2bb852a9fc7018402f85830aa13f86284854e9faf3fec2f38341082134263128d0880af099c02b4fd58b96173c0e74fc5855e3ede18683029f6313840c7457f807a15fa37cc04320751ba637486f8875310841d44faf84123b427d3c0b303653e7e2f785589f3b130480f4f9186da1742358c015022907f613581fc8ca701341ca839708da0f5a2bfc0d500ed088611086b10ca615fa7c4c41d1dd70db41f34ea38c8e19bc2ad47218cde1c82723c65d0d7d38ee83d82e2994b0c2c6524e359c6a2204085896c9c6b041c08688d4842f017410b4e0780be080c01180be8d1b1d74397851882d71a340b54e018bce3fca6f6c611061618b26f4c5831baf17b42974dd58bba17d26b4c03f00f1359e28285189ac716842d18d129ac317bc195852c9abf168c2fb444d8b56113428f4d5d8a12149a6adc6750e6935661c3838d005903b600980ec9aaf15bc0ec828f048d355602480a89aa7040c15e4d518c8a3fb415c4d4f8c0e1fe26a5c5830b25187e2f6861e9a9308f470b4d479a8e37b41f78de89a8f0fc41fa8ea29a87179c2084d418bd2104269fc35b20a516c62d8867708ad34f604480210022022c69dc11b031934d60ee90aa904715c441147d38af20c642ac47c58fa61f12699c2bb1a631a1c3b385f88fa715a43e9481789ba135c40b4d2d81120044046802303d60982695c089011a097c12c857719fd34a632f86c49a0f0c44044808d053e341a649cc930c31349680790aa9a47141428d4d01843202346808d2302c2058c7284d239a0202240468dd502be3802411c56b1045347e1ee855a9a3708642ae4d0f87ba12ba3cec43308b11e2e047808b09be343a3c4c789020e04343c547898f12042c3ce4d198862122422c4d1787ba3baa68ac3dd0ac1344e22c8d1185761c5634387148ea30224010801101161d440914d0f887e1332685c01100460792684c32104c1341e2ba825e9a0b19bc3684d038c8e197c28c4d01811202340458def1d6205947234cff8022008c0f54c2d985a157267ec60b0c9133e61548fba8d8300bc03686c10ce533d6620864499df321c22b4ced82c6381a675c27f038a080a673c27919c133960e581cd0ba1338e2e881cd1f9533860de820281bf037c1a582a499bf178431b4cdb81be02fa66bc4210759335613b822a845309dc12481bf0451334e71780371ce5332e19e86df0dc2403c3af8f84999342a43ad4cc79f3217da65fc5050a3d32f61f883ef1bad32ee01783f1013532de025811a996b03f480f4cb3837208e40874cb18a1e32be2f885d0995b157418c8215060132ae06c9084994f3fb43704ca586460abc1804ca38a06146a23bc47708b1)) (q (ReplayFast.packedGroup 6 0x3042885cc2317da442c4cb519193163044303810d1ac6213c2b48b94a31f0dfc2b68ceea31b15b4427518b8c220abc658518986ca10641f351879d6a2f0a8c2c48717ce3ad45f151839d6a30428c0c70d08b2115c0869181132e0dfc4b051818e82181c3de86490ad225728bfc3d300860f5a884c4e1029e44228bec1550e794326864852ca2f7121c4bc51798baa30e28bbc1db22eb181c28285671f7a146a8b9c6070a0a159c7515171834e23b28b7d1230bf145b62d68560a2d7023c7c3846f08e20d7c088802ca2d3175c61cc6111871404680885faa2cf13a425746cd8bc613a436647c7802e0d7c8b246cf8d9e176c3e3516588e6458e0788114a2c30504473515f804e00a411880bd07d9457601480170235456e65b901f0319454e08182ba803f007c8a9515991fe17e28abc48717c542fe08590be8f7b159c3de51558b5e0ae28a9c0bb07d93ff67fe8256a2a3182c67c4ff7863642f47fb82568da71b4c3be514f8cee1cd28a5c41d0506452a86fc76d18c23fe486f514d86da0d7c29341cd839a06fc294514b846200ac1f65101a2021e028a4c49116c5451e2438be69fff3ffc31b514581ee05528a1c5f90eba403c3869048a28316bc22c513f8e2a1162836d06d0bf544f630288d8988331846208644a277121c4be4c418b56310289cc75d0bed44de2ed9075a0ea1d0a89ac75d0bf544ce32486450eba3fb485b85f6a26313a45f3512f821a0afa896cc8708b944ae1028538a25317a42a451279fda0afa50aca1503b63092892c50718c1448e84a875ca243179c0fb511f89d22f9243dc10d021621ea88ecfad07a9442e218910aa237005c0f55117883a165a14ec29d04c544564738ffd215544461ce8536a21f141c2bd8562a21b02e4016510b821a3142884c4c90b72183c61c4c518bbe3142883c687057544160f184cea2031d7c85e50ff8c32318434385ad057543f67f682ba91b3192446c50fb8216043443f4c618c0e318287cc31b0d7143de08690f388be43c638a82be84ff0a0c2ca41c5838a09fc11850ef8bce14b286ecae10af62b9a75ac6070ace3ad2824cc5308b13ad62828c60992704346494dc18c0a176c4274db3a18617ea684c5df109d157e303855e99b318846844cd181b601ea666c5cd209133162b38eb49983177c6e04cbf84f6336a356c26d0d5930ce27090dc9203137c61946a9806e36ca339c567197d16f607b907a824301540904553818219ca27fc30b0d51087e041860f010e33447e78ccd010a33144808cc1220233642e285bd0aa5001602d8061043e183c05d860d000a13fc1344d4f8c16353a875c57521d243ac05980a7210a436c00b83eaa1d715d4874908d07ce436c00b80a8a1d3434c8719084a1cf42341f3843f06be11ca872c1dd10a9311e84683e700560dac623822ea1c7005400b90e1845602f41f3489190be15d42b28081010a15cc3e5889110a9437e2d584b4a1bb053c26550db8c52189c86cc14f21af13242e78fca808b011484280a9016630cc8464045802e011463783eaa1a702c4059822b00560f9a865c423050602fa2a9c5350aa62162864c5c30601431e0ee8244a14f040c15f50758ebe17da619c14f1e45224644881dd18661d22839c2af05b534660858d18a0c30cac7cf505f83b215bc651505b804e004c0f5504986060c241868602a087410c03641fd837607f280dc04b0239405e7a88f5b0aae3cba75ac37f197d37062438431090133b66e08ced1d693a0e1dd8e829f3b17c428485488d5f3f2c1248192877b0ef46e586af1b9925565a2810d12a90ef61de90a69f1f03fc7ce4f5d94ee0dfc52c4f23887e1322759c4d7202d3aa62e886db1d4b144401647c18bb61f02300c1c50c0113ee20d84c309f5380e70181d703b6247a701c90303ba243a3ffc57505491a36586848716451226244848f178911e603d80790166005c7e143578ada146216cc5dd0a061a342fb41598ada3e6a000c15900020b640ac907485b301741dd8ea882b311e40ac812b05b105661ab81588f1b134c219845686af0d5c23c82d90256016c6e542d980021e3416c87fe8f1b1e343d7480f89a610cc75247c19f1e18d21abc4790f820d5a02bc1b700ad0d5e00087ff06ae203c23483b11d66412482f8e029d670eec8394ead83ca133a752c70d08ad37de22485d09b8305940af8df6906717042e782e28fff406c00043578ffe00041dd8f54800301847a68479106600046e0434383424192000c3571d4a04ac00083431d650006752806100be3c8c7b78f3f1eba099c066820900013a96030805d1d493a0e7b183c11edd37066e080611db937064198479026a1e3a6d9c1650186026a6c8c5cb08e520ce02d806108f236cc02d806100ba36141d880af20c2370425187c120b636423e0c1290f1d11e623c87c102b3018402d8dc31b7e0ecc6e5400589ce02ec02e805b003e006c30781592232408c23d800510651f0674183c10f8201847b74e838f8211e40308f629cfb15cc6ae478d88f61e323e0c3bb076e3d9c23cc4790762007c0078e7d072611b474183b1003e003c1c9846d0f81360602e805b032e06846c04e7d80c239f47568478a1670c3c0aa50a98d0e0afa32bc5df0bf115461bb865708ad11e62a890a92036018402d805d1b8211e46c250a9877a018485350a5a02617da824c0bb0172) (ReplayFast.packedGroup 6 0x1a3403184bd07b6323c8e8810d23120f6c52790e1012e43fc61286050c9619d433b840306de0ddc5b583d317da120c2188458a1ff07741bf918708060af433585a90c8d43863088ba90ba6329415785eb18aa43061f38f9186d63e42527d1d1149e2a0c548837f0c0a192c33b845d086229a2647c5f323a204340ae8c8f2182025c87086050c9619d4201837f221543860868c2503ba0dfc8c382bea18347445d08bab03ba42a63028eada1521862647d1d1021a293c5418a9106fe1814325867708be121c53444bd8d1a12f4621cc6723391cf6323866f188d1c0e0e8909e897b018c34684bc8dfb043420186fd0e061c3c33e845d186a10bc09f84c8897b322c08686070c321a1c39e8c8f0c5612f46218fca991f323c3038c8b021a3ab404b8c93027e435c264830b06d63d7662a83e69d5b181c64586470cde192c33b86190d0e0f6c7568c471a762e8c8248b9e9d5b181c64586190d0e3ab2647c10d0c0e322c323866f0c9619dc30c868707b60ff45438a85188e4124540473d991e18ac39e4c8f9916323c08686070c321a1c32586771a76326c04b8c93027e132421791cc993718643438c9a9d5b2e9469dc1dd057d326e08682bf03ba2e52647cc8b1492181c32586770c321a1c08682bb1eba46aa645c5672395319e01580171d59315605e80b32389311e283857b0ab50ff68b985790b25018e34683db042a43848dd806309a2311c8d0895907fa25c24acd0e121c643a469d43fd8c2e245c4ac896d03ba1ef43a187490d361a0433983fd0489311e346806309a2319c30884d909b6315462385b912c1319e2e98ded238d315630889630b730c3c0a784c90b7218b2623c3db042a1a3487490e321c246ec03184d109b2136c62387bd0e8643a487190e109a234ec3af8fed09b6136448a81dd1f0a114415f4c479a762572031c68d21c246ec0318c67178608541ed8c4718aa3ad44b64c47842a0f6c75a860721d2023c4b691cb161e1384623830f029e062c30c80bd034a1a4c19e83191fe1319e031868d21c246ec10a8c8b0c0208548c483db18cd322e52f8bd516fa2f2c8e881dd2381319e3038eb516f2296c6208c67179215e42a6455f9c063312031d1c918aa018c34690e12376180410a91890abe47444d08923132e18140ee86190d020904642c28b0b353156270814f1bda16e4264455f842a0f6c2af84e11d6a262a2afcded0b7216cc2db84c9029e3ad48d2895d1882157c860899480c7472434690e12376438c10a815d023a018c642830b0c22470c62a8712990b08541ed8607021a3ad48e590fe80c70f6c8e791d1021a43a4300918900c6315625e8c2b86160abc191830280c70cdc1748ded0b7230ac6478c8519363154264861900b21054040813f05fa19f40b48c8b032e030c1388062a3a347442b7856d149d474654185711741473e08682150c0e3ad48e5864b18c219dc2d591cda2ae11628e5c56b0ad2292a69dc30f029e34ea8e4c68d238f434c8e383e7005609fe115827704fd470e5478c291752470c61151c7817a47161529116a38707742b891c18c0a025c8dfc4eb04894386013802921c146f604b864b0cea100a8ddd0e3237600ac756c36d06be3ab28ddc3e7039a3efa884c10d22851a36884868d236b28548da51b995fa13744a051b796fa13744b851b592d6468626e8b76942b136426d895a8d1b0c343088a150d1a1c4c39ec4bd0e791a368c0868d17861a348d08bc4a35f15e41458594a343181c5bb85690c921d7485e8bc698a31cd439b86870cee46ac15e468da3024424346898f183604348a391428d1b442434686071322264c4ad85db0ad245ec427468d98a246cc591810d22861a3458951439ac6450a628c607142a0f6c8d0810d18a22e6c60f85690c32191c343866f05760afc2d681d10ab6427c2bd8c1698a3043462885db2286121c303830d055e0c1c1808b83027e0c642b48c93235e3e92628c10d0c0e2e742b486190d0e0aec2d78c5117d546ce14f859aa363081419d51af81220a2c12f51a1942a44241ed91a1181e30744c78b990ada18141bf810d235b192c8c382bb0cee46ae2d7845ca3430c3430391a9235630448d08b9aa35746a430391ab22f636ca8d5d1a90c0e0c3430c810d0d0e0afc15d81d1054e09841838091027e324a8d4c5690ace2e528d3c5690ace2e8a8d0c64b0c8e0dfc33a865f0806468433951a58ad2159c4ae51a38cee117a8d0c1d1012209828cfc57b22e541261d384832091466e1b68512942b466c50a519d87ce10742c9519b8b3609242948f890b25466618c833aa32f45341f3519586be3efc1f35191888e0544264518d83b6328a50ad1811429461e36386870cee18642d3845ca30b15b416c5181865e314e2f7852c97e3314c22e4a15842a0f6c50a9187177d285688483db17e22854892c48320b931062b49124942b08546208eb5142a25f44d08961086218148c74a159d6a04345cc837f0ada117c38886770cbe192c30285a5142a147a620cc0f042a262c303810d172a15a46204bf1842a44241ed91911d6a46048c28c29133e2ea45f88605021a0dfc2b684312259460675a918d021a46046148ba90c0a0dfc2b68c87990e117a8c0cd630bf21d748078c53230146364cf897d134225842ef86052319464688483db2321464e2188cf4a323442c10a9191230a)))) (q (q (q (ReplayFast.packedGroup 6 0x331c6b34a63988e40f42da4a4f8ade1922514c41d134f15d42c9499f83ba076c4d3499d830209824afc4d309b22e324accfbd1acd24860858458923f1a1c7c14551923e30246148bab184e2dc421991490aa2375248fc4d317f11f3e4cd91bb124d1bf634d86e08ccf14140ed851a8c9f04fc10a8fca8b6b15ec2f086348abf10cc677443586fe31ca202d1172119100626984d917150ff62698bfc83ab121c5f540638216450a02bd18100ae2f0c031857512b2015c0ea896a848705143378247133a156a0eac1d50c0e018c2ba80570ae618a42b283db04860ff40ee84010aea2dfc20291cf15f9101630389db03ba1594147913b234218621fec5730aea0f6c5318a4309ba45cc89485792391090e52d8bcd0486473c58742438c0e2de426e876d0cba467c0eb89ec83ab015c03186070ae615941ed81d5048607741fe840189ba025c3239173028a267a1fecb810bb60ff21ffc7430d36328a1fed1a12381090e2b285750c0e298c52184dd11b107565e78b790bb613748e04191a0fe15d4314808f0b6a432420e858b21a602fa0b7c6110bce43bc890852f07ce3e241b584c905f6174202bd18100c615cc2ba856507b6256402b816f1342265c49189610c0a077426c895e82df15cc2ba856509b6303c086816f03ba06448548baa8323043426d83fc82df043426d8a4e80af0f6c30381d507fe136486c805681a3344422f405780c615cc2ba895900ae0ffc26c85651c05015e1ff81d500c615d44ac90eb112218a43138565012e043426c860723220f6c323864b192605143358671027e10040b784c921ae0644068836b042a180487183e71882090c122811d080a015c6e943ff83aa018c2ba895907fe15cc4ae81dd0c0e159421a82bf0d0e285430c4435821621f21ffc1d500c615cc2b284db0c0e326a0eac0630aea256421a81d50abe249c031856505d20f6c1ff457da3461cd21ffc37f09b2181c8b986471d6a15f432f866b198a100c1ff81df1966031c333455f886a07540318565021a0dfc26c86072359075621a80630aea25640ea907f0c52189c3108565122a043426d860723220f6c75a864b042a19c486b813f02d2131451481a7112910d6031857512b2075430385730aca247c52584d90c8a3fb43258677021a310c8248a8483ab15cc44885750aca0f6c86d91cb03aa24842af892683ab0dfc26c85750c4e159417483db021a1bf404a91cd06fe136430391730c8e3ad4325857d0af6197c33b87cf198a11740ea8cb3086a10dc32751cd8aea15948e651cf855e329419185eb05ca180416d51cd89b2181c323865f198a076c4dd51cb8aea293452989150af6136c8b950db8c0e15cc2ba856514962a1c86d8a808abf311c3a1869b0abd436e26c873c898b17c4308808f1856329426290e319ca462c01649598c4e256486d51c9a31215d42a691c90c0232928e4c5f1231215d42a4854d06da08041f391c781660a942cc51c3873a122c2fc87630cda14da56ec1a515b946de2418e00a2db403c3a0916d05754446283857b222144ee34986810d0e0cfc89d8246a33f18643498687057216b41538c610ab608542bc83010b320c64806513b82ca0afa894ca5b233e2972885cd29057d315e62b859aa17742ec2cd50ff8bd63d7624e8ff29dd7121c2488b4e991f323c3254e039c06079c71a8eea8b7318442dc44558bf21d74397900f0ce6115415f4eeb857e1a1c30c811919013a8e30090729ab7450415e4c8f8cee3462642cd111a31310e08684db22ae450a4bac5d31bd925c6241884e80c7460403149658bce14ba48cc5791d451a366338f5c897b100c6ad851e87fb025c87f42f78bba17da031c063191e0ff425e896b0d1a0ff4268891907fa1a3403184bd09ba2e045218c8f236e1344308896516fe174c3898ded18aa0f9c1b5836d09920bdc4b7c5eb0ba125965bc81dd0a0a185c2ed8f9a923317546338ded1eb912f66478a1487fb018c647868d097a24644ba860512e2245c2b5918907b6191c3378c4712de0ff44b68c6707ce10747ce43fd87b60ff44b849198d1a310c34684bd1232297c5be809717aa2f2c0ee85710c0a18643408c85048d24663468c43097a018c34689188153011c054491987b644ec8858ca507b6322c30386470cde311c8e186190d0225940ee91730af23bac04b8919048d3bae8c48b7b16fe44a462a8eea92cb2f345e485d318aa25928e1c3db07fa296a89dd13b2215470630390c4a37707748ba513b9916181c46c510b8c0e322c30c86811702298c5e7809703ba45cc4cfc247133b15e448cc28b0b3112f60318c8f0d1a12f448c89611342248c4ce8c43132d2676302857103ba257e1bf895f133e192c32286770d36147c2d5850308ae267424183a692bf181432586450cee1a6c28f85ab2276115a48cc68d18861a340318c8f097a0f6c48c910b194a181c8d286470cde0f6c4af90d91336266462385d318aa26544b2c3e706d6462a4afc607234a191c337918907b6258c4ae896518aa45cc62383e70af2257c1b69128a2170f6c1fe891e9233323c48c8607221643644c5510b8c0e4694322869b0c321a1c4ae81dd1a7636cc870c4530ce524666478915123e249c2ed90e10eba17e42438918a1c31cbc2af50d986fe15a432586451d6a19d434d840304723312647c4e1061e436225ec68d1886) (ReplayFast.packedGroup 6 0x15d461c4ea9983637a45cc8c0f14f630540ee85030bba0562493c57322d119d60228057124e306c26f91911202023c26f843f0bae184460e8b99181e263c42e86050bb615b426e8675109e0dbc24182d9055e31e460a804d1d5140fe8e88243983a2e644c78a7b0c0a090a659cd2919451f1e84a877e808b1f1c65980448f8f015c26f8901087e13243e385d707ce107481f91c900ae01148c484df120210fc26487c707ce107483f849918f20f5c7e88598a0ff015c0228901087e137c26490b70f8e0f9c20e8bbd20fe0e5285bc4df087e1f1c1f3841d177a459483fc015233625ba81fcded187231527c2c1dd03b626ca0bcc2790b29011602283eb06be005c015908d0166007c7e7805702f2138c81f916a8f9f2fec26a8b9a82f301147c2830d07d600a40bc83db145245f410a9183008a423420e8f8507d600a4186917d0aea0d7c1b687ce9f0b011402b8f8507d60d7c271802b003e005c8b5908d01663f3c81fd11d09453e1602283eb211a00ac05e822b194a0ffa6ffc5f10a221742639c0d90b2d30860ee81db13712f362748be894532fec26b89908f9f133c12485968e93180418044039f960c0c140822a82f301146399181008a0fac1af836b002e00ac201801f00ae0f6c3e7874909c645ac24184e308e6040c2b386070bae19d4514857502f2176c4cc4a299332176c5e6916f03ba462c53c4999973a13545fe47498a0a159c28a80290c0e266433a862b0e91266626889991f0a0854186917c8f9f011402b87cf14512e8e58184d5162d1f3e1f5835f06d6138c23981030056007c00b916b09060db430387cf0cea15a42b28b9d2352176c6ff84ce8f9f0d7c1b584e308e6040c1b685d70c220f6c5d1857502f2176415785d082f3138c2398103061e1f3c8b7821503a205e41304ba386be0f6c30b9129151b2e5426a8bf49453423420e89a707fd2666268903d0bb61f3a481c5db120525c60ee89b08cd7159c282866a9207177c5f047478e8e0c123e7c61708de11cc24181030bf245b43ae4179861e11bc2398483020605e42fc8fcb0eba0a9c81f4749a2fa1d1e10a8c608ceb19147f6846f08e6120c08190b7109d19ae2ed84c5801627fa201c045211a28a40ae83ff87d600ac84680bd045600a4059917d0c524712121c4dd08050116121805709be01142eb8ded0ae624041ed83ff1332432489b43ff8486015c26f80450bae37b40c883db183e0ffc89b83ff087e137c26485d71bda15cc83f85750aca04fc8c883db150a2e8c3358c47098a3082335c7490e8e19f433a90da87ff24048644243808a0ffc02b85d709be37b42b9907f0aea15948c88901048619ac2ed87cf0a0a25c4005890292e3175c26f8ded0aea41fc8c8843f1202159433585730f9e14142ed860703ba191434d851f06de25c423747cf8c0e175c1ed86470cde311c26289948cd7137c2eb8ded032215cc2ba89010f9d090e02283ff00ae090c2eb84df1bda41fc2ba843f099204fc8c883db098a181c2eb8ded0aca191c3378c470c3219f433585730aea2a3489bceb5042a3292546cb9f21b62a02121c43f09be13242eb8ded032215cc83f85750aca04fc8c8860707b644dc26285d71bda15d42b286070c8a1d7c8cf824305ee2a32121c6070c8e141404b81dd0485467e8dd8a52a26f2e942018a86897b44dc62343ff897a015c26f85d71bda06442b9907f0aea15948c8890107b6412481e84c5123a26340ee83fe897b015c26f85d71bda06442b9907f0aea15948c8890109ba12f45ce4191864e064225ed04909ba29240ee85d707b60ffc2628b9687ff0ffc623404580ae137c25e8044a2d330e4346c5730d1944a673e91290eba17e489dc5db0de544a673e900f0e820afc87e8c4714f2075c50250fd94fe435e0eb8a0aa1a7213c32285a321f937fe2fc81d12245249e2b9868d0ae6434a379c5dd183112f62b9868d0ae645a2022c05712021bcc864805712021bcc4c886f31646015c21f84df1202464449385050ace435c37983db14fa2e6c0ee8097097a0dbc0228473035e23cc08a81a71c0637fa493cc110de7435c02b8901124e1bca875c1d71405249e49384df087e3e1286cd10b0ce53e16824891d10fe25e40ee8f8b0eba1cbc807867321b20afa493d04909ba29240ee88c91706041c8918f8a8de7015c48090d721d6322c30386450d361d7c7f6898b0de6120c89d46f385ee37047c281dd0de637a449350eba1ae43aa201c64b012e19c433a8402a1d7322c02b86070c8a192c7f6875f0d3619c433a90eb2276120c8c09128a277322c26f843f08de0dbc6b351299b823e14890c1dd14fd43ae21f84df099204fc1ed8b9521b629da871c0bd238d436e04b8403880605b486cc36f020611ca86bc57500ae434e26f9168a193264426e8b9aa1532c0c26e8946a0eb13744865049972a13744c54ea98be23aa281ecb9d09ba264a701c4df087e374e027804b08e5312e80a813f1895319e2b98c66998f0a3c7d24cb387d60dac1b6896e993715ec623903d19bd2ef62b9859297032ef426a8b8092df174c30882af12dd26262b9908d07d610744c48c668ccf159c3334c2783ae090202bcc2700ae31ce84683eb017a10740158c4304563292621c5751311309e02b908d017a02cc20e8bcf8b261ffc2cc4bcd8bb6159c83a8c4696ff0abc1844b0f8ace)) (q (ReplayFast.packedGroup 6 0x28ba90ec5050ab945f68be91d499c718446718402a3ab13840a791d5189125663038958a2fb10fc8be521b83ba486635e8d22a42f18243038c00a42b036c0c75213994e0aea8e8cf9107d91c86390855a9aa307746a84c8b99164742908cff90e59483e2cd812507a948363038fbd1989480e00a8027240534460858d10a417149c02781e48c07184430152098af2139c4b252078dbe12da88ec41b211912f688e84bca40b3fe4258520382361b9a900c6090c0e2e428bec14f09c20c3c8be51fd9ab2149a815c04f20560e4a8fac60123df0b1418051d5a3ae1332657c02700561122642c10b1909154665791310aa145f62e78447080600548ea5131865e249a657c30f226215448fc917d183a181c657517da3f244c42a8830f0c0a32be8f786110ae6459c657852909a20a9c0e88d50a263053c8f9813f0aa245f48fc84010c32191432586870e1e19e489891f50bd63fcc24191fd14da27fc47281d702160afa8fec4331f26116408588c8a3eb2edc5bb8f9308722eba898d1f3080247e4325867917862fe460e84332261323605984fc8aa332342a84ff1864e3fc28d6c6050c0e30a2646c4e1191945ae20d83e6986316242c945518aa246b2355cb9b183e2f347d145518aa230c2006c1b9001a1aac0874c31a2fa10048b58c309abf06fc66a4c31a3e645f45db8c3117b12eee24a80628aa315445dd91e91abd30c62ef8c309abf0abc8be84010c1247e432586791abe10cc18791fd07ba3e4c09f8fcb042a31842d691f4a3ff15cc84f51f5861e100c00a8fbb020647d465751fd973a37048e3c4871705357e6af8c1ca26344c42584d5fa2fa10048fc91471b812eee8be8a430c1210041878b770c961db432286790cba3fb46af8bc71d46269c09f82151775357e8be8bc307ba20ac414830f188e2f042b98e7d213e0e341c381d1238e3f6409f91551f2510062008d5ea3f70dbc5bec5730a551c0e2b987029487290c2b8856914bd290e5be856b148547d631386e68aa315448d6c2af23591b9e0c486e7031946b63e79183235a192c33c917d061e2e6c8f38bfb18363e4c09f8573195d15468fa8550a3ef00540158392a3eb30ac6528323061e17542b98ded039a05dc66a83508aa347a42a851f38c12181c5fc51e9865e46047cf91a38b1213da5ddcd5f17762ddc5db8bc323da0f7486f4d5f96ee13545db45519abe1542407c80f22d5357e8be8d5f2316468a657d1ef032614a25c0c5d5195d15468be855123ea2f1a2a8cb810aa132be2848cae970345f418791e9072601240268b80a3d345f415785d50c221b6c2f891e89813181c60451a388022d9c5fe91f30922157a2a8c2af23ee39f42a84acb95961a1c8d182b89abf10048fc91e31b81154620091fb2316154430386190c921a1c3ae90fd1abd47ee20091f9227945ae8b585690ad6291a8fcd1f90ad215ac52451f9973215c453d51f7a2fa39f45e391e923eb44f48f6cb770ad22f0a8f4cbc7217a1d74807869514b2185c18791ed23d20afc18c810306022e0410a809104892e062688b8114b22e8c0c790bd034a1d9c34984b713d547ce5ce837716cd357e6af82b8977718243038bbaa3e314340f251ef8b9a143420151e9a3d22f1c5e0857b178547b652c81d713d5475608d91d4a3d70a3c19d51e98d962f1a8f3cbfb08662f1200cc08b0032474a8f2c2b50601478e8f18eeb23c1478e5d78bc509162d0a8f0cb65090a2fa28efd07b0525472e8e58ffaa3bb42348edc41b083a25928ecc4a308dd475e20d84fca3ab0c3c1ef51d386060c1404682b4a39b022c0468304a397108c27b51c9815a06cc3a851c7861e0ad4016814b08051d261878ea302961d2224bd1c7091e125c5a751c7917e122c46e4749861e41ec3a442b5856a0adc01651c5811602240c651c18366062a7f8c305060602342e18ff087bf06241ef818ca35b18243038c0695971d9c56551a38b52168c42751a189aa29227f8c3271fe20c1414185588e930abc19785ef0e920b8a301c3010c0617428cfc3270a59466e3b68ff91f2546461af83e6a317462c2b4856b14a5462e5488571175532b6283857b195a337a8c1d1830ad215ac5285183951e15c45d4517d89c6323618785d50c2232328b6c1ab06a145ae5398571172142de21785af216d298e1ee8a62a2d30a9c15c51678ae61c4a8b2c13f0605454e2e084631fe5412e8258636a26f0c8c1578e3aa253075c15c511da17a44f43ad8f8d095312a42da50db8a9e152c2108fc2a1a70c6449350b7a2a611ca83fcfb903c940fe21c9166924f17ac157830f124d3e6e89386b4981318143048c089d53040c0d281889d470abc1978302934f0abc19783008abf18242af492786060c040a586011c7519d665283231d450ffe08382be848742f40c8cf9b0eba16b4813416f8b461af202bc56d0c95007e0b7908d083a269c00f4045a24617ea00fc16f008a007c1f5836d06d625bc60d401f82de0fac015908d017a08ac652804502de0fac633805707fe47441f5835f06d6005c015801f09c645ac239848302062fe45cc860909aa434a0b7c05709be175c0c88c39239e015c2eb84df032230e40b78901008a0f6c49384df087e132409f903e8323015c022867509be10fc26485d71bda06442ba8565027e24041ed82428ceb015c02284df0bae19d44938ea91873) (ReplayFast.packedGroup 6 0x3fda142c285040532ae9278cab0ae6493402381e50a1a149a1fec2eb07f94956144858ea08341045494bd397a62982929c0d92459491e92389cf03ae28aa928c31b0679492692491eaa49f32ac2b992450a5549366558b7c9f7f1384223814d1f7e492e8b584cc9f7f13848a384c907ce05347df52499a4a1b7a923cb23217a1d7480790ab152d4916129859a97a72c445638bd31ffb08647fe47c78f8e18da921c5f122021742920c1d7222948868559228981741045d68b2b142e4884605523f887e451a91ec1d7215548ee16f923981f6174291ac0b1066948b691b85969f333e64915922ca08330a410c8af0995701248208cab192144061589234945f017c05c91008f8329fc3e08a2f24562a3c2bd8a8a945f28bc51847c18f8229f291bc0b10166163a52aca5511b548d6159802ca08341041298c90a467163c2cc52319b1211ec6e14b29850e080a575c4fd0846166231dc6350c761784575831b165141060249040a45f0534266522d964215ec58f522b8f82332418d90dda1ba2b8a914caed0af62baa820c3150ae6175429485c50a164102911cdb71e7208247905205a03e32dc09151e9887213a480451e189c63e1c016811108e146ee5d784e9176d466e472917f89d223728b2c04d02352af655e84e9157d03d607980f50ba1455e15982daa293407c091514789c2131a7fed0ab06363ff2881c1b30245440602e83350525434e22384c8a11f0b9c8ef4f99a202423a77fc0a104bd3bee20f83d69d4b451c5e148dba3c2236a52aca550922121c51c4a5594aa122c51b4bb5a2922d242458bb291b72ed446d848d169534ee1eb917f1f59090e0ee824284ef08ac14182770b3134267748eff0aae3bea665c5050ab52f5620e91028d5717c42a5468b8c0a181c5ea46698e2a1e32327c68722a918f6902876c8aa30cc42c5855880170abc2a8800b026e193c31e8a8c8cb3139c32c464f8016154409b844f8cd22efa09bc64f0906002c2a88c0f0c0e29dc2b581371822113c2e782a71f76040c8ab8bbf09c611c2227c00b0aa2303c3038a770ad60c3c345863d17ea1aac6098be309d2113a3a4c8ed091e2f8a355c68b0c7a47a2345c64f0016154409b8c110cd7455c5df464f80161544607860714ee15ac09b8c111a122f8a325c5070ab9002e157800a87fb039c345400b801629ec2b783fd0c7a2fe48f9830f17ce1d2460e84e9089e13545cc44558c0e13548cd416f82de146a005c56708aa141432585db00160ff431e866b13f2176c2b38505001610e42748fa313c1192e1fe863d061e1d2432744c58a1e3a9222ac13707fa18f45fd8be908721d24355444f8872192c36686790632459425843fd87fa29ec0ee856f1a76434c60e85db04850ff666583fd0a0a159c69d90d308aa176c00591bb089e134c4d985670c0e07743228fed0d363e62227c5670a0a13121fecccb0a0a159c69d83fd0bb6002c4f585670c0e213c269844ea377002c4f543fd9996434c53f83fd2375332e66591cf829e30aa665d0d31a76332c91184550ace14148e744558ace181c5e38a7f07fa19147f6869b08a9488e69d90d30ace332c9149222889f2edc53681dd089d48a62b385050bb6002c7c289eb089e3702911ca7f07fa1142665d0d30a0a159c69d830f029e0c0c7e58319042a332c0ea91cf8bb6002c754d1cf13d507560ea8bc69997138466585db1d51332e53f8b2517d607742ef8ccaa43f053c18151cf892a222a625c4e9189545be24788f4a02b15bc8e74c4b8eba1d6c85c8f8d189612c2754c5f90eba1d6c3a08f8d0f7a40541ed84e70995332e6658ea922dd484635e8672a39f077432291318d363fb415f82b9020616b490f84728c7b053c18783030bae10fc48091d50c7a338a691c5671a4534ee09b8551182204dc69d913122fb13645cd5131826e29f40ee8c1b21b234ec9068b9aa1c31a5436f50d98ade159c5474d3b826e2f12334c4d9172911562b781dd1a76438456544278cd2109a228c1dd1595113e22a844f08a24362869c30f1d46053c8f44ff1865e187a7ccc67308a60afa52fc56f0ace297a691c5f51f32348a75ac495090e2372662d2110ce5249e2c58feb22da02fa34fc37f06f62cca09bd1cf0aa204dc6078a770ad6181c58e8b95226245f45fa84d514060a3c8698fa4826f473c09b8a7b244615bc5fc8b9909aa44c460e8be7124e0c643664137a39e04da1fec3fd178d04de7f88567061e44c415785eb124e0c6475a864f198a48a426a8a49170607742f1843909d21b0c3bf87810f0a403c34f8693026e2322914cff1061e44c415785eb124e0c6466284010ace3ad453681dd0bfa27fc914828f0ce61bf419d4cc58c9e159c303876d0c8e3e3432e865f195a48ac3668a67170607746628673175e0de42fe8b4ea45729b45c58bf703ba33141d38673176e1264914464f8ace181c5fe8beb13322e7421c876d07ba3fe43274eb5974648aa23fc3dd207d04de19e82bf026e04a423f464f896a193c75a522b964a2c5c3668b12a4532e2c1bc8b54a44f278426a89fea44b107c2a651cba39643ba901c49d1c01440e04791029fe3053c18792231fe2480a911d13122f925c60ed8970a4070c3c0a784e123aa173c21f92030805062609f8188a443075c1478f96826f04dc15f51418c8a3eec3879140a43f0dbc28f4a2f8af6))) (q (q (ReplayFast.packedGroup 6 0x421262fc50b0712149a605d26f0a55157e269855e965702d48864a2fa0a2000a2a1c5430ba1203e3ae880f14851b5e5a184d91665049e2f8854e808b2cac02285730dae427c0f08c0b1cfa0e3c1c484e3062a049c65591c905ce317c2368a2f23c1317e18a818f03660a842cc8c5f04bd387e21f8443203d1b5e6558127008a0c546058e1f05ce2cac36b81e103c6138c8e48a2f24b9387e59581271c3e0b9c5174e1f824e011418a8c0b239215cc65584e3071238341c78b2b005a04440c680f705ce387c05e829904be10ac2cc4e1f866a080c1494e0d8a1a07842944b2b9816138c5954d87838a317c2a54d1b839a08c262fc5870461302e252812705ce478c7ab4b2b808a15cc8bc474f8a1a060a36bc57304c2098c26782990a1a08c2334cf151b9a081c792463b84c2098c14c82308447141c68d40458cd239f41118573213e0744022812718be361c0058c09092e460c591874f0c761b5a111c2230cd12a4e18d8fff215529fe26a8b3c9423086412046b79dfa38bc11c8f2e8cd3002c3348c1f18321adc2ee90868cd3002c0938669092e01124ccce551b1e3d4c6bc46d794a2289c36b8a748e9f2cac5498a1715e2410414781d70e9e48f2370c219247a391c2ae44bd85521b821fbc3f70ab504de0eb9248808b049c02281371cfa12f462f800b0ae6427c0e88d871332302c5494999a31626645654137897a011409b85731c1a307c8c58a7f142210fc23985270a56044c8f84e0d897a049c0228a7f183e462c5088c5f1b0d2bbe305860715dd28466048999109e177450881d715952e8e30586d48d6f1adc57344bd808a049c2b984bd1cfa427c0e88c5f1746361e91f8aeb95d6055c27e4ba380162e8c591863b14f92e8e0058605187e176c3ae900f174642ac65b884f1a932b4c26a8ab4996f15c42b58ab8974730fc3ae900f2156287a25ec00b024e19a45d1800b008a049c09b92590979309e0e890aa9747002c0938ba30cd319a46138b2298bf464420e90e2984f499c31d4ba3808a049c6138ba3247e139c0058f989747002c25ecba3097a317a379d0ab046a095a25ecc3f0eba403c25e831b0de642aa25ed1f915c62b4c25e8ae098bf287c18d86b3249e46849324ba3974628ac6e08c558ae215ac5834c27824e15cc62a919097a7075c4e14a8f842a095a545d23503651a36045808d1f9519a65138a3313722a2c547831b0bc2141c2bd86370efe1e043c2900f0d4e1a4c85591b10a7118ee5728ffd1835011602291ad0016049c8c18bd50c321a0431d8b2b1526285c820828f184d18ee02291ad024e460c5ea86451fda19243bf8223001615cc3468c5f17a614ac0e88669228e139c910863a97a7049c02291ad06de460c5ea800b24ce2f4a633c31b23d52f4e3228fed17a645546774bd5a2fa2f12346c1270d1929567938d491dd123fe91b859891b702b48e047c1978e13645ce4045808a324239fc73f1e5238ac11c8ef48e7f1cfc11a823d1c3d1cfe70682371dd91bce359924d21b91b8618d82f0872715cc88b83928d6f43f485545f9808201e20c3c0ad016a0a92022c12702ae0a2c09b8cab0ae6088c1c981870d6e317c3ac8045034a1cfc19f86e10ebe1bcc2fc473f91fe30fa022c00b0316063c0788103203e451c273922b0f82435c02246b7824e002c9238b24829b053486943fd89fa132a1c9cc6707cd055e05e8156863f086417742238ae6088a09bc1371921088e73e902b213d04de09b81270ae6315c7fa41ab808601e209bc1ab026e32ac27184e10eee48120d5c4e3026e32ac1c94187a46e1cfa0c1c5730a51055e05982a4824f32ac09385d50ae60c4c271862d02ae06ac03d8183214606a20c1c60f0ae60a6c828800317aa164a0abc5d506260c7c3164127862632ac2b985d51b0e060c6f6862d0c1e049c14f905704be000c8af915a824f0ff425286b7024e088c0d4815714aa08dc0c381bf045d1ade139926287fb0c4c0c5818f20421ada0c1c183045315cc8d941838ae6166c9358cb71b0e05dc0c184e109a205741a5834518120ff419b822887fb295446d8eeb22922b02114c229094a0ff20e0c5cd0382482a1fecec31e5a39c41fe8f46a4d715cc8d98136996f361c1898cab0ae649c465b829f03c249ac12f514983a20a2c5da8a4304323e5265bcd870eee32dc6c3877724e213846559148a4e7086488a4777804e1dda938c313026e0a7c1918350826f134409b4e8d809e149a6c3c313195615cc2ea8d951b0e37b4316831f0356129403d822302ae056c52a823d047206a40c3829b04590c7e18f818a9b0f361c2b98e8d213e49c4294852b0b3614347ed83451652477a938c573213e14a429585950a1a3f6c14d83450406477a746c5730696166a248caa509222b02721c3eb0a160d7c2674d879956361c1c9c4e10ae614a4295850b1fb60e4c02691489b0f13442b98cab0626365409b4d7d9b0e396c6be812f1c85365614f82629b0f36546c381351d193656094812b1b2949be1c9850b0a5149b614f825b24d70d44934c2810461499e53e81d7141149968fc8dc0a4c7478c1114669978a2e6c5b28bfb15ca0ddc33490aaa043009c8105261a232000a92fd07b05bd476627191d8a4bb3e1c8ec525b8b8e18b292cc43f23b1495e5e68bfaa49f29cc2bd8a7087fb09b41fe524da17a1d9c349833b046a) (ReplayFast.packedGroup 6 0x5864cf89d081d315b451a40998ada1922017c0e9025e032401781610c72026411990ed0d3118e633290690c7139c61dd83b31b7d01f606e807c9a03037403d4ced809a03bc08d4875821a46ac7dd44558ad21152433c6050c0e21d2411c82b090e20e240bc431090e11623dbc08f011a022c18283090c56173c26647978112022c09187970f5234043db479f99da219a3cdc8170f3e13543cd47e98c12182c3f4481d903a135442246d58daa1eaa39dc089011a1cea3e2c8230f891c861ee85690e4212ba1fec0b7011e022c1fe4e61847208dc7304e53855239c269fc1a7020e394a35ac1a7020e393a207c40f1a7d0b862b58a1105c21ad2258c439096137ce157868c9b370c543a84d6f8ad2323a6b6c08d01160abc18348619be621826b5cd6d1b3635ac11a8d6e9b3708dc11c8d9a979f02d40568bcea22f02b40088faca21b0234045832f16fd441e0128011072944162fe8396a20702dc27e4dab811a022c18583049adb35b46cc823d1b5543f60ed9123217943ae2ba8712a1c7138c1898f46a1bb181c2b484dd0c91435e6b38b0f0e6e168c88350d38c2e364a496d0d309ae134c49650d39262136c55f50cf95a6135c49950bb928e135c58b50b789ba24ca851c577071e4412842c26101470364051506b8e5e409e81385ad0a39130e26184f683f715b40b741b7836e081c0fd50519f0a43ac53b50438b5a0ae26d8cdb111dd40ae86182f69c9715bc7254fe38a06340a4acc56712b13ef64c8810d17893ea624a88ee9ec3040c31186250bae47143c44f2384fa164a78fce4709ed3b9e8cd88f49d6f17c417142f58552086417a4eaf83b63ea274ed1db232d0bfe17f876b0c05396e0508262897f175c1f6c3150ead0dae1b584bf07d9396616f923b20f5392e0ee816e8e37005438d4e4982821ae26f7cd43058a152a6d8c61f1116368c44e831906560cbc45a81371155368e2ba8d4a9b27076c0b74d858aee14a213ec42304f932ae3748db11b451ba63748209040e3be2374cee704163c7a02ac05300a9033e06580cf01a6364a02ac05500b23612121c5db0ade090a1f1c5d70c1e137c316438386b20f8c3748382807b00f46554a219442076c4d24ddf8bb62c3a6ecc04d08dd343e21c8d0e9b03138c2394283850608c26bdcefd1e7208147904d2f86f20d5a430c8611bb121b608687e090cf377c72581611cb5218672c81611c91217672e8de102c2393242bc16502c63ada09dc86d03ba1f52098c131027604bc74e42cd84060b340e3485381ea0452420c12f1c8920d6253815487430d6c20783a080db00bc036482980d235fa402c01310091ebe027802d07121eba40cc085010637ba405c5230f5d201601483948fdb01040f581e50f9315dc29347b1807e046a20cc41906ca02720c8cb251326069c47a41438aea050a0b7c1910b3e05ba0c8c1910bed10a608684db22850a56065829500dd101e20384288f5f013c0f6478f8a1247fc73e902d009e436c0ff81e486db172c26484cd06da45aa152c60f05491e0e33687828f0f0c4486746a989ba36ca330c5751bd914ce2439051187d017602e91d301ee00b2278cc2307ef15b45d44321844a002a178c08d011209643d441218d52198409042d389be3c8a152c4e10e250a460ed856d0da909561c585771ab900c606481210062410a111c14f01770c3c18140b99872002a057c2a905e101861db8f6680bf0e2c83840519f7a0d5a00ec4db08bd006e09581291b2d003e30582a90c850016807860b0552190c32484d1216d00063d880af0036003c00288610f5e00044058835201617ac2fe878f036620a408d810b1cba0074030805b08f604bc6bd401d80ba3912002cfe310ae177489c8fe310ae0014057800f003a1d04028805f0aea0a7c1888c430af2206442e85070ad215742ad821507ba096c12f88410642095427080a280bf014405d87411fc6215c3e488190ae241847b0857910ba088c3f640518e823f8c42b80b9015e018402f800f100a014415287c9051e2064842902b1e3e3cfc69785711c5a15e4299864907ee2172028cfe310ae17742fb87670d261d8c3368805017618bc807878700c2017c02e805b00a215d4433857910ba141c29c853703ea3d842f787ed10a60b8c18c863f06760cf41488209034a373c6c09231082a13c416948538b9a42ac0e881db0a52214a433c5751fc6215c2ee85f70ece1a4c4028595051646647cf40bb9fc6215c2ee85f70eb63e3443380bb0172018402e883510ba163c2bd85b51d5e11ec7ba505789b23f72828c75d0e1a3f727f1c06100be15347f1857910ce1b2c18c806100be0174820c5f1024e17341714d918aee3644267502b80c2017c7a28f3f0a6a3c7a810c5731fff0e2c6ae4f998a8a2ca2665c56719953d4e2b3921c9e8f18348494d678ace359a0a6c4e1029938362bb8e0c95df18145774c9589be3252794c05520d53c9e26a86449a2334641548d10822f01347ed81169ddb143c7e142898bce14bc14490ee9dd73f6c8b24ee9807e01da761c5731a953ace08690ae8d233acc34890ae9a670aa40838d32986f162461b427d84fa336a738d21324a1395685d85929b6b39c46da812b1d390a76050829c91b7022c04488da9c8f022c04784cc9c570b242e8474581160224056910280330c3c045808d016a1d1400c4cab81aa)) (q (ReplayFast.packedGroup 6 0x1047d680b119c2001c0de85410fd9001e003852522a949d60de8f9d03d5001e0208006808f011c0f552718c0a182c57849c18ada2702937c46d0231388e26d810d1d590c267118308a19702348654b37966e2dec1bd8b9e8a3b140c0ed851c9a4f349c2fa526d86160c02935c01f1875499e21185969cc339846f04e2ba20238aa13ec55904fa14b27d8cfb1024547f6091818f09c2407a7d8cfb12071446624b8b649c3702140408e1a8afb15dc8fe8e0d1ab10d5e26c837f0afa0d5a811c41b204600a488c52658b8617342a550d9a1b22a142b58c229967076c6598faea04b12248734d2f8a0634ba704c4e71f4537ee18a899090af3fcc241902482bf215c704815f1bf5434618d90d0a4c714043aa4ed585ce3b52494c933020e22aa452c929020e229212cc08904b1434619e90d1217947f62938c3d03c614aa564ce0d23f924ee49d810d15914096812879c9d73041c75c4e8f8c1636ca0a9ce5d00363a3a07ec0fd1fde054a92ec2a924b3076c90c4cf989b6043467c4eb9834e394a744c5cd056647f2364cebb1d623ae474486c91b15495e2b38baaa4ab10a449546cf8d9e12f2928c937021a2b12927cb21131e069c478524d82be494238ac715057949262e185bb0b92173c745516d8b9a170c2e485cf19ca361a800c5cd0b86152c16785589f7f054c266447d887213a423e44358ada10d25eec2b317b93ea6189916c942315ac5084d0f89aa343a61ac0271f7d0a76189829c9017136c61a45b78b6e3ea20e1c24d200103060e1880a80db03040364143853e050a00cc025003136562ba8d949877137c61d481981022062923c57524d9437e30490dea4770acc91d523f8aea18ea90cc567243148362b6920ca387177c8e14c9389b6324a7dfc0131f7d486e2b5921aa18f15bc8634019802200626cac3111b2937fe1588dfe8b7313842dc523986ba0d9c239523181ae1dca802c04b200948ae08a8119009a32522c0c04906be0e520d1c1a30c661602910c585074a3e727d4c5bf0b9a17147d4521d8226044426240b989c202e2909c575097d13fe2e785c1233e130427f4ce78406339c2868528a4170a8c64852058b0641828f8d0e30089411e27a81f69d3315d414f8e991b291c061ec870107ad1bf682f86fd096d073e0ff81ce8663178c18d81d3208e1b0a182c331060906260818188886b136421a410982124062833c5d520cd471670186f6803b043400e42d985b20dbc17b875d000a1d6a8dfc51b1a5246fa8e0c5670ade28c2275c09709ba13ac12346e7861e13840a786e69e4714441184e919e46166a588ce91162237928dfc2a90579442e8858ca29bdf17ac30f85831bdd46f62818356869f0d3c29641c7838e2ca28d9c1db1e1f191c30c865f0d0e3c3a8d8c56f03ba1cbc856d00f1e1f410c28d4c3f9a4e30fa325c57b0c95387e271818f02460c3c70f4e9983ce07ac2ba90ac824339947678e111d323c3c78983f102413a8621885df203136f621184fc9283041c08589408d6312242898fe90d610d3e1a7834d04fa15626ddcdbd07e236ea74dcd471d413a460488b111d2208f474d51ab812208dc52a50f78ca23f0a682c0d7014d1ab626d90f6831b012c023818c881f021c20740ab837602ac35645a5815a06c228cc6450b4a1462177c55d1a0a0bba215c42b24aa0c028adc56d0ad23092859c31122b53ea632883aa9de315c42b68a6e97272e4c2b88a749d6b495c60f4e4183b6390415f4d8f83b60aa48444bdf8ada159c5c84bdd9856329419180f719d60b8a5edc57523650d5e1bf83569207240c2ef85dd17ba2f7c7618bda97bf177c6c78d930ace2f7a37fc1a70dfd3906694851c9c5b180475b4e23a1660c026dac5750b35363e2ef89f6891300a400b81148273122409c8495175d360e7d48bc09af3023c20d80be99373bc47168e11046a388a09cc48917d104ce64d88f2825b36d40968e410272360a096c133025a35e264dceb511a504c60988d8e85d704fc17584cd07b6326a17ac2a90ace077417a8219218e058c15e51a1a04a117a8cdc571237946662b8809709ba46fa11fc23f028e0ae28bec577099d312e21c8c4aa2f3076c4e15165890e10c41bf84d908ad456e2ba83e2a2ab04942cd4757861e18442eb8756a293495c31a4f2b8b9a16fc16d4b7f8b7a2dfa02dc05b07a2478277cc31306a13bc67788f2b04723be2778c23d046e3bc28a3d02d07cd06de2ab822080df06dc019806ea287071c101507980863eb2377c4230ddd130e20d84c28a8f15042a385d08a8714fc2a14e939f6e18041844e8b99ca08c234ec6270b3503e607c923880df1a740374e7f80b6037405f426d810a09b483c422184de088273cc01f06d7106c1b54c5998b202ba6f3d1eb194e44a26f1cc370b2d37763038ddc94a715bc2b68a529b1f3b546c781331d152c465888239046a379a588cde3046e3a4a48bcb11021a253243cc879020e042c48b4879912e043443c4ddd8c12182c56c4cbd997a39e26edcddb1cfe0fd46ee4ddb87f60fbc6ed438387de0e0a0e4c02b0392060c1cb4f9988423e642a2802b01393ca60728f288d8303043605139809a0472203c3ef080d41a62e9906890ef22240868876a247108404e50ed8ba60a7c834c2e71a6d1a6677e8f21040e36da332c1c103cd18e644589cf034e243207ec0fd02a5) (q (ReplayFast.packedGroup 6 0xb4c5aa478d8c4e16522a8cb5509d22d3a074c4951a6102e6074900b01710a46812916a817303a42f380b905221544197861f055e0cbc2f385d70c1a472c21f896f1fd241ec17182cd05b9157e8a282e288a3351c74a4291817203a42f3878d0522175c8238b5f0abe179c30685830c3e40046a182c508a11e360748b5f05221e342afc55f152a267c57b82a92431157e2af8aa48f1b160c6f4861f1a860b1491284f68abf276451d8b610f1a2d8a228d0f70a990a4630680b90aea484c5af8d4b154a0a445998b6113b222fc0ed856d0a063532148ccdb251625441488904889b0c9c18585ef1ac2157c83040e981d202e42eb860d089a0c2c1938451110e17bc6b090611856157e17f8ca488a31144074444d96be11345af80e920c2114421687c312a62a9451d855f16c6140c0ee82f50a351f0e830858b0b120cac05c85d70c1a138c18987611df21de449381e719361f0a228c32b1ac215d46838c3d0f0d03a607484511185221e909800a896b11345a08b3485b3140c2ee82d888a303a446084510ada22ea228cd93110d03a60748af5034e05740d7911909463b520b5c16b096903a60748cdb017218349098b5f001611445b2465784323d4a228c60d2426446451d8aa508a21d7432b4451a01e34d2074c9530c1a02e4909845101d2356451e4451a23202e45af860d24264a2c324875d16ca3e2c2284d598ae22cd26a6c107237d34a6396865d1ea533d610c87bc99b7254c26e8b32997f0aa490d4b519f1e2d421fdcd711aea0fbc1fd8d72968b2d142964b519876407a5a1c30f055e0cbc90f91ca94730dbc23a49a983ba26a24ebc5bd07bd25561938dab0616249a36bc327168a467a34dc5df218902e605c8b42895f036405342ed9a52147205cc69b236e1b5c34d80b914721b5c9458b51166a25542188b4119e902e634d85d305da02e434d8b5f0dae4a2c22684af0862463c8d989d68003000480247ed80021fb2643c0012195150600085408a7f000429f427d800209f22bec0010af931ce0008e2a959300045644c6180023a22620c00124390d3e000834e987b00047484c37800235e2262c00109892ed60008de296df00049214b6d800230f23d7c0010f5d2dae00091e496d3000461b4b5d800247825adc0012201249e0008926856b000415a4b578002474a5a9c0011ab12d360008cda9697000465f44ef800213ba3bcc0010ef12d260008fea968f00047d940bf800202fa016c00100592cbe0008f868d37478c36b8b5f168e2cbc2b6837f0d352d1e2188b330dae478c945918e968b468c2ac4b418ad22daa596c56f16592cfe8788d18867f069c19f4b3b86fe22ea257cb2f16a612bc5a64b2d83ba388a553c49d074d28e65a7843116c6159c51c42eda4060bb251cc69f251646dc677445188a228e232bc657169d0bb61768b42954331cc05342ed85da2d7c55091e30d3e113434dd28b19de16844278b64889b15b42b38b3885db2d7c17686d723c61a7c22642ed85da2d7c270860d0aea0c54316839123c6126c34f8d4c889b28ec2b7928b0c8a33bc643869b03ba113232ac1a7020e1952550c4db12a52a7e1ed9172886b125421a4a379f5e34a482f471589a610cc08587151241157e9028b60850308c414182810ab103a62b780e885db0bb45988a9d165a2cd459c89d70ace134c2af478da0be07641478ea70e6d157e94586451fda3eba176c2ed0f1a2d045a28b490abe38241ee84d5154225923c6c2ed0f1a28dc89a8b5a946f0dfc2b6928c923303640c5478d96ae10cc3c68de909ce3e8c5b5478d96ae10cc26c8b6916d6141c3c68e0912c91e361ee856925162462176c2ed165a2cc42698b3516762ce42b3928f1ec9157e21c8b3e85db4a2c1768b5716822d742b684d90c8a1c3c8b28b4c85db1e3426a82ed0ada157c5a48b4b07ba14146308219146e2a7c2ba8d4b168d157e1bf856d226a2dbc5da855e954315e48b94a9fa51640aa176c4d50f1a4a2c5a28b6d08662dac2b483dd08aa3e8c2738de916d2177428382ed18811e365538aab15462a7c1bf856d1542157a257c3dd09aa0dfc2198e0109061e34388870b0cde3fe46659209095d4a3e2ef8b2e81a7034c829513586fe13644ac4435886a44d27b2d28b1eca213a946d1b70abd3d962438b2e9d8f3dac7b284ad1d8d4a2e3038b6295432a842438a9e9b77128c63c46ab83fe1aaa07cc0f920f535c66dd8d70a03316742d39018a51315b47934d31821634c268fc5691a3d4a1e24a9108a50b18248624c6f89be31ba941cecf1b2e081c7684f6d861e3db2940c577097d49fe18a825aa4fb15a48624f278c123c9a93dc5031c8101462b6850300a1369e1058da685eb1cb439b90910d021a1c17a43e5887e0f92738c76f01ee44da030ce711b9601847b74e8385024922738ce831ce2370a8c3cceb20e544b68c382bb0b5216bc896447589c611d2622c5bf0b82126462250058bae03d42339004a4f314340de85288aa70fc42a95277981e086456f5275930625e42748992a2ab38bc0b28ed69d4f1a045084e0b846a382a74dcf691ee20ecc7be4df58102021c6fa4deb861a0c023f6cf8708e504ce09c81328a83183c2e8853f888e111401640419a8e3a6c7538dea800f01047d680b119c2001c0de85410a7e1fb22a0c54100823eb4058927519c13a9e1fd8ea68a83) (ReplayFast.packedGroup 6 0x398472f4a878db637da149c2930605294e5298a86973f2e7c5d08cad09ba265a7b1c4d9158105a60d381689e3b069c48e4d6b8ada18621fbd1a707ed2a1e5d28571150d2c467788b8c87f713648c74041878a0fec095804082a72c440958d6a8037054c00d8d7e9db336e476c81351ce93b9e66b85928b1f163c2cb4b3b98763b9a45ec8bd1676230277ad22915e13b967d384fc9d37183c81943bf802e00ac047854121190ed674d83b51ece0ee47b143b5877e0ed47b74e77a10a096a6edc7d504321fea6e5c4c9075e189c8ce48658c0a45ba411c82310c936fe5fb8c189b5f123c5c146f58dea0ef265ec4ad1b8d210676f83bb1db9054e0a9813510810f166ed8cbd1ced0f0e6d783c507860efc6e543c59b7e0f147b34daf9ed23df41e08dcc8037006c6c44185a13606126d3c5730a1a133a149c5bd052536966d2911886a736641a94da5892e419a6cfc29b068208ac9364d9d9b3a36bc6cf82091de9367678e8da71dc9366605881ac9abf09246af45579b3a36942ab8d988aa315445b3506791e612345f44b519b6e3d541dd8f4c960b1cac66b896485bf0a1416f46a38d46084a4a7c60f09c2419a4a4c44316a1250e9048b969177253c45d8b0509ba250c8888948a52b4a5494bc4d509ba260a94ac95b1663135c5c54b0b966244445c74b0596162bfc48dcaf322222c1248ac91509ba135448d4915922a135c5234ab7956e137449a41678c2e12dc1478166a52710fc921835f099932c665884c516dd40d610590349b6336c447a524d897a49348575291978613645cc45198bee1d743af872f0a314a3e2d5845c9cb7023404482609a5b15ac6d947bd8aea34b2006c3dd00191cee39d84ef1cb602fa137c57d23c9003663a8ccb0f7a09bc00642f98b860a0c17c8558943715a450d528d8f162072925c5690d51491e26c8a48a48710fc92582d2a44b002c560521f8ad615a444a52158ad244f20b3c16703ae091a4a0c107057e082c09e48b180f615fc6b4921490f721ec4a088b0a43b044c0888b6c852b082c14a520d814202fa8d5c60d24253cc61ce8f30a2e315a448a516d996e2892741c98b22e22c7223ec5e308f907262dd916c837b06f40e446ab8a221aaa61ac029186937d60418df485f30be4741487589b621d217fc2fd05fd30b63038c2ca06b014c81a49278626249a207c059081d466e26e919a80b7010c02d4ce78622491a13cc27919cd3a6614591aa839300540e4406f840e01ba390c4d50e4101768e6805c96d713649064853a39a2daa08fce9907ce047c42948c59bba10046d9404d8db601341cb437b86f60de4462494b960e13744a5494f929e1374585521b86de359a8dfcaef1b6524de24f8f568213182c2ce85a70c0e24dc5628109115d46e64c784dd1731459626c91c69d133a244f54985930a13748df4bb987162df2443c611110d06de20981b696f346a460749c78c16181c4e3495f92be2de426a8bb8a23f2b0c26c8ab692db45944b64bf7a23e2fda753cb5320e125b6753896ca2df181c60e4fe58ae617547f2493fa372136c26c893ea2cb136c26c895c8347105c0d14bcb959a123c4554a5f874a13da52dca5f14b615ac5e54ed5a2ca45ba487ced5121d115609f8454973f265426e8b9e951315c42b48a88a41313545fb4feb9fd6096a8f2cf470089478674c8c78947f478451a8569147d47862b585711671474e4ab84dd1679094e1298598a38b49e40f24985930a13544ae51bf89ae2e328b2c4db22c946de27b8d60a00b17542919004a347182c3038a2494af136426a8a568e63448c398852ea26f33ac89b4fe183a22b2a71dc5ef1c750d762848fe106ba436a8cfc5730b2631562c48333241602fa518cc55149215a451843338666162c7cf4d75871235d28bdc2af195945be4ed84dd1211459626c8906959315dc5645137840609e412d4c3f83ae30fa6bac509071e35d289ad0751a7505e61018b2902f108062f885870402152a880c3cd000e3f82878c5691c45432e8bd896aa0eb448c2c95045931a069c4775025931a13745cb500588c61742800d16b003d3fae37d825e9ecb17347b24fb3871e2db20e0c5cd03813e2e2fc81ab0a553d962df8f64838307042944f6585be3d9416e4f8784f20b327b2d27905092e866458b9f14962e842bd8507195a157410c8ab69df322044658097113d1cf62b483dd0e792b7656e8f6c9ddb14fc1d74ed589ba278a0f4c02b002e07a2670cceb19c2096a753c4dd16f1230e30588c281d303a45df485385a6106c74c46b18d62214a74cc43f09be3efc07884cc9d2b0a8c2cd4e91985632940a88601226d3a2626c89e09c5b0c4474c4e09855e0c8c7044e2ba0ea2782704cc2b194a45147164de3835a1e1a6eccb490b3536ae2eb860f087e17426bcc14108a935d62eb8b2f16dd35ce3ff8b469ae30ccc05f46538ca60f526acc6290b290cb619680be9a9b18842cd4d47883e13f269ac56d15bd34c62a6854b083e3bb2023c25b008e097a683cdd908e133366458648994f45bc5f54c3d8b7a3332489c43f122503a647680e915bd2b7656e904496833584211906089d715c42754b35a156329c0e94af78b7a0b8a574c32f1ed928f60ff81269227175c30791c4920b18143038c249187181c57448bb927a137457944959226137451a4109892a04223e1c13f0282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc8c389a680c746d414b85d500c604243a7833304060754243834d072608aa243c60b0c0e2b121c9c3930bbe17dc3ae90cb1d4a43745bb439396ea15a45d9434d8baa018c084874f0666080c0ea834d0456182c30392511ed10d368f68297942a175403181090e9e0ccc10181d5052e121c1c9822b0537182c3038ace852f175403181090e9e0ccc10181d505360a5c2ef85f50eba1c3440b8db30c16181c92842979d1e0a5a14dc5d500c604243a78333040607542bb829b0bf61d743ad870d069a177c2188fdd06de133c280800e83ab17bc157830d065e3a8c8c08c390976157a084d1b50212075489e91ed0727471c243856917cd042689d91b5072647b408444a58ad22dda1c9d13b0bee46d4084834d0eba1c348fd8fdc869b0d342b48b82869b44244be4347962a15a457f43458862003a14dc2971d4249442b49254852f442449740638be646d424f813300c634ec149c1190c0e220c64c40638c2e290c1498063221221f2149c5690ae2018c451422ba18a177c2ee897b21362ec208bd13b23f221948624109909e3704303868b2212268201cc0bd066900768ff801d177200e2077c5cb243a360201ccbdb02120c4c00e8117064600e41a083450ea20c4c2b9920b16fa1d3c35d876916a603bc7d841178072042418985730306482c5be874f0526002c0bc85cd0b7e1da41a582e319da3ec201cc10902ba17cc24f8133066e15cc9058b7d0e9e05e47a18f251e2a1da401c8e3e821300745dc810919220d0419183290ae642dc14f8d1b0455042600e8bb90212043e2f98132821346d408b8509213e36142b2810f021236ca08bc117168217bc2b9818324161d3c19985cd02f2085c1714117a36a17542b98183216e1d3c14985cd1b2a045c6cf834c852715cc0c1874f02f23caa115c1190d6e21e4739401d892e007208fd1e118f232541af811e813f2624517401d8be600741899119013e0a7c00e822b013e002c2f7832b062615cc8ff874f054605e414d8b7d03060d2c3b48eeb0b9a3ec4171422b803a17cc022401da3fe027c14f801c835b0abc1858323194a1804149401d803a027c2ea8573054601ec0d6860d065617bc5a08b7d030609e41c785cd0a1a3cac1718d9f06961d2c7e6878d08d219a43cb4117822e46fa0d6c09f003a06b42f981cd89463d5a08bd18b0bb6045a0d6c5730baa0d041a383e313123024001862d09a206b40e685db1edd073608b884e835b15cc1578ca5039a367a08bd0110455007604f829f16fa17cc04f91f7052e0a6c252811706de0e4c15181ab035a12bc00e429b86564184594858e852f3f6c8fb811706de0e4c04f85f3035612941a58341095e0a6c10184f3003b46d400e879f0ede35f489d85f50eba403c1158dc111e908ae1158296803b2bbc8da8d3b003a248c50d8c3f2315163e795818289e738ec2e681828727027c6528cd523ee369a04fd1ff013d0bc68428c6e839f0ac40e7410f8be20abc1918ca5185618047388eb6813f17cc087916d013e0bc21a8d26709f90bc608785d50be615cc1c9834d05e235845a0835109ed0bc62b985d5069a13cc1c9810f0be62a841a882f089e710b42cb435189464782178c4a322761cfc178434d86160c8c6158351089a36647e3858e85e32bbc48a90c5052f248c50d8d331ecd08ae50d856b0ae248f44f2410f97b6043c00585f3094a15cc3a78045045e0ccc19582031f522ed403d82f0821f043c04fc5770622096c1318bdd0646027c2df917d24621e1a087c5f3021e08ac24d874f052e0ccc19585ef0406455c8ef422b86160c8c1a6410f821e0abc1858323194a30ac80c85bd05c616fc27991f71cbe08aa5eec74f19ce366411846bb9eca14a214bc74f045e15cc14b410f8ae617cc25283370e9e08bc0878d550a550a5e19b8aa1021f046439f88791bc2398c7358e6f0372099406282970d7642046e4810e813f3294113857717ba0c2c6f98323055e175489b855f0f56027c6f1516f83560382453c92b020e229a4e5c32b069f17bc1a7401d9daa17ec4e5875d0e1a00728b6c31322313646271917d243a364288cc4e317724792870c60724f942de905877316f9248e8b88922a137043489950858912047a4e5d13d1b66182c4e550678ebe3c9c3ae90dd13052cc69008b310c9140ce3158262a0574a2c66d8db2803b185c8158fdd003a242a815c9ad0ae2276a2afc55f1f6d406667591ee9543029c91b8aa09edf462c6d94f67a43e228a65bc56d0ade26aa527c5db0c0a42f4862875d136a293c2b689aa943745b465b8a1a936b26d42b889e29c0f42dc55a4dd780c20f5405c4d3b9a7636ca694c08d015a02d405b8e071f5a34a26ced00518dd0bc60448d9d05e1360e0468d288f572db42a047978f2e1eaa178c73f05e134a60448d289a7740ac6c14d29993632ac1784ce59ece29f22a4c5830a91297e24f8d3a8483090487091ea92d334a4850473b8aea1cea2a4c5ed1bae297c2a444f1a34e13c24b3c60d19ca0a02219c43312ce10e44b449779ede21fa219c433086225da028c37f00a13dbe24789789ed3182c303901915893d9e44e848f14cd3bee4fc848f11153aae7548a089d4f2db4753478d96d22d243c64e5f9b320d426fbcbe7091e23c26e6cefb0e012bb6305860715d907be21681ef0ab11b067708dcd1d5638fc09786c09743) (ReplayFast.packedGroup 6 0x1a2e2c4895487ef042c59f42f98a2a0fda0e5c1cb05f119ae26f92928ccf137c92141cf8a22073a2d1cc450bf903f682780fc889b181c39e429188360a420b5c4d702d5068e13a81a2885b16244934405865638ea1fec44d18550ac61588c60870b2ba48ea405b870a016a17fc0111a5106a67548db2813302640d4831316820ccc39d8063013206a45a0906112aa0cac21683fd211a0bfc4938ddd191620746c987a903ba1b5217fc06305fd0ff618984e1124e1e2c69e42ffa0a229dc5ca8bf5181e49dc68b41a9835202646ca832b16820ccc3bc8786835306a40318c8b1b26392c4d941a98132018c0d492051406412464588c3218a18642d185dd0d0e44a454041a99ac241842f785f30616329461582ff0bae19ac08c8e35093e325a0c2c4390e41050e2418a388133026450580631826364c8ad925681d32c3c3ae875b06de001204cc14307fa15d414f8099242642cc2028003063242d43654099835203a485e875d0e5e18140c2809904572ad475789e08133136404c41a981d20ff40a18575217a1d742ed86050456221c200872f030a026446490bf171506165e1866713d503a61fe814300c603a40c28a0281d306a403185db01d106a60a183fd0aea018c11588870bb62efc5fa90bf11d9050e85e875d04760ff403181431b2a08543a881a90d1642cc39f856d0d9e3abc45390fc8d171a2c35b41a9835242cc4c590bd0eba08ec8078adf215e239c083877a8ea3089419187871f8e1de239fd13d1b2638aa367c9bd120e45844ef46b7a17a1d7480786b70d9e270c759890c8d9f3abc55a46b7955e3abc4ed468b8ada364c76a913c835325b471a90d5115a24d49438ac2830b0a7c0a18d952426221c0e281b5030a06a21fec06307fa1a2c5298e4b1b2626ea345c3fd0d6e090c4d980630d16090c85e875d0e5e3abc0ed90a1110e2892345c68b1916364a35bc3fd00c6090c36790d31b26018c2b68a5b177622521fec0631826018c85e875d201e0ff453b873f0f1a42f43ae900f0ea21ada39fca770be242f43ae900f0bb6181464590c5121e261491e8e91156d0ff60318a7707fa018c39f90bd0eba403c3c6ca03247a221c56f43fd80c629dc85e875b1f1a1d743a0900f0bb618141fe90c5121e44a491e82a7156e0c2c5cf43fd8aaa15c41fe895d03ae0afc70881071df11cfe85e875d201e018c35b873f0ea31d4489e895f239e48f488f47518c2e296c2b88bbb11951cfe85e875d201e176c302896d218a296c2b8895d03ae44ba367c5550c0a42f43ae86b7048626ac4d686bb89b2192235bc9e313da136452746b386fe1482345ce2b149d08ae0a785b90456139c2dd8cc9063202ea2cbd0d3089d163e71a81dd10f1155665b89b489e7434c76a43fd895e23fc053439383b607744db422b86263a6a0e6c315129d045e307878b087e2dba031d1ff003b018c00e81cd022e0c54115838b23923642115c5f3026600742f982e7126d045e0e68bb916fa045c2f781cd071a0dbc031801d03061d3c2e585cd072608ac24183fd030e32421fec57318620ccc05f8c9101ba1c02115c00b04550e4e2ea8c3509c2391c3d54117839a0e3403181830e9e17342df83930802045a1c9c5d5186a13841fe87aa869b0e241c7878b16b630d45b68daa852f3f2464341cd892e17cc00e82e7039908ae2fd880f118907561578af70605018e031829703aa018c00e85f3177208ac251843f09be31e408f8c951a0e0e4c08a41d580c6075414bcbb9092d07562fd87650d0a1d74807856503aa17bc3068063003a17542f98bb90666128c14b8b9923f20b9c084811f1c863d3c2aa8f2d249208c4675850d1cb10d1e7e48b6884570d1c2fd822b0eb90d1e2fd9067035e17cc8dc924f1b660b9c66e42978ad230542ee924f131e2c8447891591282281a0eac0631772125c0ea913b207a2e748708c1c83ab44ec2fa87670d261d8c336875d0476403c0318bb9003a1a2c14b81d50d6e0d1a0ead13d03aa13448548e070d9e0db214bc68b0a1a16fc2e68297227617d43ad871700c62ee42b985f3061a44dc2c7859703aa157c2798319069a1acc664857b1b7d163e14b830d1ada1a2c285850d0b9a44ec2fa8063071e00b42c786ba8d170a5c00e913b0bea1d743b386930ec619b411d900f00c62ee42b984cf21460e2434586bb068e44f40ea84d12152381c92186cf827e12f21a3cb99068e2ad4926895a8d77018c1c485f50eb61c5c3b1866d177215cc1578d6d061a39dc113802d07264a541a68b8318962c2a345c01d227617d43b1866d00c62ee434586b7227a40ac8dc902509ba44444bc46b78ece1a4c3ae823b201e15a435b8ae3249a263a35bc56916411a2e2b984cf00c60e2414b90a3227617d41578d6d061a39dc113802d0b1f0e4c0ea84f38c2e15a45fc8c4b17cd0e4e26f858e869b0d3459c43478ad2246c1a34297803a44ec2fa87630cda018c5dc85f3052e13cc0c1839323f207542cbc4a319290e4e2fa875b0e2e1d8c336875d04760e3c5b68393227a0754268836d0b1e04fc25e8e0687270e4c26f836d0b1e04fc3678a1a872728fc2cb83930699165e54485690ae229a48f48a728b1f054494944f38f161e6c3e2913c872715ac522911114990d365d38b9123d22e1214bd13b146244f445d894a84572cc44ad41d5a52a3702084c5ef061a)) (q (ReplayFast.packedGroup 6 0x18c16d42ef9b26270a016c53f245e00b2175c2a90636134430a86170bc215ec2838cdf05de1dfc11d8755097a10bc17546cf8d9e2c0a484cf6315691cf639e91b509a20e64307840080d704d403548899212041c44449859cca35fc1038e66890b121483749819faa14fa4bec60b0c321a245d181d11f4a095c1458215124d02be35c80af03a208ec12d86df201925ee0d2818892e3138c45691e4857b0af462886c70a3e256633b928e92ab15c4322494f86662d0414081ef037e1e1c3bc8d949297002c3c3866182ee1982120c31b048122164d68c851109250651f90c28deb1bd41e1493793ce075c528493586821662493c57524fd2486306890a82a7054c407c80f17411d3600a874c923f129c27c484187e238ba3a8cc210ea11ec6251805f093d1d4650781d715091cee0e880628dc308547cb46d98c32247c86245c7a01e1c342e3411f89b6047a326c56b0dc118ee0e880988b8f0aec2d789208b2f0a3c0a345198eba074469244fb855e40640ea44758ae60c3470685eb02f20752237c5f10baa18446ba82af0ea5051e0eb8a11028e48f2233c32f0ab1114e34986870d124932220cb7315f20c6c555440783c6078401643ed89f6007a1a1c0e506850d664208d9685bb432c4c842958ae6164c7c4841d232241c2143c9d513920c6c50b426587de101c1ac864c846b0a1c16682c30a8507fe0c7818b01e21ec20b0c99f02c2075c51641c5a08a2c7a0a1d1011ab9016e2f8805a809f013c024863a80b7016c03c8143038a0dbc11a860f03fd08d62fd875d0e5e359c4938519044315b45cc41ff8bae01e42ba83ec838b01e418a857500b6138c2eb925b08e5050e8d5848308ea0dbc6538ddf1bed01e67c28078814b14640a18db280f31454645816e80b7016c18a83130be60b9c28a81e720a23bf202dc1110226175c28a85f3014a119c13281ff05ce016c8188dff03d646542988efd00f207240e240799eb63d442098f2f202e06e4725822080b717cc28a80a508ce07fc17385d702260444132836f0206138c2c38d391bfe1d8474581eb00b63bf47978f391b6e08d40dc80cb0416435c36c405b82263eb403c80ad00b507fe08982950b0e161449a40a589c614542f980a508de171c0ff80992426079a0ffc4e308de11042e381130bae0b9c3a881ff11b62d72052c515014a0a5416e84e311b50b7608980a508ca40c408885d719620a9c2418103202617ea14ac453013102962eb81130222119413285150be6161c2c28935014909963088df30b2d029617385830b0a161c23284e30bae145449b802b0b3e08c405292350e7642c42c1851505ba17243b08f2f1dfa3ce47a4899f224208d418d8a20814b044c27185d71f5a02943b091d9076236dc7a58f2f1dfa3ce401a8265046a0a5249bc46509c6236c08985d718822dbc19a9260926b026467f81e7241a38b2497c1db1351249e8699226924741d41ea43a98752164a43ac37f10e9113626a844c9237075c75642ed85da3eba488c1d117450bee17d8cb4921f32bc7dc490b8ca21cc2483cf011e76082c6dc4241851e090246ac709031d23160aa84029183254c0d38af4917b1ea41d546af8d5e4332395c72b19ae14ba159c2b31fdd21c684382be8fdb2cbc3f683d108e11d462e08750902302dc012809d011a21c441d88111e6222ee6ed8872915f023480b8872915b0e2c0778526914f0a145948ffa914733ac14283008693172c8518b2e813f15cc2ea83490c1e027a390c5070e411e3e2838c2c8f0717c43c745b58bc616d43c19110912b10fc30785d71c0641fa43ec5b7205e149a432cfb301dd213e0d38978907b080c657914282133fc4084481d81722bea407cde11cc208f473447ab83ba076c44247a9891248e23cfc0f91fd241ea3cdcf9107d51e5e31483548f1b2d048db477b8c16181c45747518b96173c72c405189b2014217ac1dd05e91cfe3bc825e8b6310c42f285b08e7b491c52c45a18bde16822cbc2af19610b6e2cb8e88838b49a40e282da8d9f136458645a1865e41ca12cc08d04b1167e015911a831342bc0c480ae89e7079c04c40e981d217da22ec1db122111564b8816e88a7310c0f342f585ea4282006c453001a018c82484550bbe43143038c0e88ab018c0068be288a7018c0068b78830b13a40c2437386fe1172006c1df001a0dcc6c98e2b1b26146435b836f020631bc90090c50bbe27721b9c00d0ace2e620efc00d236a2e64303856712b236cc6c986b708a6276a0d4c0b91679047e08682bf0a2e2fc2082c0971aad00362b6800d09ba364c486400d820a047c006856d0a320dbc35b810318de15b47258d93065e0abc8f981a9218a3edc2d085df120611544fd41a994ce29b42ef9284820b46d42b68d930a320dfc4f886070351003608f800d09e6392c26e891d0bae134461c400d823e167c2b6913d05d2392c0b786b70a32077c081836f06e631bc60490c50eda177c32e8981107a2fcc5f081050019167e2b6913d1b2614641bf89f4823f167c39e8e07252e46e408f84830bf637243ae81030e5e1b3a39ec59f0ada364c35b851902060dbc6378ddd218a16842ef89fb137e242c6bc89f68b3f46d42b68d930a320dfc24381a88a3314642cf859d1a051b5604b83dd1c711b3e90d8c6e8d97232c46a837711810dee1bd88bc8d6f44cc2ce85a92149) (ReplayFast.packedGroup 6 0x5645728e4b143e040c05283f3020e24cc8d58ae7227a15b455a40a598f22ad4569856d0c1205bc05281a183a200320acc5eb0bf9039664285a9191d034e0ac8ab48093270c3518ae503ea1244552820915c217742fa875b0e2e1d8c33186a50eba1c3402482db067e1fac3f78acd102e0e742428fdf19820dc41be80e50342083410783c90426099c0f9840b01a5083607287eb0fde01a41a1867b0c820aac836420983ea1a8c572849100920cfc1778ec31cfa01141b786ad1265012610481d1041a0bbc2b981f5062a1d3c2958c0b009248fa104c1f5067e24cc08682ef154a08241e388ab13863e2c41443c785de15dc106cbd3143d082608c81f585de1a8c572873b154a270c3518ae5091626d457085dd0bea1d8c3528209042601a4033820d03ea1d6c38b875d201e0ae415f85ad0b5e17743f78acd073a402424091c2841314ec3518ae5154a270c24589b515c217742fa87630cda1d7480789b7057216b42d4820912661a8c5728aa5091626d457085dd0bea1d8c3318ab5159a1aa41ce83c907f20f1a4dbd1ab0d460114177453b8d462b9455289c3091626d457085dd0bea1d7480782ef143e0afc4dd828f152e22ac08391f11265082610489b70a7526ee2ee85f50eba403c50f91290b5e16b415f875b0e2e1d8c33686a50fde083410981f500d2019c566839d201214dc240c481082e068479449b58d462b9424585fb0eba403c3518ae505de142403181d10be226d415c82a71b56433c7618ae7156a485457149b58d460bbc76180448d4726ac177448b85de122c4d58ae489172a942458acc8cff1d748bc90948a43076c14791b10d450bbe1778ae5154a2b7c55a83790ada270c0ed85210e6e19fc4da49b7873a2b324dac8ab201601a454b821305160a3c6da8a1e86af042c1ab42ef956a2b7c2b682ee93572b342b988ab136a427c0e889ad0b4626ac3c149b591562b344da85a3067e0b6c64285a915c635bc55a49b595c222ac4e18acd0ae62a947c58ee71fcd26b619f82db07ed26ae2d18aa50ae6317c4e181e30fe217ac5ad88ab0bf23fcc03489ab0c1e07348428d9c93572ad462f8ae315a60fac1ee8dc6935346f456f42df85ce0b7a28bcedd1db60edc6cb4347a3020d1c2ac44678ae622b21f9c3f311da1e4c2b988ad11ba177c24185f50eba21fc47890dd11910fce46e85df090617d43ae872f11e242840e883f311de016c00643f391e223742ef84830bea1d7439790a11ace145c3a0860708ce23241f98db288cf311c66588f50af217bc23382d9115520ce2f3832f055e20cc7fd8c3d05c520ce4b7832f055e20cc07d8e3a934309442ca499f861a45ea439c4530c3121b64368798909b3a3429448499c2238541038d76904315ac89e455f855e157a120c21904811936283864c8f4f212441087f509aa2e8a36ac7d50f4e21cc41286d5109926262f0904a92d7142c267494f8eee060a491cc2700c524260df827e8f571d4467846cf8f561b3a16ac2d52285234e0a78ea2905702cc05b8b468eab02cc05e80b71ae50da601e81fe86130cbc1578308824b3244092857320e2483c1b489228a47172c2918472894b3a9460d433f867e129456088d312122c343aa8a5905b619544b591ed12f90cfe2528ac112122c3418d8bc7067e1f02252c75514b2253c5df87c11056129418c8474894b253c5df87c110561d5452c8475065e2f0c4158bc1178e178430282db0af61294814482b8eaa29641578611129e2efc2bb882b1702357484f83611312101c12480ff060d253e4a787c10d6a27ac0ed87c10eaa296416d8bc70c0a15d44698b770ada2e8c30c8ac10d0e0c3415c82bf178616bc083896b054a2edc8dd8fa293131d546da8a58929f43fc3e04935865e0752484d00b0f832f0c3038bc505b647b43e047878af230b229fc53f21791cfe14f857506220cac5a085ef06661e1c4a7873e8a7f1d74807853e8f8343142ef8bae8eab0974586900b0f822f1c16d8bc50eaa44f23e0cbc313d6075c3e082a9028e48641458bbf0ae63b0c5e08507216a19323e0c25d161a20ac560830b064e187c4e585ef09f50cfe35a920284bb2f0c3e08233244a25ac2b5860705b627ac14788d304ba0cfa3e0c59713d51ad66a18bc30d6a2f042c18da30c3e296449a8b0d065e27ac2cb8ac08d6b1f045df857318622ddc41586b514b222362778c908f83402c5868bc30ace1f045608cb313d51f0619b85150a62179c4698d430ba61834415832f1686156427d8119035e1e7c5b4801b01ba1c1235ac5eb13d62f0c11987c11782141c5de857911a62f0c119900b161a0a3c0eb864d244a25ac08c81af012e041c69f86b50e6637823e0cff30ae647fc73e8509071a0f2c8e2854e8eab15c45bb473d99461cdc34382b90b523c3a367c89f03ae223231dca091646306c53e859715c909b64dc8a1313921d44939420b833609b20e3ccab038e3d146e8820b1e31185617e926881370fc4063809a884f1a0c09e409b884e026a227c24d1151100664f8c9d0c590b6e16d84010d9e3a2411991b500164a442cb890888031854200860f05b646d42688fe51c96113a30ad00b17a914fe31d90aa85b746d439e8bd508020b6c5748f6d0f820c6466484e7189239e461942db92121cf429f82db0eb914fe5ea85f70bf6177c8b28bae85b7403c5ea90ab03a2))) (q (q (ReplayFast.packedGroup 6 0x1efc3ec8083010a05f20c0c23b189905f688a81d70f5905de92087ba81af015c2f3817723b605f406b90ef051207bc03f80bf0106021440c8ebd0ef2035406c82c7058a1b2206bc17d02ee015c04180850302206410f836b1d7a06d46c581e91d62035c84b8c3683d302140418ebf1ff620648ed860d0ba6162c4758ebb0672166c2b9861f059a1eb41f381e90dd1087e0be805702ee06048ed85e70c1a13dc270836d06d6174c04180850ba20b0475e41818bce07ba0bec5e700ae07bc0bb817d0986476c2f3860d0ba6020404290ef1c2e0b04860417780ae179c0418087010a05dc0f78ec082ef015c0bb817d8c1a174c0bf8181112218b20bbc5e7010e020404281ef1c39015e02b81770102021c71c417782ee0d4c0be80bd23b6107419a824f046105f60be817706a6015c2e98081010a0a9463188190462087c2f390ef05f6474210fc081010a407470c80850102206481c8de51c423f3c70d847b043d08c602b88190102021463183530ba608c417d85eb0f3508c60408057010a38940be89651c4208c470c42a582fa05dc1a9914b12ca1c1c127c53b02fa259402b8083010237e46fe8df1046318cc434417d86a605dc02b911d1f6a174c043808118da37d480f8cb51f1e009c2e884f70102021c0428e1d017a108c20f8f23049e21620bbc17702fa0d4c84680570102378418a8fa7031e138c19f810b0f2105de02b817d06a60c540bb8fa7031e13440418087010a206c421854910bd05de02b8081010e37d40428e1d05fa38c4308831500fe43ac27781771c52381419c880682fb184402b823102fa37d2127c7710406384a118c61106a6015c18a823107d605f40c584e322b905f60be839884633e9c846421f900220fc18d87e280af08c410f805709c20e6202bc37d054a08c410f8083010e02142ad8057097e093c8ee8ec080af0b6c04180850aba015c40a89c10fcd015e04180870c12015c3be455d8106021440989c10fbd015e39286890cf2313402b87da8ab721541be82a5046238342f38083010e02148ee82811d810df611882a501420c5403f8083010e0214469857523ba3b041258bb4854b08c415285750106021c042837d1d82092c2cd42a5862a15d41528231043e484c04180870ab61ff442888310efa1c943448c4c8ab70c542ba82a50462087c9098083010e0214403884300920cfc3698c688a9315a486f4231830208c41cc453ba2be407a118c21f18ca183c308853b0c2a08c400180bd211914ee10f9037010e02146548d1d0d42408c6904533a09e087a288d00b10c512ce2b4882686a713843078398864b0c946cc903a86530ca41a943f19ef238fc1f88f7c892f17e4075448f8a121522245c2130fd2018c0e890c50bba1e9a242c213221a1fd43fd87f90fba177493e44818c323eec34382a9057e27240eb8a2688e304643c48e7286ab1e541aa44678ed6341c8b18470857b13640ed856d06fe0af21e1c3bd205e0f0a21ec013002e0f9c7df43478f523f0a13ecb4b04f90bd630386d884432de48d48220824b37dc30382f5021e10f43a4806303a21b6424b838b00c615947ff812485eb37dc2b38607021e10f417a834723562364653434785ea17cc0058ce5197e2f2a17ac5670be6119c21e8977227a329c2f7848119ca0bd45e5832f221a0d1a240c29717960aa490c81db1df50a5e2f7830d065e269c8c082970ab1119e08785f31b4a120c64a838b0e92120c64a8c790cd603c41b781031bee359c39b86872456053c8578bca887b0b6c241843d18f23254081836f092e37dc1c590d70e9110f621e848f17b213546d7443d91ca1354464443ba15e012220bc43f18de1604266441388262272102cecf1da2081476942079e36081c6d644139e3a28aa205c06913fd0fe630c86eb07e71a1c82143c9821644b21e3d0ab00910df63088399003e138488e4373862a189c4ce437183b60afc72089590d8d0d0e7d28ba30c320a2c0e88689151e096a120c56b04810c7e0ed888a85ef159c46c42ef8e5e076c813427582162222133c1dd0ade2e8a12bc567140d00c609580308287050c84f40c7818e32ea10ec4d906e503ce079901a8437144451e4213a51a0b6a019c0332069045e2eb8116841f15ec549420d9bd60826124859a83eb0744724419b8a0e347a0cac4690721058e2b48d14828315cc4568044818b0e1c6ae4095865e0abc301876b1d45024e1ee856902821a4462c90af032a1b1435f86c70cde3fe484886711f2612cc473816d0b5610ec21e821b043a0254049855b082e414a01dc1dd0a0a15ac15482192156445490886c50d7e00ec0a2866f2122431c508855d0ac2095c062816307ea09d4209819b20f907568fa81d481a7195c3e9831e814b006c1638ed8809301240528ae513862b344d588ab135a076c56f40a583ea083456f8e4b0412287c3ae8da3201e2b9c2ed80a503a20ae42d680d2841b07d402482db067e3b0c73e8ae706de14cc56641f595c217742fb875d0e5e012419f81f503a22ad403189a883eb17dc3ae900f00920b6c15c85a9218a2ad42b48ae2814b012416d913d156a018c69a40498092056457280a503ea2b7c33f82099c96287c17b90bd15c2368c57341f580920564572902117722b840e885dd10e1029602487f1014a2b7c2338928814b01240ac8ae5014a434c4e140a58092) (ReplayFast.packedGroup 6 0x3bf41c58f570bfe142410081391d5622a49118f2f0e6607f471790590cb601b204bc0350be23e743558f55074614242a59189018e0f2c1e68096818f3d4428487c91e9618041f790171a822ea204bc5091a7217542ff83d9071a22bc5b78b5301f603d409688f2806b0a6401a850900c6086c0938f4d20e200260038db70a4a3d540048f51083a465a004c0cd081201641d8853107420d6c37686f120ee00248418fc1012e0abc15881c9059e022c7978f4904163b1204bc38b1a7214242ea85f11702038c5a98a870112129c71783e10aa6025c06340e39a72038c07d80ff01ea3a7c7628e73033204ac8324035874a0e8c7aa8125076214547ab83cb079e3d2c6db83e7006a03341328f508533142403183b10a2a17c47ad854b1f3a001c1d283a31b6e3d5420681251eae0f2c3e48f4b0c020f9c01a901707063d42144cb2b040504c609888f3024a3d5a141c1871b0508761bf81db0ada0af42d685af0a3e453c10e426f861a3d1c1378296840f187c6a082c5040d08fe47281a7162d02068e5862f01d20ec46a182c50102081e2f38de90b0634c2040c62f010203a44ff81db040e1cdc34383c6840f2f7c651820706f22e3a103c673194630120e1c2bf0c2e1b1432f918c81d32ff407481c301722fec2f385fd05b62fd45ec833f11ca26b410381dd00920a5c53641c396aa070c422824517f62ef42bc8bf90bfa0b6c247828311d2226c90f878f043208fa141c5fd0d6a17f416d8207047f08fc024424f9c1a15cc68d828305321652122c573186222320e1c5e717f503a607481c3048a08a40e1806303863b0c5ac85dd0baa074412783fd0445093e871824e848b03a40e1848f048a438c0318bdb049f15cc2ea860d0bde41844878b290eee1994202424581d2003494a81d117b6091442587c505e90916074906101d231540e1c16f038617bc1958333240a0914188829f0e7e157c2ba8ce0848b392c48a89b122ee29ca0e1c16f001a074494a8b8d1802485c0e1416fa0c21a2c04c81098e7e079a074c10916aa03a40b78ad51566123c6a48ad70bba377493e8ad882df03a40b781d100c62fd20b7d0ab0d0e1d9c48185f681d303a45598e4b03f628740e88da3001a2b5c8d5918506fe2afa074c60b1c962f7c0b781d1001a03a48d582db12064312118c1db139904260848231047f0cbc2b98c53186213da118cc8b08aa2fd2084c5f305ce0422111c5f70eba403c855893115b2437455940e994e6291c074869b14c903a62828a57120603a210fc00b07f9081e6888bd8838715a436c41818216171a0aaca551d3208e477940879b52370c29a8dd0810b13d45a4408389ea2d32040c32f239500ee02b803a80ff15ac325405790be01fc02b808118e901fe42f805700fe02063a1875f02d501fe02b81550302070c42c85f10c0e020c043808500fe21bc40f90bd0ad21d742b0823b217214042d58c691f261fcc42382af1b561aec416407f8be2021c04080850baa14248ff8201040e1844157807f0f363ccc2278e38840f021c0429055052a3cca03fc60f0ae614244268e7d23fe17542f8807f010e021415786db0a8240040df8f328387021c0428507221e12cc2b041818106021c04282070eba08ec3a0818110b2070c18c832f043e141c2b08569049d070e0c08859040e1d743a08f9f0af2217c043808505110606103875d0476187c1978ec305f5058e16191f482ab055402b90bd10d2015c0aa8807240a04946ea885882ab201c3ae818102aa1a54040808502c642cc0e187cd191608fc12241c38e821a54040808518ea0c920b1c74104761a3c0b18c7503860bcc11d8697044631343ed4223810e02042b68c708387020c04091cf0f4a202c417416380fe020c0438081010a0bec416880b0f4613840a788911bda316c2dc85bb199e330c20d822321d20cb4126829c82ab1d7416681630462021c0408ca518560c8c0e18d5f03ce416c2cf903b200231ac330815482c71d7485c87410672020c042884710d6207c7c985ab02c50ce61668741047631d410f91b10c2230ac3e8905b2426055217dcc4d0fe508c685c823b0106021c17d8c4d04610c9686387d085f708ec179cc4d0fbd0b3604c8056830306041918c2b0baa015c4a5822900c60a966528d5f064a22a20c0c18100910a262838562830306043ae424f85e61f6a118c77d0fcd087e62687f6840f015c0b5c1250bf5015e118805702d61f2a02bc21f03a2218c2f5828902d6015c2888085049e15cc8ff818316fa3fcc0d7850d24de1be413f8179040e222c31c81071ca1093e872821e847f075c3da41d3a006074a10fc21f051e1eca10fc2890102021411f85a92332206a0b5c0570f42087c4218511100e020c0438081106e10e40b581a70f21087e10f8869049e218c2e98049061a09bc61c428980ae1e82137cea309764602127c0570f423174083879084631444403421f90be087c1188c4d009108c610f8863010e0214368866f18ea443c42c823113561fca118c855010602142bb909f03a2445210fc85f061a181440d856910c6015c2998083010243ac26f87a119260cfa02bc05710c5035e61a826e80af144402b800b01ad07a62f584fa82fb042c19f4177a24e255206bc17d01ae015c0418085009205dc634831b04761b7c19d87b3051e1f2a0bbc083010a05dc3eb417d80ae)) (q (ReplayFast.packedGroup 6 0x18e476b42558b7e3fcc13290ff08d22df40f1825484cb168c272425581663eb42df8ff30a122f6c0d9850b0aee43fc1d4846900c2086e2a888bf11823b8a107c30d0b9a1a3428485bf0b9638345ed857707c60ebc0a885bd0afa43fc16f420b8a1209bc18685cd08561a342bb859505420cb20fec6070ad245020cfcbad0ad230a20c6c5e1041d05fe1f481b1006905ee2b48c1a82bb494c3b94147824a0b7425290f1173504b616d843308ae1c2c33b8f8d0eca05ac8a489a281af138418a80d6803b2c7c5f2801d05b60124688833e803b012400e885b025a091460c831b0caa26344be8b970ad23052096ca790082306418d8137140904468d58000803b00743638687201e1a143b386df02d6305c2f585a3140a3fcc5b08069090604b40889045131a044e083813c822305740888112825b29e40208c671831007685590af03a2040c083801d131a305c4a185eb069a31ba089c75d02d6305c3bf8be51356263460c81cd0636178c5fb86c282230c548e48244815315f487f804481370c3430884e521d501f661880bf16d2165413d8558808300042b9804121fe3804054811319220374020800121fe380408885730382324414585d51d8617bc306890b05b620cc03e848307aa0dbc04d894f0a0204b444588f10092051c1548897113216c4450412d8082000487f85d51d8617bc30685730382242c700811107aa0dbc419848301eb0b6c19f80490216468204dc001008243fc2ea8ec30bde18342b981c11216380405483d5071a0dbc753800105b6010470085ef022220cc3a785d50c1a3ee4217807d0906026c8fc8cee808303d40204113866602fc5da8b4102ad01062ea81110082002c1fe82e70b4101062f7800103de0104089919f0c76010600082db024a05ac3ae900f00c607447c180408227208c45d8f34822315cc93c8ec302f103d6000849e81533b0c2b980230042342c0bc852b03060f442e684050505026e000833e80fb16a414d8487190a1dea020c0f50c262b2a016c38912d5000664885ef0ae6317c0008fff07162ee4398920e800315cc62f8c3107ce00b4000804109be10fc2668c3b0946119a020c001033e15cc2c98583005a4a5402084a30dea03747744041969e4a2c51f869b16c900062b985ef0b26160c62f802d0c1a138c3ab8f470082044c088817b09463eac33383c3147e04b45b681830002149a020c18d0ae601f4020812280fb1ccc06c87690a55010601685731862317c1f3818d015201040cf89711b761d5c7e1817f2072252404d803500fa47620cfc573186200b462f83e71f86063405484af013601045b285731862315c73f8b508137018c1398b511e9a3d547398e2f19a63d44204915501350106044878b0f8a084c0208063024a3f820c6c5730bde30c42c98583005a068c13e878b0f8a16943ab812d89162042054c1a3005a0b9a020c08b02461b52016c5ef034615cc2fe8e9d1fe6317c02084e30eae02a40c1852b0a1a0e3c2368745177a00b42c4858b192209f46808d4311d6472c0918319058e04fc00d888b00921ae40eb889c8153138c7a385ef0baa02a41c79153025902a627185730a4e1434291819f0b3501062f78ff30ae617f474e860d031a1c4c234846b0a5602a42fc8d4b160a1ddc83d8061117e0104599418d834615cc6a58d430c1a175418b818d22a632447c38832831b17bc31585730baa149c29585cb031a148a0e4c5730255068e2f785730392068c8238dd883931e2c3c641a386562d120c6c04b025b183483f40f59a4e286c6d940c5861e053c37384e1031901b60b5875d201e018c0e882b901ea031403685f10be60a9c28485d50ae639f4022884d0c1a1d4a07ac703025a47fc0f0850901ea0314036816b0eba403c85584910baa17c438685f305720afc2d782a710da15044968ec31cfa24ec24d84f906de3e0422b8abc818b01b43c1816b0eba403c284806303a242ac0d181c90baa17c40f08349018a18748b485d08393353c3fc87dd0f32049492540c580c607840e8806d02d61d748078349092e03120d1c4e30be601b40968193862a4792062c5090baa17c46ba80c50ba104b60368782818b173c1538d5308e501b681080c5025a018c0e880090be205ac3ae900f028618441578b81033240b43bb844900da064c0a782b90b5224fc0b5875d14621922036c0c500c600243bb8d0b0be204b40a18199055e18445c0842f02d61d743868629061e357449f80a906de2d4c10d83cb024a01b422b83f115f906661578323061607520a1c16b0eba403c09cc1d1078d03160b5875d201e142403181d121561c3412a87c906de04940628d6d0fca1f8482b87dc818b17c42bb814301d61424062806301ea05ac3ae900f03a242ac00485d516de2b2407f85f305ce30ac024412d866e1c7c004412b8bf206ac267412785ce002207dc16b0eba192489e860917f903d60f1806281c727244e28e4b1349024e36c859d0b52422202bc0570125033602b8f288067015c01940c780ae068a04bc0570c8101be5d48a5104322aea036d1891f3a10748a34035933223ca004c5090306142401a8127000e3d3410d809700120f5201ac509006a0f2c8384035806a025c8c48f511eaa34e42f885090baa151491d85ff00da2b240448841104901b673e8531079a36dc1d880970a8a3c847aa80cd00de) (ReplayFast.packedGroup 6 0xe8058002804b0b6c756401d8036222a001cc91000615cc00e827924f21e0c6ae91ff071a079200ec0030ae600743c18d5d0a12017a00ecc910006055c02085731ca9000e2bb800305b60cfc00c8049003a14a43e481d106de42ac2f586c71fe619dc2418fdd20c6237200ec5bf1fe6120c00180190092007418a80370049007600180430b8a172c5ed85772126007404591c900ba139200ec5bf000600647f984830a1214045ed8049067e0074029836f16fa074485586bf00ce091402b40678bca0d1202bcb1317ce06345f5405380920aa4305833f05b603d42d888dc800700642d1857718be17542f58ca11fe6014c2848e7d06ba213408b846305860b141f580030ba1014e2bb85a31f162f6c02989f916262d3c46e806901d64a040d78979034e365a029c5eb1fe62f6c024806d0b8a4a040218067252a01f4081805316422c5c58189471006015a03ec57717b6010c0338ca10b8a4a040d785cd0b96168c7c58c5f00fa43bc8268319058e04040518b7d013a101a051c38f16da0276052879280db2f6c00e85a30aee3e2c2f58ff30a521f2487a846900da026e075839880db15dc2f58ff319422f6c021806d0c1a43bc160900480db019c2d1887d209a0574036407da09a14242db801d00da057492986fb16f901b60d7821b073a21844c792750b6a264a00ec01d11dd019e14a8c3a80a7120c01b806712b6014c4c74067a15e1b1c33886850b46019c0d3813d02d21a4409f87c305a6102a033c8f11192014e2b49150806f0b6c19f843121f644fc8574025804a012441c897911ba041c0d38e53048a2faa012cbdb1625002600c814300c5001e003802502f62e6a003c5770bde001c004807c804b432400c803700922e8c0e88bb90946009201bc01917b615dc5778b9b006e2b9416d817b0c9218648a886df0d0e1a2448b924d063637ec1a1403795de2bc40cf89a319f22f5a012cbdb1b4a0b9c7ab400985423242003c0070022009405680b7013a002403b84a3077a2032004c007004a02dc04e8e0d004200441448bdb0b4a010c00487c90b7e17340108011004a0a2405b80b5015a085c16f908e8013023c0448021011a022c1c588232272127c7928f711c7e3cd47658f811dc23de474280c3006e09ac0dd819d01ce103a003c04300322f6c17385090be208040368de923fe39f4298800906ba001c02983351e91014e6db80531eb211041438067018e3d6c7cc8b5080bb372c8a683ae8087010c2bb882b09f9010e7618019049e01742bb80431cb6096c61884ee808715dc9228019049e01745ed857704be026c021875509ed010e02e8f470c1a010c2ea84b90bde174204dc5770032093c02e825f054238340bc804317b616fc03e802120f62f3c37782e280bb15dc02e8d850b7e2f6c31585cb01361c141508c311e3e01f204dc4fd0eaa0d4202ec57704a2166a021c09b048a2f6c2e6809b0aee30c400c81cb0f9214a42ea8233011602b427b878b039a169407984710f1241e402182c1058639147268e671cda39d400d80aa808717342e185c901f1006613780192206010c05185cd056e15f402e40a3861a383427e841f08463e74451409b9b7a2ef2021c26f0032351c04d85771caa02dc021409b9b7a1532021c01904de32342bb8b468033010c3e4801900ba026c2f8835c8137006402187c90aee09bc3088bdb0baa0abc04d80a918be0d8436d896f05a20b24022849b0256028a054c2af1ada15dc4268529061a18445ed85d5080e02a4183814b01fe03dc078896f18e602f40bf81250f623d5a05ec2a1246e094c12f40a98aee082429440a3835e04c204dc2af0aee010c106852880bb0c34706805d055e228a02ec577109a1f247068d6d08dd00662bb8043109a1f2418686111c1a0e1c00c805d239a2d5c429857d056a03fc5c08cea80bb0a1416280088033010c3e4801900ba017e91085e9074e1dd42a7405d97b6049a00cc0430f920e1c2bb884d0a5209bc1868bdb00ba00642be82b5029608247e5405d8086017c2bb884d003e38346b6857d0146026c02e40a382a23bb202ecd6d04de010c02e857d055e15dc294830d0c222f6c2ea80a30ba203fc3578c90814715dc021852903a2017c5ed826f067e30240a384e51ada0ec43e4836f109a007c18686110baa08cc16b80a9017a0a8427780a30ec206c421283cb079a0fc436040bd91fe3faa054c5d903a209242cc85790d5a04b202ec7c9070e15dc4268529061a214c1248c90808716fc05480bd0c22175428485cb0b9a37ac112804322863edc186868d0afa05442af40438a1614242e680a91bd6089418685bf0b96184470685d52286010c02e82e2808715dc0f1852b00c6010c1c781851fe6478c3348a08830b15dc0f1852b071e11d424d40bd8b9a02a47db830d0d1a16fc137814b0afa21947ae804481530c342e6868d04de02f44438185002602a20c2cbdb04de082c05e88870a120cfc00f820f016606cc2ea8c3909a20c6418685cd0d1a142c280857716da052c7e582090a56302c1b785930b3615e4145824b226a048c241810308be1c44337825504ca2c4c5908b17030a2c0a132cd63209509565fe8c1d1832066c5ce40bd803e09bc5ed820b041e02cc0d985d5187202f428485bf0b9a172c18686111c1a15dc8a1825505ce0b7c92f914500263f2c7d682090d32)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac3ae900f215607440318116800b01fc5368315024e2fe45fd816b0eba1cbc6b3836f0ace141411d900f0eb6176c03f8cfd000a134405e811e824f2fe45fd856701ce18bc6a480fa81cf29b45fc8bfb05d2006409386170ace039a093c2af17f605ac3ad8f8d0eba1d0403f831517f232b43178127128603ea093cbf517f22fec302807f00b60b6c17b411f806e2fec459833f086a2c0201bcbfb006e2ff429f8bdb00fe002c024411797f6300485e875d171a2a342b48cfc821f15b430286eb07e635aa084c013187101fe4c188e500fe08fc08b8bfd0212043c00181071ca62fd402489ff055e076c15f86c7201e19c436f833d096e0c645368fb7252a04fc0b441178212000c040c08117e9043e03f88b300fe04240018b1901022ff430290bb1636159c4a2810704623ab2084c98317f62fe40b5875d21ba2e2a000c007000101fe5ed900b00fe05ac3ae900f006e2ff42ed800d03a20ae411182a70616329407fc1bf0eee231203fcbdb0026261c53a80ff182e0424652821f180e08545fe8a0100fe075c3a188f31fda0ffa084cadb145229d450081d717262e8a07fca751c122b6c51480ff04ce300a07fcadb23fe0744603856b174503ce2b3899e81cf44f42b48a47156600645c640c9a52a01ac11080fa816b2c44778856f148d01ae04e832f18a63e7c2f78589001a13dc00984df1872244a017d0fb067d004e6a680130ba6175c8f184a11ac9004e00980b5015a02240108011011a008c04585d719b2061c035834b1ec23f4c83d811b18fa30bc63b8de1005e31ea035c011011a008c0448cd9030e175467f809901cd004e2e9801318fe34da009cd37021203fc2e983b10b6616ec31282e7068205ac674875d0ec6403c352801305c603cc889843b021e13ea009c5d305ce0d046a286230baa189431082cb20f642c4686801320b610041388fd319f6313c064806a81e70a2c2d985bb19720b8c079803103e2084444541098ba6175408490ed0ea1043e07f85d30bae0e9452f4109a1da174c2ea85d703ce04cc24f8cf681ff0a8c83440f38c461894310812f0252313c7e8840081cf17542e981e70f55031e18d86e2818710fc8ea40b98172031c0618b610006352c6a08b5f16ce27641728b4f03b62bd42f180e700922cd48d78a9281cf030c0018b5f01722d840738b630ace35041728af513b2076c45f928b110e23044a98107057e3ab4807920701e5039e0738aa7018503de6d08ecd025e3a5a073cb610173030c0018b5f13b202e494584b5236502e607b80e7017203fc53f80e881ff02e426880c70186183c389831523a502e606180030171039e07380410171039e07b80e7148103de0738617018603dc0018b5f01fe04244ec918d03b61cb439b8f8d0cba1a1c15f88a50186134430b83990c1e2aa455184a9188d0426061800316be0aa44ec81018c2e46340ed86bc81ff030c0018b5f0c2e286415489d9125e1af48c640f781ce03ce30884d1018e030c2e98c390e260c3c24a40e78186000c5af89d920be1cdc34381d904661344063923d057e079c07380f3152a0b94679871306262292073c0c300062d7c82f87370d0e076415f86810d261344063861112ea1c4c18780e7127a03ce29086fd026a22fa073c4d1018e030c4ba84dd02ce2bca063c6290c4e186c06180c701e6145405c80f722422904073881d03522dc44ec8597155a22fc0058957020a041c7cd40f781ce03dc57980f701e628d40ee8b390aca4a2c7fe8a9d0016254466d8ead020e22fa07bc0f701e624bc2b2928b0c8a3ab47f68103057216b4375837f06de03cc4978fed05720a9c28a81e70172189c30d85650186174c19f913118de03fc2e084f90aa20fbc3cd8f0c81ff03cc497851503ce02e463784f90aa23c4207bc9d901e624bc0738a3b16c62bd466d824100162a92079c6290186186c31390ea81cf402c06140c7a2ce2d7a061c0c316be039c06384d10326336c06340e781862d7c0638b6502d61d748078cdb0016018c6138aa4818f2d94063928b128205aa063cb6501862d7c945801902d61d748078649018e15a40318c271539031e00c89231551030e5b2816b0eba145494584b50c920b6c66d805b16c20b644438aa4817b43440d2831b031102ae04e8c1b2016220c9278119035e397204ec2db02d61d74807870d01560cfc04e810d023e1ada04ec07d01560b6c05e860708ba027205ec07d015605ac3ae82db0c92159c2b68960815702ac05bc009008102ae0b5875d00fa0b6c055833f024a10a2055c9970c0e469432440a982d61d7416d8649013b184c049408389c2020c48c407d815201f403181e103a205ac3ae900f0be617bc04e80431d8607341408ddd03ee02ac8558484815713bc05140a980fa02740b5875d05b601241108cfc814715d418a8eff1769027618a88d3052d01f616d816b0eba002c0208ccd2346392c461406d8a06141c61140678c1218f202fca5502aa382c713403797b6010401b405d8a5a108c2ac403782de00da029d051078d00de01b8109001900de01b85ef0dad00de029873f006d015e19980be806f00dc2794053864e1edc27f830b0be618342f7834f0ab20abc27d8935024a150c2eb849f1ac900de0318037039a002c0a14037834617cc24f81a3021e00dc08c8e84806f068c0878bdb05260b6c43c8d2d1105) (ReplayFast.packedGroup 6 0x8260048962840300244c841fb801224920fbc009141107c60048a1683cb00243dc41e3801229820f0c00914f9077e0048a3283ab00243ea41cb80122eb20ddc00915e106860048c1e833f00245eb416b80122aea0a6c009158d050e00487fa827300244a64131801224e2092c009139103fe00489a281f700244f340f3801229aa06bc00913f9032600489b8818b00244bf40b7801227ca04cc00912e5024e00484f080030024000406b8012306a031c0090082436200fc14d0009003621f80048013007c03181d102d61d7480783c70126221c0498009003e00340628ca500c6380c5ed8c82801b001400684d70012007c0358098801b003405b891d019205ac3ae900f03ae0f1a064c009003e0abc652830b01fe018a05bcbdb0011024e00f800905b601ac049809997b605ac3ae900f00c6074415290ab15de286c324409397b605ac3ae900f001604e40314009803e024c05b816b0eba403c0048098816f007c00c91f9012502763bb85bf0a1a148c44a862b118902660318c271435024e2f9806b003e00340498099013902a68e48110813b05ac3ae900f0be603ec324913d10ce035c04e409985b6084c088409382d61d74035801f0012018c0e880a91a4a024c7038099252902762d4860722522a4204ccaeb24d5007e0358099013a049400f8bef0bbe17d43ae899b184a43745d2409d803e303c00f8099131642f43ae90dd1729026603580990442007c60990bd0eba241432482db01862a3204cc14300d6007c6098049217a1d743ad823b1f1a026404e8b1d03aa0b6a04ec06b003e304c2ed890504424312035c09d02d61d7480780b700d646ac005805280d702dc03580c582d61d7480781a1078d0036062890d02d61d74807800d03a20afc083888a818b03244d9801f140605ac3ae900f00c627840e88571078e0afc0498103018a489a064c01f0012280a00fc01f02d61d7c09880c9087e067a064c0c9001a03cc0b5875f003e0e140cfd289000903ce079810302d61d74807843a81e703cc09880c9001a05ac3ae872f1b020dbc6b381db140d03ce0fd801e8193007c2b6816b0eba1cbc0e890ac80f331bc002405b8376484a00fc131003e032400f805b026201e455891ab0bbe003409281d11a462ae2064c0790a2a46ac035401f803e2e7202dc01f0192016c5c485df1b1e27a2064c00d0a3205aa02dc079235604c200fc22b217a1d6c7c6875d0e8218bc098851500f2007c0cf8cc91732139c0798c3b0192016c6df419f826201e415790bd0eb63e343ae874121721cbc18c8fc51bd604fc10a8b99214203cc7a981d10c66003402d814f17ca00144a184b0803f01e4317801f06320fb47e2401f9992139c00f413182d61d74397813103a242840f081e303962c1c09881d102d61d7439781e3039602748508bab0262078c16d81df02d61d740e8900f078e0abc03c831502d61d7439781cb0ece1a4c84a810315ba00146258b82826304c428a819f0a2a0882098c079001a0c5409841e1813207840f1c5f30f8107860e8816b0eba41ac1bf872f2142425408588ce83b3131c00241d5897a422c09f84e70956074e1698004839715b4359419f813a00140b5875f1e4e03ec4af84d321a6276a0ced0ef058e0b148c0900b0762179c39580030c5e06743848d011bae0dbc236801b009223b41768db0833b000c1d887050b36189c2ba81e7195606d437c87231162067c209819c838f0ddc05c41bf8cd631ba091c25f0c2a048a0ddc29f213106c662c90af027e1afc32c84c88353187c2968559182e139c2bc8720826315d409841a583a612f20d1c4e1082e048a0cfc19f03460ecc71b8f0b047a3cfa0d1cf3d1c6608f4782419f9e823c4c11e8e3c833b3b7c76d83b31db9064e8c98b12831b09d443b409b8aea026a0c4c0610171025e04b86ec8283189c8194111822205020c3cf6d0009004e00986b0812b004c04a4185802642720bfc013038d05ee00982d482df004c4904169802608d20b3c013121d0576009890a82ab004c159415180261e7a0a5c0132285051e009883c827b004c4b3404d8026013209ac013077d04c60098e9a81f3004c07c40fd802603f2097c01321ed04b600987608257004c2a341298026150a093c01319c5047e0098dfe822f004c3a540e9802637b2073c0130ca102f600986da8137004c31640818026174203fc2af03a9005e00a80170a2501f6151922c806f004c6e986f6800b00dc58b900b000900de01b807d000900de01b88e5010218142b781dd004a097403f888700920c6c09b89fe804b112c0858024806f2f6401b8bf50136076c4ff409b91ca26b4002807f09c629b404d807f09c629b418a800502b222c2040c037000a02045fe40b586360d0a03ec00317e900de001800580fe2fec0028bfd00fa04448d5803702d61d7c05a9217151a191201bc037000a03a45fd85dd0bee1d743978d2f00fe2ff403e91ab1c96291a01bc07f000a2ff45fd807d235600dc02d8e4b14e100de03f800517fa2fec03e91ab022200dc58c8a6f17fe05ac30f875d0ece0c64197900f04761a4c19d86f315a900165fd800504862fe4002856b0c5e2fec03f80bd05d22084073804505b60504810848a81cf00145fc80bd04322fec01b8ff7163102f65fd8bf9000a15ac31780fb046601fc0058d48800b039c024800517f6)) (q (ReplayFast.packedGroup 6 0xc4306828b1cfe03640bd80e3058205740408dd7002e0db41b1839501fa194c46a401180ba17bc82382db00aa1594008803b04d600a414585911692156418c81b08053166402a8573006200ec13c806d00ba09ac00880230aea18a43138565009a10648918029088a3efc24f80dd01aa036c0ff404d80120b6c026836f04ea1baa026c49f07a60ed405c403b80ba015400880230ae617bc2ba81ef0c52189c018860d20163fcc208848303ce015c16382c50582013424e815d007601c405689810109013602e85ef0822015c16082c506323fcc24180550aea402c00885730c52159416d9047066600c4306863f02ba16641458ff511d639fc6eb804d01da47f409d80ab0142181c7d2887a80af01542ba857300ba079c2f7900b0022008c0f786290c4e159419980310c1a1564629859102a2015c0a588a71f32111c1b58f8f002a06f408d8dd707be035464d808c80af17bc80582e3054e015c8288be3135a23b202bc1e7023a496430382db1aa2015a08ec2db015602b465589fb111e32144f840ad8e460da202bc885135d008e2f7904700ad00462b9857500ba0ccc2f780310046004405681ed01ea402c3ff82fe81eb01ac00481d50106050a010c011004204740528789130a222a057c14300d606fc004405580ba02bc020818e8077375c02a836f05b60124828833f01ea43cc44e88f1007623b20c7c2db191606360249051174505f6208828082770b6c44589c71f4a05f409d40e383ce104434c80e300d609d417080c8815f166c2c98333006202bc04580230042023c101818d0996133431f85cf1c75063631584e10f7a06160018006815f17bc82384ee80bb01742ba80af0b26166c2c484ee82db0f0c05c40dd806216240b640958b4a09f2015c02b002a441438d405d801600c430685ef0666010419782af23023e7c04a86290c561c140c6802700ba1804749814b09820c2202ed10d066617bc197805d017e00ac00a80dd1f3e00c430685a12246375c38d83970bfa06120c6c5ef065e0ccc1578031040609dc5bf82e282db1c0437a80b881a717bc29740af84de0c343de408d90f20232050c1e71309023640783c51491021607e84c88107077485586c50d7e19bc84882a901a500c601885830b3100c630f83190bda37a42c1828b04f602141d880a100060e9c6a085fd1fae120c1638709011a368c6a587591916079c31380af0c0e020c25787ff01ba3f241978def058a0db40f7854d027e130c1e5816d031a163c42492830aae059401886b908a224aa0b6c2db1f4a04ee16d8193067d020e313827b0632020a057c6270e1209ec18c80ab0107002c3ff88eb1f92020c0c7813f02063164024408d8b0602140508fd70bda17f40018531011a00440108089011e33fc08d87450f1239947408e871cda378411c81b9036d0286145861f06320284109823100d6181c2b4832b1f4a0892050c61f0656187c6f48d4b04f602847e487fe814302146d18ec30b06187c6f4827b05160c642f684f51cfe079c13a8ff103de01ac004813b00d60dbc1ea918905ce3422042c28b1bd202e40508ec3015e021427a84ef040e002413a861f063201ac1058379027719cc39b86930676085a057cde91a9615d42b2861f1d8602e4145831909ce481410380050c120904035822700120de40f080af03ba3312050c5830b26084c2ba8573040e01ac004813b22e9024e083828481230cbc061806b0032181c0498bdb061a15d405081eb04b60984048828b02da0c3405082af1f9607ac1b98108844f3e9410641eb83a201ac00c800904162dac19f416d85b60c641578fcb0c323e9409f867d0272093c0b640a183ca028412582fd03d60064186818b17b60c6403584d101260a2c30381b083d7006404980a1051601ac18c8bdb0c0e08d40d8cfa5042d02860358019001214142b38215014208d40f5806a824700141ee820a814301ac00c80090a0a159c1138215061a07942ba812304c602840d8804f05b607ae3c38598824709340f5804b024507c68d981f683cb36d45ed8708837f49740f24155888605520d8c3151a5615d45da411f84f215ec12f925d03e1030e027823500d602a400485670c0e191408f821f018610fc26f913103b607da08fc4e724d60992061c005051201aa057c21f1a1e082a027c04f0341016e0ed81f0809f15d4054806b00b6087c2f183150186085c3de84e305260904024860f087e30d4175831b04f206c42f8811f020631bc0df804f027e13146c380ae852701ac054800900b60c542ba85670186085c30380b50091030e035821f01860014132828988723e8c10540a997b6001c18a80a8850f240400240c78eda186406390910d0e25ea004c009182106a600481a880db002403640078012001a037c00900dd00d60048034850b0024479428380121202140c0090c7509b6004826c84f3002460b427580121d42139c009126d09c600491e684d70024576426780120be2132c0091d69097e0048ef484bb0024938425580124362129c0091f7909460048dfa849f002448b413b801204ea124c009235909160049182848700245e6424180121f3a11fc009145108d600490c884630024412422b801220ea112c0091011088e0048ad0843f00245f4421b80122a6a10bc009164508460048a50841f00245c3420d80122c22105c0091735) (ReplayFast.packedGroup 6 0x24281851b0e6e1a1c007857b023e0afc07880c8801f002413a8969042a3294007401f803e03645ed82db01b603c406380c30299031e063810b0509031e00080db01e2097416d801f17b6031a06dc11904a60b6c06c849f026632643e09193043d031e06c8282816f0d54655409984ba1c72021c31b0c0a031a00fc0d9003e0b6c19f83c90509007e10b8001008603c400f814d033e0aa418d80b70132078a05bc001033e0c6c06c82db12f902666f380b6803f000402180f104ba036404c8575062a0b6c3b6865d01b615d41b7800106fe002473e852b04f22444035825f0286066c00f40db84ba072c05a816a8133010c078828080870dbc021833f00020684302820103c203645968e23001207445be4043846a000406c801904ba010c0cf814d10e60262021c001003209742ba823501b2012406e80db021a0c6c1288342803f010c0c2801f0afa004a06cc1010415030e06c8ba2812348f40eb8148800b01348b5800480330064004806b0ace092404882350c8a1c3c0618201067e21d4105411d808a001206dc0db033d046e304825d006603a2088cec91efe12b47bb4027804e20d47ec4107800223fa080c56900d503f67d1806a81f703ec0b580ab174501be1ee806e81eb014c8b580410009019e30486190c9e019a047c08f009903c6048800a81db0c3c1908304812b0224906409180020064004806b0a0a02540208045061e099c0488303002e173c16d804d07b61d1a04ac20b034201ac00c80090ada02543028fa107ba40fc10f4055883a0152071c0f11069037611a91508047008c36540db821a03fa06cc1e303ae02da06acdcf197a3632065cedf1dba01b46cb40c9820e03fa05cc00109f902b601981d88157076c00440a380020682050c2430341025626a820a811b0ec41cf4085876602e2041c3b9017102061db80b880db0eec05c4069878202e2031c0690171018624980b880bb123405c4057873a02e202ac4a72119014e25383ea800b1324002404f89960012026c4cd0009011e27a8004808b053c002404189c20012019c4df000900c630780048057000c0884029800248ca011c51506f500860658032802f0004027401380020112008c31b0caa0a12007c00904ea328c0098736800f0de405c4001806201740038003000200440078db48023008c6074001800e000c00780011b6a079a000c011000e000c00080211405000600880070006280c020802b00ba17bc00384111fe6402c001800f00020ccc018860d1956052c67582cb002e051c232801b0051010601585ef000e10447f9900b0006003c19980310c1a3a0c50182050296229c161874d02de397471a815908c600ee28b80b8805717bc003900b0006003c391859b0e0a189c015803b1d060814501403b836a22c42fe81fe805717bc0038411000200c445382c5002a314c7e48fac8043001c01885ef0822003c80580030e4632ac45382c3005605bc6eb4011801e36d40084017800e17bc00785750006000430683152356249c0b380468023159c02e85ef000e000c0008005006200440418609002e26cc53c82a90201005e30c80138d0e014a008c05d0091001e02e80490bde01ac00380090022020c2b3803104f232cc0644011801e15d42ca857900d6001c0048001048245cc000812300d5001e0078001000a0174020804318a60c64008805d00820ccc2b98d1b001e028c00340119a5609640a181f504a1003e000800500ba00c414580110ae6000c0208043045230c413c806b0542314c28383191ae208940a1822b067610e42f2800f0db90046000800500ba17bc01880110026005c8058ff30906008419f8c0f0052042c42b804880530124445889f0b2e22da010c0210047281c0248c15146e29ea010c02103b6012419f82a901061c5444e40218092020c4d940178026004416d8001000a1824004806304ea3c3a009c01105b60004002860900ba17bc2ba82a11862004c035800904e202bc2b38d71035246cc07d40138aea30c42778001002201742f783330c1a00c40a382a10e7e10440d98cff1b36445c8e5831900410046008805d0bde15d4618873f0c1a484c04a80010062004c0ac80b90e5634041ac8639249e3a0c92e804880270014004806b047e159c30481f080230044004805d000217bc03580f500260cac830842d04ea08fc8ba401380ba0a04008c001066617bc018860d20163fcc20881591fea055c0a880b90e56340427b8dd7033a11b400e400180ba0ccc2f780310c1a411c008843f09be1e2c01180170002004c145827d1cfe2d24150812d01b2244c0a5831701c60b9c7f9815902a202e43958dd708da068c00e801b033a1b3c26181208003000c02081cd0001004e02e80110bde1834018815509be10fc823802924263efc21e801321cd00a602e8011002e17bc306803102aa00a401d8c530f16137c21f842d05223efa01dc05d002210fc018878b0046137c382803b0cd6133420c8dd701aa036c0c582f080771c1402e85ef06661834008843f0062052c48980170af204f426f9047027e03f401d82e71fe6056445880b90e5605fc030888b136616f423681530ef2007201dc4111af609b2014c05d0bde004400b9047065618fc61d83e71f1204d4160817c802f166402e85ef00221e2c2c985730aea18a483085590046137c21f90470666))) (q (q (ReplayFast.packedGroup 6 0x24419f8483017602c4060850306ad016e02d807c800b001403e40bd82c601f2052c0a500f901e6162807c80eb0b0c03e402780fa009c08881e501be1a72013c07d0222079406f870500fa04440f280df0b3601f403c80d70c3601d401382c301ce02f4077c3d50311009e2878001002e038406b854f09fa0e8c3ba836706ca12742398027015901d62b28017016e01e407781e5002a035c03a80fd0016046c06a8c4121b503f603c80750aca047400b81e5002a02dc00080e10202046c06a80fd1f86410208ec1e5001602da03ac1e5016e002c03e82c30c36079400b811101be038406b811d01aa04bc0c4846300e904762b281e5002a046e16d818c80eb05a42cc4027804e01d402f40d38b1a107c069411781aa0cfa017c02f02320b6c00a823320a202dc11981e71902393c07c856f1d5903de03f884f11b9013e02f804e8083010407b411389d2000a02dc2c3025500f602d803c800b07a4002403980b600e2088c05b212d041602d88d48207016c209410180b62a2a07fc05b038903f602d89d681f7016c8e040f980b63a0a07bc399000903ce02d816081e3016c0c840ef80b6236a074c05b02ad038602d8fa681bb454c00240db80b6401a06cc5eb0009035e2f4800481ab126400240c980b6251a063c05b163d031602d8b268187016c4e840c180b62c0a05dc05b163902de02d81ae816b016c45b40b180b622d2057c05b117102ae02d8b208153016c4e940a780b6273a051c05b1459028602d8892813f016c592409d80b62a6204cc6310009024e24180919fe60012047d1250009022e02d8ee480ff016c589402780b6009a03ecca1000901e602d872280231ca40084077800a1264001405d89c600340228287000f475c0264003800a000c609805d000e2e7202ec00500b601e40018c1311ea017450582ef00ee018c3418049110e264c0c8811280f300140018c1305b60cfc505806f021623d203bc0050006304c92e8c1c80bb23d402e8bea80e706ac6b4807880e30564002406f8d3e0dc2035c15f10b9019e020811c80cb13a44bc405f81aa3b1c034811080b7402c0024053808a02ea025c0bb008a303c0008c13089a2e5201ec30d061e104a01ac1db07ed00b60858181084d00ae8bf88f4804f05c40d7401f906a100a00cd05d0009005e1d38004802b000c0024009809225e475c8bea800b001400480a9003d00160028217000206840f080150ae2082a00ac60503c2005411a86190d26191c0a281f7004e3ab414784b7048e05941004015802a007c019800d002e00ac00440178116023a00ac245043e005400b820b0002028413c8a6300d5005e21c8001014203f40e540158012012c00f400f8ada003a008c31d015900260088009002e007a004c01101e2012400481e103ba0aa490c806a80270cc40d284e709d204fc0e94011802a0014000801904ba08d400480110272083410d856d0552024c7dd4011802a00042ba801904ba08d4004801101fe082412881310ada02d2008c235002600040048011039615b402d8ba280270054000801904ba08d4004801f0376088c0b5856d0c8a1db47fc81250156004c23f806a802b07840518605002a095411a8009003e00b406282090c8e19143b681451fda3fe40ee8013057200d481f84e908fe0ab415583f500ce0194863403583ba043a016c20b001208d4051860504aa191c0a2800503ee041410b40158002068400a8005042e181411a8255198e035c30282350012007c3668033001a405200ac60504aa00140ef821103f61bfc14240058002014c5ed827500ee001401a802d0be20054145803d00d6097411a80fb09d63e5410c8130807b0c2c01e8674802b00142f8805317b6079c03b802d00be066400a403d864601fa00ac01f17b601dc029827503ce08d4004806b002a01cc2cc807d0af22a7c0564015803e2f6c002806f00ee014c13a81e70be200b401e805f00e200540ad807d001a07dc05b8cab1ab20b0c094407d8142247c78b4015803e41e47d681f9002a01e411780a1123e383c77b82371ddd01c6029801f17b6001403780af00ee09d40f385f1007a08d401a80b11d2a0384116862700e2073c3f68099214d00f6142801f0dca35540538d05007a01e41ea8c8d02b61664050853d01f203da02fc1ad065208b402f80a71a0a1e5c74a407784162f6c0298275001201ac0788035005a07dc024923d055208643629211012219bc1fa8cf480df014c5ed81e704ea128c6d28f1480a7001400f8bdb009740843c1403597b60912016cbdb03c1004e019800d2261003e0038fe2800b2f6c007801f000a004c6858777009600ac08a4013801e007c5dc8013046a15cc01683ab000a040c000811b04f207dc01a80f3041e075c0bb403580ae369401a827309463c1a01ac1e103ee15c411a891a804f075c0f04005800a342c0134005801e000400f857300de0e2c0fb838f0382060c286807d04fe05e403b859b0d32367c0024027801e007c000857300de0e2c009838f0eee1ebc0608c830392009c002c00f003e00042b9806f0716004c002859a804f0c2c074802700650016075801f0ae6317c0298033001a001404f81170ede00d2037c01f0ae6070462f8b7d20e201e4685890901de0274029c06b00a6028448f8f7b00de3cda056c00d0159003e142800117b60954035827504f2) (ReplayFast.packedGroup 6 0x7400d888111f623e4009844d11950036030800c800b001400080150036304a002c003067e043426d8005201e1c3415d85af0051001600785e10efe18dc18d801d0a620c640028048803b006c00e801e801b018c006401f802a29da00ec003005e006c00e8001002a304a00ec01b0bc2003c003801d002a03644458093003e18dc3bf818109b2278a00fc0d91116024c085801501860c6418d89c5030e134c2aa8008803b005400e801b000e007c18d83190056042c010402b80361b3c44f8049051e0c3c157805306021b844654021803a006c003801f06360c6406c809300420afc36386770f3a061c0244021803a006c003801f06360c640eb8a21055e014c525844d1505007e00785e1131218dc147877f0f02227c80786a702160aec15f85ad22550076003800f0bc2006c00e8319002a03cc05a810b0f8d007600a801b01e6001c05a810b057e1b1c33b80d90146003c049879d030e027432680c48037000c19f801d0002042c01088d10036076c26c801e80430074085801b03b6000c16d860500a245d4467401f8ada1cf200ec01b003a00040ed910b003e076c84a85030c2649ec03782bf06ea0e0435f86c70cee008447184310053023c22c40218efe1ce42f0800f0c6a14dc0148021086211da014c2ad086e190a00ec01b003e036400080930039007e0ed81c2803b00740ed9095043a140c00f851d06ea0e046b182bf0d8e19dc68c8459086e2e24010c77f0e72003c31a85370a72105402c81f3012e023200fc7350e6e19dc3438d5a803b140c34f8e408037000c16d888b01b2024c0008a0b13c20dfc2b68c8920c5004e0188040800b0c340024011814207741fc400d89b6069c0164009a282169c2d48d12800f0cfc001c01d0012035c04880990006184400a8001000e189c01981950b36164c48f80551a02161402f80ef025e0adc41a40078042005400380090132004c006800308e60424402871b220e006c00885990b0a161c8b780be802318a40048099003a000c2c880bd0a9a499400f80108037002404c8015001a001c239880520f6000400e80130b36164c6808585068e13f48c8801b167601b2010c01d0012035c0488003004211a40848d548043002404c857f0112001c00e800d08e603bc313859b0b2612bc21084ee800f007400480d7012211b40039163007e03bc003800901320074244831d0e4e038c0564007801202646b4800901ae0074048846d005218a46ae8013013211ac0108347007603e4001803d03ba03dc308800d061a00dc2448001200203c427e80ad09d2001a010c009013202cc77480208053002406b809108d600340018029056e042409340298012035c048846b013200742368115007e00a41a380ee8053007408a803f0043002404c801d01ae0244244846d01de0c74069872700be00aa004c0710042340401080710bf215fc00483ad0052000c01c80f701fe015c7858e371e7e08f40818141021100e60388009075a00840098edf1dba020c0428ee10df23b6a004c07100120082014c0710042000c18784e3116100860388003110e008477386271179008600980cb0042000448f8003110e01c407b80ff0226015c7b94021805202b420c802101aa0f5a010c00102da00a405684190026032c01080f103a616f4077846d003618141b783db006621fc00188c92336042408140298042004c05c841f008e108c01480cb01ee03c407f8057001e3dd2014c0d51b9900860198013001a000c18780670016011402e818b01da011c04a4013803a02da006c003001a221c05b400d803a004c00685c10002247c048846101aa110c06e80ef063a20d4027401d910e000a009c5c1012203542bf84651c3e0f9406e800d0002247c035806900ca01da004c0b300f5001e7818da101023c22001c00100e203640048033001a01cc014804900060244015818908da004c27380db000e006c46e801d0161001e2de8006803b178c06c8091009201cc006803306360cc4361828b0efe1e14807823b08a60f1c25e81d1027e241c02680751219004e06c809100e6062423680cb03a601b409f85bd032e007400d88dd016213b418d801321f23164067828d004203346c4402b863a351c05640298012022c01440098012009c668802b123e03841d6806c8057002405b80490006044c021400980b600e4089802b001201fa01cc91f0071016e48f80030092010c0898039807201a2021c4e300fe27e418d813714ce0c545c18be709aa15a402140398356000c02480d9012203742368039022600ac03f831b014900e60d580490552247c001826900da1dd402d803900fe0c6c7af406d9efe373c0368f7280b7120c21c85e30c1203641cd8775205e016c23e84210a96498c38c40699efe3dac03480851b9e11e47b9407586be118c07a4029816e138c01380e10222074c0b8817502e60414014400f8af6281c00a857b0a6218142bc80a9015e03ac03a806311f2076c06f88e100ae3c2c04d84d1001e233a03ac5790af601f429880a9015e005406f8dc3010e015c03a807919d62fb46dc8521063629a46f58ace815f01ec6808106815300540388c0f05b6181411091b2813700540f385751342026a03ec07d0af602a203ec57b015e01f403f80570a6215e403180df1b8634042cc40df875a3b9c2cc857501d101f606c801500e2)) (q (ReplayFast.packedGroup 4 0x44302801d000e006c0ed80630a42007c0098f0f0ada008a009c013000a1354011400b80020014013869f001623f418f8003021e2332005c0270d3e001c0028061021600a4009800b00560aa485780d10d8a1b1c30b865f0cee116c2d583930a3d00ae0028dc5144500a60858027000a134c0378a04804f0014606400380060b6a011c00316f5008600188d6803f000c52e401d80062f2200dc00313dd00460018bd0801b000c24e4007800600341c880070006046400d80111115006e34f810b1cf500360018391000a0cfc71a8119001a25744ca81c7004e03e472b400d8006046471a896d067e001400d800d119623dc00b88f9090607f2006c003023238d419f8391001e00140d3800d1cae009c506401b8006003c0028023038e2cdc0d380271cb9004600182db00de45dc441400f801e02ec06080110191003e0008005001e004c00d80c7000601fc16d833f002e120c7ee870b1ff2030404f847f0155006e00180bb00360cfa007c0030176000419f80fb001e006e1bf80c0801f000c16d800e8023000c19f810d043a029a007c00b15de000c19f83c900210016002801b002a02ea002c01b01b2000400a801d000a304c001833f0126000c00782db03021dfc66f831906360124157804a800b0054002801b1315007600a8001000a) (q (ReplayFast.packedGroup 2 0xe0048015000608840724001802a000460980050032045c0008beb0006001c01a80098032000447a8009002a1814005843111da0fec464400b802a237c470831f16d6231a004c1170009001e00c80051116045c00a80030216002412b8a02800b0054002800d002d0016002800b0042003c002800b0002) (ReplayFast.packedGroup 0 0x23c0028019022e00540018be3000600043028009000e076c012856717cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29465 : (runProg 6 (evenMask 217) (s29465,get4 s29465 0) p29465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29465 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4435 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z5170 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1948,(R Z5824 u117 117),Z1948,Z1948⟩,⟨(R Z3121 u116 116),Z6934,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,Z6115,Z2213,Z2213⟩,⟨Z3428,(R (R Z7161 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z436,(R (R Z4900 u76 76) u117 117),Z436,Z436⟩,⟨Z1495,(R Z5600 u102 102),Z1495,Z1495⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,⟨Z3677,(R (R Z7537 u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z687,(R Z5028 u107 107),Z687,Z687⟩,⟨Z1732,(R Z5716 u102 102),Z1732,Z1732⟩,⟨(R Z2850 u56 56),Z6749,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,(R (R Z7849 u52 52) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4536 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5229,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6979,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z287,(R Z4779 u76 76),Z287,Z287⟩,⟨(R u120 Z1224 120),(R Z5523 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6172,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3505,Z7266,Z3505,Z3505⟩⟩,⟨⟨(R Z514 u27 27),Z4932,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1574 u27 27),(R (R (R Z5634 u48 48) u112 112) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6484,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3738,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z723 7),(R Z5053 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R (R Z5739 u102 102) u117 117),Z1788,Z1788⟩,⟨(R u57 Z2940 57),Z6803,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4622 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),Z5257,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5992 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3258 u128 128),(R Z7043 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4843 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),(R (R Z5544 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,Z6244,Z2334,Z2334⟩,⟨Z3564,Z7337,Z3564,Z3564⟩⟩,⟨⟨Z609,Z4981,Z609,Z609⟩,⟨Z1637,Z5664,Z1637,Z1637⟩,⟨Z2655,(R Z6584 u104 104),Z2655,Z2655⟩,⟨Z3803,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R Z5107 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R (R Z5769 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u121 Z2956 121),Z6865,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4666 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨Z2163,Z6052,Z2163,Z2163⟩,⟨Z3372,Z7084,Z3372,Z3372⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1392 91),(R (R Z5567 u48 48) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2384 126),Z6316,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3616,(R (R Z7484 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z654,(R (R Z5008 u102 102) u117 117),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5688 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2744,(R Z6680 u104 104),Z2744,Z2744⟩,⟨Z3861,Z7799,Z3861,Z3861⟩⟩,⟨⟨Z897,(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),Z897,Z897⟩,⟨Z1893,(R Z5795 u107 107),Z1893,Z1893⟩,⟨(R u57 Z3029 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R (R (R Z5176 u48 48) u84 84) u112 112),Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z5834 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6944 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4758 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5303 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,(R Z6132 u28 28),Z2246,Z2246⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩,⟨⟨Z453,(R Z4911 u84 84),Z453,Z453⟩,⟨Z1499,(R Z5606 u102 102),Z1499,Z1499⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7549,Z3696,Z3696⟩⟩,⟨⟨Z701,Z5035,Z701,Z701⟩,⟨Z1746,(R (R Z5724 u102 102) u107 107),Z1746,Z1746⟩,⟨(R u120 Z2859 120),(R (R Z6762 u52 52) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4562 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5236 u102 102),Z1070,Z1070⟩,⟨(R Z2053 u56 56),(R Z5871 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4818 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5528 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2297,Z6188,Z2297,Z2297⟩,⟨Z3519,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z547,Z4967,Z547,Z547⟩,⟨(R u91 Z1584 91),Z5645,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2608 u116 116),Z6500,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,Z7639,Z3756,Z3756⟩⟩,⟨⟨Z779,(R Z5061 u84 84),Z779,Z779⟩,⟨Z1814,(R (R Z5748 u102 102) u117 117),Z1814,Z1814⟩,⟨(R u57 Z2944 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1103,Z1103⟩,⟨(R Z2131 u107 107),(R Z6012 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1374 91),Z5550,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2344,(R Z6256 u28 28),Z2344,Z2344⟩,⟨Z3570,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z625,Z4986,Z625,Z625⟩,⟨Z1646,(R Z5668 u117 117),Z1646,Z1646⟩,⟨(R Z2660 u116 116),Z6600,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3809,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z853 65),(R Z5113 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1843 u52 52),Z5774,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2960 121),(R Z6875 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z4671 u48 48) u112 112),Z161,Z161⟩,⟨(R u7 Z1137 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6076,Z2173,Z2173⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R Z4878 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5573 u117 117),Z1447,Z1447⟩,⟨Z2413,(R (R Z6342 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3635,(R Z7502 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z675 u30 30),Z5013,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),Z6708,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R (R Z7813 u52 52) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5147 u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5800 u48 48) u107 107) u112 112),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5186 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5841 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6957 u52 52) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z247,(R Z4770 u76 76),Z247,Z247⟩,⟨Z1199,(R Z5309 u117 117),Z1199,Z1199⟩,⟨Z2256,Z6144,Z2256,Z2256⟩,⟨Z3454,Z7203,Z3454,Z3454⟩⟩,⟨⟨Z473,(R (R Z4917 u84 84) u117 117),Z473,Z473⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7558 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5040 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u102 102),(R (R Z5728 u102 102) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2908 120),Z6786,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4587,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R Z5243 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2086 57),Z5960,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3230,Z7003,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z321 71),(R Z4828 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5533 u102 102) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2318,Z6208,Z2318,Z2318⟩,⟨Z3525,Z7295,Z3525,Z3525⟩⟩,⟨⟨Z553,Z4971,Z553,Z553⟩,⟨Z1594,(R Z5655 u102 102),Z1594,Z1594⟩,⟨Z2613,(R Z6544 u28 28),Z2613,Z2613⟩,⟨Z3778,(R (R Z7671 u52 52) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z5065 u84 84),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1818,(R Z5756 u107 107),Z1818,Z1818⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6837 u52 52) u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,Z4647,Z88,Z88⟩,⟨Z1113,(R Z5266 u102 102),Z1113,Z1113⟩,⟨Z2149,(R (R Z6024 u52 52) u116 116),Z2149,Z2149⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4858 u76 76) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1379 91),(R Z5557 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨Z3594,(R (R Z7421 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z644,(R Z4991 u102 102),Z644,Z644⟩,⟨(R Z1656 u128 128),(R Z5674 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2664 u116 116),(R Z6636 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3830,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z864,(R Z5121 u84 84),Z864,Z864⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R u121 Z2964 121),(R (R Z6883 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z180,Z4704,Z180,Z180⟩,⟨(R u7 Z1146 7),Z5287,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6092,Z2185,Z2185⟩,⟨Z3386,(R Z7133 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),Z5586,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u48 48),(R Z6362 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3647,(R (R Z7510 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z679,(R Z5017 u117 117),Z679,Z679⟩,⟨Z1714,(R Z5704 u117 117),Z1714,Z1714⟩,⟨(R u62 Z2792 62),Z6723,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R (R Z7828 u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨Z917,(R (R Z5153 u84 84) u117 117),Z917,Z917⟩,⟨Z1928,(R (R Z5812 u107 107) u117 117),Z1928,Z1928⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6923,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4526 u48 48) u102 102) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5223,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R (R Z5846 u48 48) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6973,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4775 u76 76) u107 107),Z268,Z268⟩,⟨(R u120 Z1212 120),Z5515,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2282,Z6155,Z2282,Z2282⟩,⟨Z3471,(R (R Z7213 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4928 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,Z5626,Z1553,Z1553⟩,⟨(R (R Z2581 u52 52) u58 58),Z6464,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3718,(R (R Z7566 u52 52) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u102 102),(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6794,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5249 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3234 u64 64),(R (R Z7025 u52 52) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4834 u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5538 u102 102) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2322,(R (R Z6226 u52 52) u116 116),Z2322,Z2322⟩,⟨Z3534,Z7320,Z3534,Z3534⟩⟩,⟨⟨Z561,Z4977,Z561,Z561⟩,⟨Z1614,(R (R Z5659 u102 102) u117 117),Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R (R (R Z6564 u28 28) u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3786,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z5762,Z1823,Z1823⟩,⟨(R u121 Z2952 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4655 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z5270 u48 48) u112 112),Z1123,Z1123⟩,⟨(R Z2159 u58 58),Z6036,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,Z7075,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4864 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1388 91),(R Z5562 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2365 62),Z6292,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,(R (R Z7459 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z650,(R Z5002 u102 102),Z650,Z650⟩,⟨(R u1 Z1666 1),Z5682,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩,⟨Z3854,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z877,(R (R (R Z5131 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4734 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5293 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6104,Z2196,Z2196⟩,⟨Z3422,(R Z7147 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4890 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5596,Z1484,Z1484⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6392,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3665,(R (R Z7520 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z683,(R (R (R Z5022 u48 48) u107 107) u112 112),Z683,Z683⟩,⟨Z1724,(R Z5711 u102 102),Z1724,Z1724⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩,⟨Z3879,(R (R Z7838 u52 52) u116 116),Z3879,Z3879⟩⟩,⟨⟨Z940,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z940,Z940⟩,⟨Z1936,(R (R (R Z5819 u48 48) u112 112) u117 117),Z1936,Z1936⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6929,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4441 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,Z5826,Z1949,Z1949⟩,⟨Z3124,Z6939,Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5299 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6116,Z2242,Z2242⟩,⟨Z3433,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨Z1496,(R (R (R Z5601 u48 48) u102 102) u112 112),Z1496,Z1496⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3679,Z7543,Z3679,Z3679⟩⟩,⟨⟨Z691,(R (R Z5029 u48 48) u112 112),Z691,Z691⟩,⟨Z1735,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z1735,Z1735⟩,⟨(R u120 Z2856 120),(R Z6754 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4540 u102 102) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5230,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5858 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),(R (R Z6980 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4780 u76 76) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1228 120),Z5524,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6176,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3509,(R Z7267 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z515,(R Z4933 u117 117),Z515,Z515⟩,⟨(R u91 Z1580 91),(R (R Z5636 u48 48) u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2596,(R (R Z6488 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3739,(R (R Z7616 u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z725 7),Z5056,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z5741 u102 102),Z1794,Z1794⟩,⟨(R u57 Z2941 57),(R (R Z6804 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4623 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R Z5258 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),Z5996,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u128 128),Z7049,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4847 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),Z5545,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2336,Z6246,Z2336,Z2336⟩,⟨Z3566,(R Z7358 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z4982 u107 107),Z620,Z620⟩,⟨Z1638,(R (R Z5665 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2657,Z6592,Z2657,Z2657⟩,⟨Z3805,(R (R Z7728 u52 52) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4208⟩⟩,⟨⟨⟨Z141,(R (R Z4667 u48 48) u112 112),Z141,Z141⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨Z2164,Z6056,Z2164,Z2164⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩,⟨⟨Z387,(R (R Z4875 u76 76) u107 107),Z387,Z387⟩,⟨(R u91 Z1393 91),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2393 126),Z6328,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3619,(R (R Z7486 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z657,(R Z5010 u102 102),Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R (R Z5689 u48 48) u112 112) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2745,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2745,Z2745⟩,⟨Z3862,(R (R Z7801 u52 52) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z909,(R (R Z5142 u84 84) u102 102),Z909,Z909⟩,⟨Z1894,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1894,Z1894⟩,⟨(R u57 Z3030 57),Z6903,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4486 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R (R Z5177 u48 48) u84 84) u112 112),Z982,Z982⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨Z2250,Z6134,Z2250,Z2250⟩,⟨Z3447,(R Z7192 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4912 u84 84) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 Z1530 126),(R Z5607 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2541 121),Z6440,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R (R Z7550 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z702,(R (R Z5036 u48 48) u112 112),Z702,Z702⟩,⟨Z1752,(R (R (R Z5725 u48 48) u102 102) u112 112),Z1752,Z1752⟩,⟨(R u120 Z2860 120),Z6767,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4564 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z5240 u48 48) u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5883,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3209 126),Z6988,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5530,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2299,Z6192,Z2299,Z2299⟩,⟨Z3521,(R (R Z7288 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z548,(R Z4968 u102 102),Z548,Z548⟩,⟨(R u91 Z1586 91),Z5652,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2610 u116 116),(R Z6516 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,(R (R Z7641 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z798,(R (R Z5062 u84 84) u102 102),Z798,Z798⟩,⟨(R Z1815 u107 107),(R (R Z5749 u102 102) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2945 57),Z6818,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5262 u102 102),Z1105,Z1105⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4853 u76 76) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R Z5551 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨Z3589,(R (R Z7393 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z631,(R Z4987 u117 117),Z631,Z631⟩,⟨Z1649,Z5670,Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z6604,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z5114 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z5775 u117 117),Z1846,Z1846⟩,⟨(R u121 Z2961 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z4679 u117 117),Z162,Z162⟩,⟨(R u7 Z1141 7),(R Z5283 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4879 u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,Z5579,Z1461,Z1461⟩,⟨Z2415,Z6348,Z2415,Z2415⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5014 u48 48) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5694 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6717,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7815 u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5801 u48 48) u107 107) u112 112),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6911,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R Z4393 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4515 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5188 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R (R Z5842 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),Z6965,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z262,(R Z4771 u76 76),Z262,Z262⟩,⟨Z1203,Z5312,Z1203,Z1203⟩,⟨Z2257,Z6148,Z2257,Z2257⟩,⟨Z3456,Z7204,Z3456,Z3456⟩⟩,⟨⟨Z484,Z4925,Z484,Z484⟩,⟨(R u126 Z1542 126),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5041 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u102 102),(R Z5730 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6788 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,(R (R Z7014 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),(R Z4830 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5534 u102 102),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2319,Z6212,Z2319,Z2319⟩,⟨Z3528,Z7300,Z3528,Z3528⟩⟩,⟨⟨Z555,(R (R Z4972 u48 48) u112 112),Z555,Z555⟩,⟨(R u91 Z1597 91),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2629,(R (R Z6552 u28 28) u104 104),Z2629,Z2629⟩,⟨Z3780,(R (R Z7676 u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z5066 u48 48) u84 84) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1819,(R (R Z5757 u107 107) u117 117),Z1819,Z1819⟩,⟨(R u121 Z2949 121),(R Z6841 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4650 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5267 u102 102),Z1114,Z1114⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1384 91),(R (R Z5559 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2354 62),(R Z6276 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3595,(R (R Z7442 u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4995 u48 48) u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1657 u128 128),(R (R Z5676 u107 107) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2665,Z6644,Z2665,Z2665⟩,⟨Z3833,(R (R Z7760 u28 28) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5123 u84 84) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5784 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4716 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5288 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z6096 u52 52) u116 116),Z2187,Z2187⟩,⟨Z3388,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5587 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2427,(R Z6364 u28 28),Z2427,Z2427⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z680,Z5019,Z680,Z680⟩,⟨Z1718,Z5707,Z1718,Z1718⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6725,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3876,(R (R Z7830 u52 52) u116 116),Z3876,Z3876⟩⟩,⟨⟨Z921,(R Z5155 u84 84),Z921,Z921⟩,⟨Z1929,(R (R Z5813 u107 107) u117 117),Z1929,Z1929⟩,⟨Z3071,Z6925,Z3071,Z3071⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4527 u48 48) u102 102) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5224 u102 102),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z6975,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z269,(R Z4776 u76 76),Z269,Z269⟩,⟨(R u120 Z1217 120),Z5519,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6158,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3472,Z7227,Z3472,Z3472⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4929,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1557,(R Z5628 u117 117),Z1557,Z1557⟩,⟨(R (R Z2582 u52 52) u58 58),Z6468,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3719,(R (R Z7576 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z719 7),Z5046,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R (R Z5736 u48 48) u102 102) u112 112),Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6795,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4616 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R (R Z5251 u48 48) u112 112),Z1083,Z1083⟩,⟨(R u57 Z2100 57),Z5980,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3235 u64 64),Z7026,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4838 u76 76) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5540 u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2325,(R (R Z6228 u52 52) u116 116),Z2325,Z2325⟩,⟨Z3546,Z7332,Z3546,Z3546⟩⟩,⟨⟨Z564,Z4978,Z564,Z564⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5661 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6572,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3787,(R (R Z7703 u52 52) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),(R Z5072 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5764 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4656 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,Z5271,Z1124,Z1124⟩,⟨(R Z2160 u58 58),Z6038,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z365 71),(R Z4866 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1389 91),Z5564,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2367 62),Z6304,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,(R (R Z7466 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5005 u48 48) u102 102) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5683 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2740,Z6664,Z2740,Z2740⟩,⟨Z3858,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5138 u84 84) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R Z5790 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4738 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6106,Z2207,Z2207⟩,⟨Z3424,(R (R Z7150 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R Z4893 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z5597,Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z6394 u52 52) u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3672,(R Z7525 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z684,(R Z5024 u107 107),Z684,Z684⟩,⟨Z1726,(R Z5712 u102 102),Z1726,Z1726⟩,⟨Z2836,Z6741,Z2836,Z2836⟩,⟨Z3880,(R (R Z7840 u52 52) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,(R (R Z5821 u48 48) u112 112),Z1937,Z1937⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6930 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4442 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R (R (R Z5173 u48 48) u84 84) u112 112),Z971,Z971⟩,⟨Z1977,(R Z5828 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6940,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4751 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6118,Z2244,Z2244⟩,⟨Z3437,(R (R Z7168 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z446 26),(R Z4909 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1497,(R Z5603 u102 102),Z1497,Z1497⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R (R Z7544 u52 52) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z699,Z5030,Z699,Z699⟩,⟨Z1740,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1740,Z1740⟩,⟨(R u120 Z2857 120),Z6757,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4548 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z5231 u117 117),Z1051,Z1051⟩,⟨(R Z2024 u104 104),(R Z5859 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3206 126),Z6981,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4814 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1229 u84 84),(R (R Z5525 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6180,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3512,(R (R Z7276 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z519 u27 27),Z4935,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1581,(R (R Z5637 u48 48) u112 112),Z1581,Z1581⟩,⟨Z2605,Z6492,Z2605,Z2605⟩,⟨Z3741,(R (R Z7628 u52 52) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z758,(R Z5059 u84 84),Z758,Z758⟩,⟨Z1797,(R Z5742 u102 102),Z1797,Z1797⟩,⟨(R u57 Z2942 57),Z6805,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4624 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R Z5259 u102 102) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z6004,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u128 128),(R (R Z7051 u52 52) u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4849 u76 76) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R Z5547 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2339,Z6248,Z2339,Z2339⟩,⟨Z3568,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨Z1640,Z5666,Z1640,Z1640⟩,⟨Z2658,(R (R Z6594 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3806,(R (R Z7732 u52 52) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R Z5109 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R (R Z5772 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u121 Z2958 121),(R Z6869 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4212 u102 102)⟩⟩,⟨⟨⟨Z158,(R (R Z4668 u48 48) u112 112),Z158,Z158⟩,⟨(R u7 Z1132 7),(R Z5277 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨Z3375,(R (R Z7093 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),(R (R Z5570 u48 48) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6332 u104 104),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩,⟨⟨Z663,(R Z5011 u102 102),Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5691 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,(R (R Z6694 u52 52) u116 116),Z2772,Z2772⟩,⟨Z3863,(R (R Z7806 u52 52) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5144 u84 84) u102 102) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z6905,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4488 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5178 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z5838 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6955,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4762 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,Z5306,Z1187,Z1187⟩,⟨Z2251,Z6136,Z2251,Z2251⟩,⟨Z3451,Z7198,Z3451,Z3451⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1535 126),(R (R Z5610 u48 48) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7554,Z3708,Z3708⟩⟩,⟨⟨Z703,(R (R Z5037 u48 48) u112 112),Z703,Z703⟩,⟨Z1754,(R Z5726 u102 102),Z1754,Z1754⟩,⟨Z2868,(R (R Z6777 u52 52) u116 116),Z2868,Z2868⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4567,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5956,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6990 u52 52) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4820 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5531,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2310,(R Z6196 u28 28),Z2310,Z2310⟩,⟨Z3522,(R (R Z7290 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z550,Z4969,Z550,Z550⟩,⟨(R u91 Z1590 91),(R Z5653 u102 102),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2611,Z6524,Z2611,Z2611⟩,⟨Z3775,(R Z7648 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5063 u84 84),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R Z1816 u107 107),(R Z5752 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2946 57),(R (R Z6827 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5263 u102 102),Z1108,Z1108⟩,⟨Z2145,Z6020,Z2145,Z2145⟩,⟨Z3321,(R (R Z7066 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4854 u76 76) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1376 91),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2346,Z6268,Z2346,Z2346⟩,⟨Z3591,Z7408,Z3591,Z3591⟩⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨(R Z1654 u128 128),(R Z5672 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2662 u116 116),Z6614,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3824,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z856 65),(R Z5119 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4231⟩⟩,⟨⟨⟨Z163,Z4688,Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5285 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6080,Z2177,Z2177⟩,⟨Z3384,(R (R Z7116 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R Z5582 u117 117),Z1464,Z1464⟩,⟨Z2418,Z6356,Z2418,Z2418⟩,⟨Z3644,Z7508,Z3644,Z3644⟩⟩,⟨⟨(R Z677 u30 30),Z5015,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),Z6719,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7823 u104 104),Z3873,Z3873⟩⟩,⟨⟨(R Z915 u90 90),(R Z5151 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z5803 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3055 121),(R Z6912 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4394 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4523 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5189 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3182 62),(R (R Z6969 u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z265,(R (R Z4773 u76 76) u102 102),Z265,Z265⟩,⟨(R Z1205 u56 56),Z5509,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2258,(R Z6152 u104 104),Z2258,Z2258⟩,⟨Z3458,Z7209,Z3458,Z3458⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4926 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,⟨Z3715,(R (R Z7562 u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),Z5042,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u102 102),(R (R (R Z5732 u48 48) u102 102) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6789,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5247 u102 102),Z1077,Z1077⟩,⟨(R u57 Z2091 57),Z5968,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3232 u64 64),Z7016,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5535 u48 48) u102 102) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R Z6216 u104 104),Z2320,Z2320⟩,⟨Z3530,Z7303,Z3530,Z3530⟩⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨(R Z1603 u79 79),(R Z5657 u102 102),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2632,(R Z6560 u28 28),Z2632,Z2632⟩,⟨Z3782,(R (R Z7683 u52 52) u116 116),Z3782,Z3782⟩⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨Z1820,(R Z5759 u107 107),Z1820,Z1820⟩,⟨(R u121 Z2950 121),(R Z6844 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4651 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5268 u107 107),Z1119,Z1119⟩,⟨Z2154,Z6030,Z2154,Z2154⟩,⟨Z3333,(R Z7072 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),(R Z4862 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1385 91),Z5560,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u62 Z2356 62),Z6284,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3596,(R Z7449 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z647 u79 79),Z4996,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1658 u128 128),(R (R Z5680 u48 48) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2729,(R (R Z6648 u52 52) u116 116),Z2729,Z2729⟩,⟨Z3835,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u26 Z873 26),(R Z5125 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5785 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4248⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4720 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z5290,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z6100,Z2188,Z2188⟩,⟨Z3390,(R (R Z7143 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4888 u48 48) u76 76) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5591 u48 48) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,Z6380,Z2441,Z2441⟩,⟨Z3656,Z7518,Z3656,Z3656⟩⟩,⟨⟨Z681,Z5020,Z681,Z681⟩,⟨Z1720,(R (R Z5708 u102 102) u107 107),Z1720,Z1720⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6726 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3877,(R (R Z7832 u52 52) u116 116),Z3877,Z3877⟩⟩,⟨⟨Z924,(R Z5156 u84 84),Z924,Z924⟩,⟨Z1931,(R (R Z5817 u48 48) u112 112),Z1931,Z1931⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6926,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4528 u48 48) u102 102) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,Z5227,Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R (R (R Z5849 u48 48) u112 112) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z270,(R (R (R Z4777 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨Z1222,(R Z5521 u102 102),Z1222,Z1222⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z6162 u52 52) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3498,(R Z7253 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4930 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1568,(R (R Z5632 u48 48) u112 112),Z1568,Z1568⟩,⟨(R (R Z2584 u52 52) u58 58),Z6472,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3733,Z7584,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z720 7),(R Z5047 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R (R (R Z5737 u48 48) u102 102) u112 112),Z1773,Z1773⟩,⟨(R u57 Z2938 57),Z6800,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4617 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5252,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z5984,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3256,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z332 71),(R Z4839 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5542 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨Z3547,(R Z7333 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z572 u28 28),Z4979,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5662 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6576,Z2651,Z2651⟩,⟨Z3789,(R (R Z7710 u52 52) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5104 u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5767,Z1827,Z1827⟩,⟨(R u121 Z2954 121),(R Z6858 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z5272,Z1125,Z1125⟩,⟨(R Z2161 u58 58),Z6040,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3353,(R (R Z7080 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1390 91),Z5565,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u62 Z2368 62),(R Z6311 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3614,(R (R Z7472 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z652,(R Z5006 u102 102),Z652,Z652⟩,⟨(R u65 Z1689 65),Z5685,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2741,(R (R Z6668 u52 52) u116 116),Z2741,Z2741⟩,⟨Z3859,(R (R Z7780 u52 52) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1879,(R Z5791 u107 107),Z1879,Z1879⟩,⟨(R u57 Z3020 57),(R Z6896 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4380 u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4740 u76 76) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5296 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z6110,Z2210,Z2210⟩,⟨Z3425,(R (R Z7156 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z4897 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5598 u102 102),Z1487,Z1487⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R Z6396 u52 52) u116 116),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3674,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z685,(R (R Z5025 u107 107) u117 117),Z685,Z685⟩,⟨Z1727,(R (R Z5713 u102 102) u117 117),Z1727,Z1727⟩,⟨Z2840,Z6744,Z2840,Z2840⟩,⟨Z3881,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5163 u84 84) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1942,(R (R Z5822 u48 48) u112 112),Z1942,Z1942⟩,⟨(R (R Z3118 u116 116) u128 128),Z6931,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4443 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z5833 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6942,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4756 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5302,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6124,Z2245,Z2245⟩,⟨Z3443,(R (R Z7172 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4910 u84 84) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1498,(R (R Z5604 u102 102) u117 117),Z1498,Z1498⟩,⟨(R u57 Z2518 57),Z6424,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z7548,Z3690,Z3690⟩⟩,⟨⟨Z700,Z5034,Z700,Z700⟩,⟨Z1741,(R (R Z5723 u102 102) u107 107),Z1741,Z1741⟩,⟨(R u120 Z2858 120),Z6760,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4551 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨(R Z2052 u48 48),(R Z5865 u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3207 126),(R Z6982 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4815 u76 76) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,Z5526,Z1235,Z1235⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3515,(R Z7278 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4936,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1583,(R Z5639 u117 117),Z1583,Z1583⟩,⟨(R Z2607 u116 116),(R Z6496 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,(R Z7633 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z770,(R Z5060 u84 84),Z770,Z770⟩,⟨(R Z1813 u107 107),(R (R Z5743 u102 102) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2943 57),Z6814,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4627,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5260 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z6008,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u128 128),Z7056,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),Z5549,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨Z3569,(R (R Z7375 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z623,(R (R Z4984 u48 48) u112 112),Z623,Z623⟩,⟨Z1643,Z5667,Z1643,Z1643⟩,⟨Z2659,(R (R Z6596 u52 52) u116 116),Z2659,Z2659⟩,⟨Z3808,(R Z7737 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5111 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R (R Z5773 u48 48) u112 112),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2959 121),(R (R Z6872 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4224⟩⟩,⟨⟨⟨Z160,(R (R Z4670 u48 48) u112 112),Z160,Z160⟩,⟨(R u7 Z1135 7),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨Z3378,(R (R Z7105 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R Z4877 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5571 u48 48) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3633,(R (R Z7499 u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z667,(R Z5012 u107 107),Z667,Z667⟩,⟨(R u65 Z1700 65),(R (R Z5692 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),(R (R Z6704 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5146 u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z3045 121),Z6906,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5181 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R (R Z5839 u48 48) u112 112) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6956,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5308 u117 117),Z1193,Z1193⟩,⟨Z2252,Z6142,Z2252,Z2252⟩,⟨Z3452,(R (R Z7200 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z462,(R Z4915 u84 84),Z462,Z462⟩,⟨(R u126 Z1536 126),Z5611,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2547 121),(R (R Z6444 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R (R Z7555 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z704,(R (R (R Z5038 u48 48) u112 112) u117 117),Z704,Z704⟩,⟨Z1758,(R Z5727 u102 102),Z1758,Z1758⟩,⟨(R Z2877 u117 117),(R Z6783 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4575 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),Z5242,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z3211,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4822 u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5532 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2316,Z6200,Z2316,Z2316⟩,⟨Z3524,(R (R Z7292 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z551,(R Z4970 u107 107),Z551,Z551⟩,⟨(R u91 Z1592 91),(R (R Z5654 u102 102) u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2612 u116 116),(R (R Z6527 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3776,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z5064 u84 84) u107 107),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R Z1817 u107 107),(R (R (R Z5754 u48 48) u107 107) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4646,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R (R Z5264 u102 102) u117 117),Z1112,Z1112⟩,⟨Z2147,(R (R Z6022 u52 52) u116 116),Z2147,Z2147⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1378 91),(R (R Z5555 u107 107) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2347,Z6270,Z2347,Z2347⟩,⟨Z3593,(R (R Z7409 u52 52) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z635,Z4990,Z635,Z635⟩,⟨(R Z1655 u128 128),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2663 u116 116),Z6632,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3825,(R Z7755 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z859,(R (R (R Z5120 u48 48) u84 84) u112 112),Z859,Z859⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨(R u121 Z2963 121),(R (R Z6881 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4233⟩⟩,⟨⟨⟨Z164,Z4691,Z164,Z164⟩,⟨(R u7 Z1145 7),Z5286,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z6084 u104 104),Z2183,Z2183⟩,⟨Z3385,Z7124,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5583 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2425 u48 48),Z6360,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3645,Z7509,Z3645,Z3645⟩⟩,⟨⟨(R Z678 u30 30),Z5016,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1712,(R Z5703 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2790 62),Z6720,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3874,Z3874⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5152 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R Z5806 u107 107),Z1925,Z1925⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6920,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R (R Z4395 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4524 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z5192 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1997 7),(R (R Z5845 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),(R Z6972 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z267,(R Z4774 u76 76),Z267,Z267⟩,⟨(R Z1206 u56 56),(R (R Z5514 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,Z6154,Z2262,Z2262⟩,⟨Z3469,Z7212,Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),Z4927,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u90 90),(R (R Z5625 u48 48) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2579,Z6460,Z2579,Z2579⟩,⟨Z3716,(R (R Z7564 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z714 7),(R Z5043 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u102 102),(R (R (R Z5733 u48 48) u102 102) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6791 u52 52) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5972,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3233 u64 64),(R (R Z7020 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4832 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5536 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,Z6224,Z2321,Z2321⟩,⟨Z3531,(R (R Z7305 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z559,(R Z4975 u117 117),Z559,Z559⟩,⟨Z1606,(R Z5658 u102 102),Z1606,Z1606⟩,⟨(R Z2634 u52 52),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R (R Z7685 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z5761 u48 48) u112 112),Z1822,Z1822⟩,⟨(R u121 Z2951 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4654 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5269,Z1121,Z1121⟩,⟨(R Z2157 u58 58),Z6032,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3337,Z7074,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1386 91),Z5561,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 Z2358 62),(R (R Z6288 u52 52) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3610,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z649 u79 79),Z5001,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1659,Z5681,Z1659,Z1659⟩,⟨Z2735,Z6652,Z2735,Z2735⟩,⟨Z3840,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5127 u84 84) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5788,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6893,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4251⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4733 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5292 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z424 65),(R Z4889 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R Z5594 u117 117),Z1479,Z1479⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6386,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3663,Z7519,Z3663,Z3663⟩⟩,⟨⟨Z682,(R Z5021 u107 107),Z682,Z682⟩,⟨Z1723,(R (R (R Z5710 u48 48) u102 102) u112 112),Z1723,Z1723⟩,⟨(R u126 Z2816 126),(R (R Z6729 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,(R (R (R Z7835 u52 52) u104 104) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5157 u84 84) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1933,(R (R Z5818 u48 48) u112 112),Z1933,Z1933⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6928,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4531 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5228 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R (R Z5852 u48 48) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),Z6978,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z285,(R Z4778 u76 76),Z285,Z285⟩,⟨(R u120 Z1223 120),Z5522,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z6164 u52 52) u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3501,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4931,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1569,(R (R Z5633 u48 48) u112 112),Z1569,Z1569⟩,⟨(R Z2585 u58 58),(R Z6476 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3735,(R (R Z7586 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z722 7),(R Z5052 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R Z5738 u102 102),Z1787,Z1787⟩,⟨(R u57 Z2939 57),Z6802,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4619 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R Z5254 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R (R Z7032 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5543,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6236,Z2332,Z2332⟩,⟨Z3563,Z7334,Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z4980 u102 102),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3801,(R (R Z7716 u52 52) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5106 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R (R Z5768 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5273 u117 117),Z1126,Z1126⟩,⟨(R Z2162 u58 58),Z6048,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4870 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1391 91),(R (R Z5566 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2380 126),(R Z6312 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3615,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z653,(R Z5007 u102 102),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5687 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2743,Z6672,Z2743,Z2743⟩,⟨Z3860,(R (R Z7794 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5140 u84 84) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1888,(R (R Z5792 u107 107) u117 117),Z1888,Z1888⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4383⟩⟩,⟨⟨⟨Z194,(R (R (R Z4744 u48 48) u76 76) u112 112),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R Z5297 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6112,Z2212,Z2212⟩,⟨Z3427,(R Z7158 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4899 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5599 u102 102) u107 107),Z1490,Z1490⟩,⟨(R (R Z2453 u79 79) u107 107),Z6400,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3675,(R Z7530 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z686,(R Z5027 u107 107),Z686,Z686⟩,⟨Z1729,(R Z5715 u102 102),Z1729,Z1729⟩,⟨(R Z2848 u56 56),(R (R Z6746 u52 52) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3882,(R (R (R Z7846 u52 52) u104 104) u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1945,Z5823,Z1945,Z1945⟩,⟨(R (R Z3119 u116 116) u128 128),Z6932,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29465 ok29465)
