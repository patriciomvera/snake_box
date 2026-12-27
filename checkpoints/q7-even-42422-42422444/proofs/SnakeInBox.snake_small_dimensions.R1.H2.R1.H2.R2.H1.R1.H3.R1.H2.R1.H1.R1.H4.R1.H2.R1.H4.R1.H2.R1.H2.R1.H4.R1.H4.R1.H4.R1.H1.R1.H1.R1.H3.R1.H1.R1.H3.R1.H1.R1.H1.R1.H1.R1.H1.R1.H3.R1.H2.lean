import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026922976333217803) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 8855274923874838855732) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 1103475377529241626) (lf 106115691389089) (lf 106115691389089)) (node (lf 134155788124324) (lf 7010483406417541988374) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 95118293082253) (lf 6862963498122637312024) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 1026937269984591926) (lf 12148056227) (lf 12148056227)) (node (lf 7047159877) (lf 7674512142180183867400) (lf 7047159877) (lf 7047159877)) (node (lf 141303419117745) (lf 7674638256163890004000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 8855446045267516456984) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 954868682575216704) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 6124985642184786214924) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 936839988938145830) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 1026906485403975708) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824083) (lf 9150621008329054142554) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 891789699013197836) (lf 50033282596890) (lf 50033282596890)) (node (lf 3219847) (lf 882809987549134910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 1035940071326973963) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 8043735278220454035508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1103489671985922086) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 1071957876451164182) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 8486313005409049673752) (lf 385035) (lf 385035)) (node (lf 1368103) (lf 1035953265466703926) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 6051252706886319079432) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 855771897110446112) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 7084360458003596869660) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 9150666030031676768320) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 936842186887659562) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 864785690750533676) (lf 87421711769747) (lf 87421711769747)) (node (lf 279253416822489110) (lf 1035953267077333092) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 15101321435) (lf 675621314945531924) (lf 15101321435) (lf 15101321435)) (node (lf 918820090991050763) (lf 909834882774548548) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 10000375941) (lf 1026943869403299936) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454617) (lf 9150593965840568942644) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289283) (lf 16443179096) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040681643) (lf 7231889373497756303386) (lf 16040681643) (lf 16040681643))) (node (node (lf 1140957193) (lf 8043618169236979400728) (lf 1140957193) (lf 1140957193)) (node (lf 12416589989) (lf 9150449853951027707962) (lf 12416589989) (lf 12416589989)) (node (lf 114362968260804) (lf 101164197281800) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523800679) (lf 792723700276658212) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822122132367603810436) (lf 7084387479601361141788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 9150611993433217990732) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 7453205258689818394636) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 936845486496284720) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 7822338316140471222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293658) (lf 1103489669972656136) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332220182560) (lf 828753600833699860) (lf 53332220182560) (lf 53332220182560)) (node (lf 981879282806915083) (lf 999913472794493008) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 9739988966106397196292) (lf 1117024657037197323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 1035930175722176566) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 134704133898320) (lf 15503777987) (lf 15503777987)) (node (lf 132507192058031) (lf 882790195266093082) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 8412634115505134338072) (lf 14026940553) (lf 14026940553)) (node (lf 11745468587) (lf 8486529196882861523002) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 891787498916200456) (lf 14966989007) (lf 14966989007)) (node (lf 140754200461496) (lf 882806693175001126) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13745439023113) (lf 8412670146501176623132) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833297) (lf 8855464092651374805076) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568218308758) (lf 7674638245168773726220) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178801) (lf 107764488405060) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 9150620983040286703660) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956087) (lf 1103469879568367636) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7453367392674450538516) (lf 15369789603) (lf 15369789603)) (lf 1116991671687872523)))) (node (node (node (node (lf 155659) (lf 102263037575179) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 8043645206227906461748) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 1103490771094913056) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 720658410730946582) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479093893) (lf 8264916047727113371672) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229436579) (lf 116556688949302) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352457) (lf 6051207670890045292552) (lf 5973352457) (lf 5973352457)) (node (lf 1153054011731607728) (lf 855785095008075808) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7748434236364146507923) (lf 8855464059666025971736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 8855419045659984740416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 7010429357724455305228) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178761) (lf 1071947978162110502) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 9150666010240467468316) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557179412) (lf 1117012562812010586) (lf 3557179412) (lf 3557179412)) (node (lf 120410684874907) (lf 8191264172823892541452) (lf 120410684874907) (lf 120410684874907)) (node (lf 981868287690473483) (lf 8781541996272953114686) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 872488965) (lf 1008922871206674439) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 8855392017465150701620) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 134701583630378) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 8191291199919214952470) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 837753097467379736) (lf 1187975) (lf 1187975)) (node (lf 10847144912193109417990) (lf 1080990361923141686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 7674566185375712411656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 882793494874718240) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 8265096220299510841420) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 6493947545257412608012) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 936849889374634032) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 1026915279751790636) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 9150666050922397696102) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 828750302298767380) (lf 15101321375) (lf 15101321375)) (node (lf 1026906483658555403) (lf 936856481612562500) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13221666949) (lf 1080987063388209163) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 9150611980239078457396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289221) (lf 1103489673596534846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15973564586) (lf 765696606027989018) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731785) (lf 837753102030815256) (lf 2214731785) (lf 2214731785)) (node (lf 828759099600830600) (lf 9150503897146556252218) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968211596) (lf 7231979435594699227144) (lf 114362968211596) (lf 114362968211596)) (node (lf 2040055) (lf 7231979450987862016036) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309060) (lf 7822284264148849655836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124835161333678096) (lf 9150666036628746534988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 134154714382484) (lf 738667310608580620) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227941) (lf 882809992917844030) (lf 3227941) (lf 3227941))) (node (node (lf 144131132739452940) (lf 9150539918246993887276) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105015911276699) (lf 134699302060040) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345375905) (lf 828755799856988180) (lf 141302345375905) (lf 141302345375905)) (node (lf 1080958476085461003) (lf 122052770775128) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 684626317392527492) (lf 702645108377616408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013887651) (lf 981890277923356726) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 134705073422430) (lf 5973270597) (lf 5973270597)) (node (lf 1974385) (lf 8191291202118238208026) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 8265096191712208519192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550791339) (lf 1035930177333149754) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 909801898499457032) (lf 16040714443) (lf 16040714443)) (node (lf 69826908110942) (lf 101166210547750) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 48929945346057) (lf 954848891365916700) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607889) (lf 1035944470984310868) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 909828289194442764) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 864790088797044788) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 1103478675661520916) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859779) (lf 7674755343157132083220) (lf 1859779) (lf 1859779)) (lf 116553870131211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8855301945472603127860) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 1103475378200330276) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 738672808166719510) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 810731499434704920) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12148056197) (lf 1080983764853276726) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 7674521149379438624776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 101165807894560) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 9150620972045170425880) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634421388) (lf 8855446067257749012544) (lf 96768634421388) (lf 96768634421388)) (node (lf 8855446076609906966672) (lf 7674512144379207122956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293449) (lf 101166479114282) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278472) (lf 7822230229749414133804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973740181) (lf 1026943868799320160) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410617757850) (lf 936825695286984716) (lf 120410617757850) (lf 120410617757850)) (node (lf 1116976278524854279) (lf 8781587032269226901566) (lf 1116976278524854279) (lf 1116976278524854279)))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 8412697181293080428596) (lf 88521223381137) (lf 88521223381137)) (node (lf 8338874188302428700867) (lf 1103490772168654896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161895) (lf 6272613645666841002010) (lf 7584161895) (lf 7584161895))) (node (node (lf 1302663) (lf 981868287690719256) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 131949851967542) (lf 15503581351) (lf 15503581351)) (node (lf 43985633099844) (lf 828753600028393480) (lf 43985633099844) (lf 43985633099844)) (node (lf 2040053) (lf 8191291205416773091360) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190661) (lf 810733703289798684) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 9150539935839179931724) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 7453178237092054122508) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277079) (lf 7453340386469849055280) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 8264979109117012951084) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 1103458883646619656) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 7674566191972782178324) (lf 1843297) (lf 1843297)) (node (lf 1116978478555529244) (lf 936857580050448454) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 188423) (lf 123153758814219) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 1035926878798266420) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1103496271069052996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 855785094605422618) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 8265006119719660945432) (lf 5436088337) (lf 5436088337)) (node (lf 101166882275464) (lf 9150539925943575281722) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 855758702970912776) (lf 5302214727) (lf 5302214727)) (node (lf 66528373178456) (lf 882795692824231972) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10256632915856673923078) (lf 8855301932278463594524) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953460911) (lf 9150566961834990714964) (lf 12953460911) (lf 12953460911)) (node (lf 14966907031) (lf 8781397853597086302220) (lf 14966907031) (lf 14966907031)) (node (lf 3227943) (lf 104465953390654) (lf 3227943) (lf 3227943))) (node (node (lf 17594132365324) (lf 981879285223211052) (lf 17594132365324) (lf 17594132365324)) (node (lf 104466155454618) (lf 1103472078054785036) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564843680) (lf 855785094202769428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 837768490630152203))) (node (node (node (lf 614411) (lf 8264843990133075312664) (lf 614411) (lf 614411)) (node (lf 29140078338083) (lf 1116998268757737526) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047094343) (lf 5903588682303826657288) (lf 7047094343) (lf 7047094343)) (node (lf 62129454063665) (lf 7010501426313609642016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 9150539907251877609496) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131685) (lf 8412634137495366893632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 999873890375893000) (lf 1712209) (lf 1712209)) (node (lf 17249018097) (lf 7231979452087373643814) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233353) (lf 8412724189696705167388) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959857203) (lf 8412724223781565628506) (lf 3959857203) (lf 3959857203)) (node (lf 6510288921) (lf 7305766414088694906892) (lf 6510288921) (lf 6510288921)) (node (lf 3211615) (lf 1071971072872398928) (lf 3211615) (lf 3211615))) (node (node (lf 4228112411) (lf 1026919677798301748) (lf 4228112411) (lf 4228112411)) (node (lf 105565935485086) (lf 1103490770289606676) (lf 105565935485086) (lf 105565935485086)) (node (lf 57181383442500) (lf 8781587009179482718228) (lf 57181383442500) (lf 57181383442500)) (lf 126450682740747)))) (node (node (node (node (lf 1597573) (lf 1116998269764829248) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 8412634130898297126964) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 1103496268921569316) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805726941351) (lf 855785094336987158) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 7822230218754297856024) (lf 139275) (lf 139275)) (node (lf 125906229502117) (lf 1035951066443415606) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 828747002958528520) (lf 120410282221763) (lf 120410282221763)) (node (lf 64877763379250) (lf 7305766425083811184672) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 83417800140907063963435012) (lf 1116976278928293912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 9150611986836148224064) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 8191210146121038413866) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 8855247897879028072492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098979476296319124) (lf 1080987064327864416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701903) (lf 5903633724897170210836) (lf 69825498701903) (lf 69825498701903)) (node (lf 810733698323546123) (lf 7674737355146901635140) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 9463472261) (lf 1035947767908483083) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938193) (lf 981883683269722164) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704884293) (lf 134702926594110) (lf 5704884293) (lf 5704884293)) (node (lf 8121032805) (lf 720660608680460314) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695903) (lf 1080947480969265176) (lf 1695903) (lf 1695903)) (node (lf 11208532105) (lf 8265006138411358617658) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 882806691161735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 1071944679627227168) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 981870486713974812) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 9150593979034708475980) (lf 16040583343) (lf 16040583343)) (node (lf 48384216547348) (lf 8781343810401557757964) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195163) (lf 891809489148756016) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952629915) (lf 8043645201829859950636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1116998273120764056) (lf 1103472077786349576) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 53332287299617) (lf 6493992585651732906004) (lf 53332287299617) (lf 53332287299617)) (node (lf 94561624227851) (lf 999907975907491910) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 1237127) (lf 125352782102539) (lf 1237127) (lf 1237127)) (node (lf 3422904355) (lf 954865381221548086) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276964839556) (lf 134703462678598) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194343) (lf 7231979445490303877146) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 9150449835259330035736) (lf 11879456909) (lf 11879456909)) (node (lf 10994466657705893576714) (lf 8486511182484352008250) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 882780299661443080) (lf 7449731143) (lf 7449731143)) (node (lf 141303956299961) (lf 828755801064947750) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671546515) (lf 8412634117704157593628) (lf 10671546515) (lf 10671546515)) (node (lf 11879686289) (lf 8855446078252865290324) (lf 11879686289) (lf 11879686289)) (node (lf 122059885166742) (lf 7453250294686092181516) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162411) (lf 909834889216999492) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1103496267310956556) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 101165002719252) (lf 6778806339) (lf 6778806339)) (lf 1026919677798285323))) (node (node (node (lf 81000833945388945089052676) (lf 9150287705672744402968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773132750418740527108) (lf 1035940071326974006) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047012361) (lf 5534689829625983565832) (lf 7047012361) (lf 7047012361)) (node (lf 62129386946608) (lf 747685506053357600) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10134659219) (lf 9150566928849641881624) (lf 10134659219) (lf 10134659219)) (node (lf 26391299309604) (lf 8412670166292385923136) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192781) (lf 5534689831825006821388) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952513) (lf 8191246172719034187814) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122774184073) (lf 1008892086894460956) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 8486529214475047567450) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 855760901994168332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 130854232637544) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 7084387492795500675124) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 1103489670912180246) (lf 4362584112) (lf 4362584112)) (node (lf 125909316706469) (lf 6272586621870053474326) (lf 125909316706469) (lf 125909316706469)) (lf 864793387331960843))))) (node (node (node (node (node (lf 155653) (lf 1035930175722176523) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 9150422829054728552500) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 1103492969715548186) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 7674566193072293806102) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 7084324427007554584600) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 1035944469373550646) (lf 15369281699) (lf 15369281699)) (node (lf 5973254153) (lf 666607517547266056) (lf 5973254153) (lf 5973254153)) (node (lf 140753663541456) (lf 792721501253402656) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 9150593950447406153752) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 8265123235300205346880) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 6272559594774731063308) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 8781587019075087368230) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 8855473069064303984668) (lf 88520954912905) (lf 88520954912905)) (node (lf 837768498751226002) (lf 1035947769519194202) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245066955) (lf 8781541968785162420236) (lf 122610245066955) (lf 122610245066955)) (node (lf 774702701744422923) (lf 7674737351848366751806) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1597603) (lf 1080976068271767563) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 8265096207105371308084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 134701315194918) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 7674701301061115166742) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647179) (lf 8855247886883911794712) (lf 647179) (lf 647179)) (node (lf 56628540137507) (lf 1080989262411497526) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 828750301493461000) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 8781505950983259668512) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 7822230220953321111580) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 1080969472141819968) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 675616915825278988) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 8191291210914331230250) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 954857684640120876) (lf 102815008792731) (lf 102815008792731)) (node (lf 531458844581576742) (lf 9150666049822886068324) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123710025195727) (lf 7010456383720266088468) (lf 123710025195727) (lf 123710025195727)) (node (lf 954848888546885643) (lf 909834883848290372) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 11074117765) (lf 1026943867054456843) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 1008905281033994292) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 134705074077790) (lf 125907840311491) (lf 125907840311491)) (node (lf 15235375275) (lf 7674611231267590848538) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731789) (lf 8264979098121896673304) (lf 2214731789) (lf 2214731789)) (node (lf 11879620745) (lf 7822338323837052616762) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 999900281473581064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 792723701350400036) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309074) (lf 8264979100320919928860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446929) (lf 1026932873683042380) (lf 62126769446929) (lf 62126769446929)) (node (lf 134154714497220) (lf 720652912099065868) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244321) (lf 96764003287088) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820228122) (lf 1103490769484300296) (lf 34088820228122) (lf 34088820228122)) (node (lf 141302345490641) (lf 7010510426915794632724) (lf 141302345490641) (lf 141302345490641)) (node (lf 1008900880973791243) (lf 114356189331536) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 9731907717) (lf 131949851967499) (lf 9731907717) (lf 9731907717)) (node (lf 11476983971) (lf 1080966172666970166) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1103512764549021776) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 882790196339834906) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 8855355973274968883224) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 9150611983537613340730) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 891787499989942280) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 891813892429758502) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 8486457122796149047324) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460881) (lf 9150611997831264501844) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 792710506137124876) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 936857586492899398) (lf 3211569) (lf 3211569))) (node (node (lf 87971467526284) (lf 9150666019036560490540) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823216705591) (lf 1103472078591655956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 7674728321559367811092) (lf 1892579) (lf 1892579)) (lf 98964502642699)))) (node (node (node (node (lf 286731) (lf 918839882200645643) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 8265006135112823734324) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 134700912541728) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 6272631657866327261206) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552835717) (lf 8412490000317058220056) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148121765) (lf 1008926169741606966) (lf 12148121765) (lf 12148121765)) (node (lf 7047094281) (lf 6493929528659879837704) (lf 7047094281) (lf 7047094281)) (node (lf 140753663295664) (lf 882806692772347936) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1220629) (lf 9150611964845915668504) (lf 1220629) (lf 1220629)) (node (lf 96768634470564) (lf 9150566950839874437184) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080987069898670284) (lf 7231790286609372577804) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211529) (lf 792726998811541546) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 1116978477951549468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140413874196) (lf 8486529217773582450784) (lf 29140413874196) (lf 29140413874196)) (node (lf 122060489244874) (lf 909804097522712588) (lf 122060489244874) (lf 122060489244874)) (node (lf 1008889885857349643) (lf 936853182003937342) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 1409359877) (lf 1008922873824018516) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 9150539922645040398388) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235342531) (lf 134701583761450) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 936831192845123606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 864774695634255896) (lf 1302673) (lf 1302673)) (node (lf 88859811120685952352403462) (lf 1117019159478976566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 720650713075810312) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 8486313007608072929308) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819243183) (lf 8412670172889455689804) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 101166881636400) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 1116987273641377836) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703129) (lf 1080990362862747750) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967070927) (lf 7010483405318030360596) (lf 14967070927) (lf 14967070927)) (node (lf 1035913683047514123) (lf 8781587035567761784900) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 13221798021) (lf 1117015861950873696) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 1026919679543509044) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 134702925807678) (lf 125907840311429) (lf 125907840311429)) (node (lf 15168258218) (lf 7674638252865355120666) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 7527136356769936703512) (lf 3288473609) (lf 3288473609)) (node (lf 101166882275492) (lf 918836587021303866) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7305766411889671651336) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 7674701308757696561188) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 1117004866230616140) (lf 11879702701) (lf 11879702701)) (node (lf 14967005383) (lf 738667311682322444) (lf 14967005383) (lf 14967005383)) (node (lf 3309861) (lf 891817192172601406) (lf 3309861) (lf 3309861))) (node (node (lf 17594132414484) (lf 954857687458938924) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911211163) (lf 1103512759717183496) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589668560) (lf 7010528441314304147476) (lf 140752589668560) (lf 140752589668560)) (node (lf 1116987273641295883) (lf 130849266532440) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 106507) (lf 7084252369413516525592) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 1008911876090232886) (lf 15235113123) (lf 15235113123)) (node (lf 7047012421) (lf 134706147213416) (lf 7047012421) (lf 7047012421)) (node (lf 62129856913489) (lf 936833391868379162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 12550758563) (lf 9150666026733141884986) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 936823495189987336) (lf 14966972615) (lf 14966972615)) (node (lf 69826908110910) (lf 999900283486847014) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 18143619751945) (lf 8265123215508996046876) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 9150666041026793046100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385241) (lf 101164465717260) (lf 5973385241) (lf 5973385241)) (node (lf 3162439) (lf 111063023157322) (lf 3162439) (lf 3162439))) (node (node (lf 4228128799) (lf 954862082686631988) (lf 4228128799) (lf 4228128799)) (node (lf 105565935583406) (lf 134702523645972) (lf 105565935583406) (lf 105565935583406)) (node (lf 1859747) (lf 936830092259754004) (lf 1859747) (lf 1859747)) (lf 119852807667723)))) (node (node (node (node (lf 1106053) (lf 1026926274868150283) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 9150449850652492824628) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119024) (lf 1103478676735262756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 828753600967917590) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891648401540) (lf 6862999526919656341528) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369412773) (lf 1117012562409111606) (lf 15369412773) (lf 15369412773)) (node (lf 113813212455107) (lf 675614716802023432) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 101165808025632) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 1035911485635477528) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 666609716570521612) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195149) (lf 7231979454286396899370) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635262088) (lf 8043591158634331406380) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 99517816152213) (lf 8855473106447699329120) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 8781587004781436207116) (lf 1826911) (lf 1826911)) (node (lf 1116976279532273688) (lf 999903577189843006) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630618117) (lf 1117009263874179083) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 8486484157588052852788) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 1103496269726875696) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 7010483408616565243930) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433735) (lf 1008889885857595416) (lf 1433735) (lf 1433735)) (node (lf 1035923583015338118) (lf 136347898544182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099788) (lf 747672310840082440) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007269) (lf 936836690403262496) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 837755296490635292) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452267) (lf 954875279644983372) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 7674539165976971395084) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293463) (lf 855780693203468336) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 9150422824656682041388) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1103463281693196296) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 720657310145576980) (lf 53332690018385) (lf 53332690018385)) (node (lf 1116978477548142603) (lf 936857581124190278) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 319495) (lf 1035953265466703883) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 9150666023434607001652) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 134703328460868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291535) (lf 882806692369694746) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 8412580072309605793816) (lf 5436219409) (lf 5436219409)) (node (lf 101166882259080) (lf 954865384040333370) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (node (lf 8121139304) (lf 909817290588504100) (lf 8121139304) (lf 8121139304))) (node (node (lf 10256632915856606773254) (lf 9150449837458353291292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686383) (lf 981901275455766612) (lf 16174686383) (lf 16174686383)) (node (lf 16577716375) (lf 7010528436916257636364) (lf 16577716375) (lf 16577716375)) (node (lf 3260711) (lf 999903583229689918) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 8412724198492798189612) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 1103475376589717516) (lf 104466155389082) (lf 104466155389082)) (node (lf 140752589553824) (lf 882806691967041556) (lf 140752589553824) (lf 140752589553824)) (lf 864790088797028363))) (node (node (node (lf 1155085) (lf 8412417942723020161048) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 105561572507702) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 6272523563778688778248) (lf 5436399625) (lf 5436399625)) (node (lf 62129789796432) (lf 738678305724858400) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5570207763) (lf 954846692342661144) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131661) (lf 9150503900445091135552) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 74773770731528) (lf 6510223439) (lf 6510223439)) (node (lf 17249018081) (lf 7305766428382346068006) (lf 17249018081) (lf 17249018081))) (node (node (lf 396334361072549908) (lf 8486511165991677591580) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 3557187619) (lf 8855446081551400173658) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 7453340366678639755276) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 122058139484248) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1080962874132054068) (lf 6375596059) (lf 6375596059)) (node (lf 105015844126878) (lf 134700107235348) (lf 105015844126878) (lf 105015844126878)) (node (lf 57181383442468) (lf 81370840498196) (lf 57181383442468) (lf 57181383442468)) (lf 131948911968267)))) (node (node (node (node (lf 1335431) (lf 1116998268757737483) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 8855355988668131672116) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 134701180977188) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 936849887629803542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 8043591147639215128600) (lf 385041) (lf 385041)) (node (lf 125905692565637) (lf 1080987063388209206) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 7231817306008113594376) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 7674701306558673305632) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 9150359765465805717532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 1026926276613275712) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 6051207673089068548108) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 855777394668585002) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098977826827436180) (lf 1117015861346893920) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701855) (lf 828744804740546580) (lf 69825498701855) (lf 69825498701855)) (node (lf 85765531074571) (lf 891820484265033796) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 10000343173) (lf 1080983764853276683) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 8412724202890844700724) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778626117) (lf 134703329247300) (lf 6778626117) (lf 6778626117)) (node (lf 8121098345) (lf 828753601236353050) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695919) (lf 1116976278525100056) (lf 1695919) (lf 1695919)) (node (lf 12416589991) (lf 8412580091001303466042) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 891813890416492552) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136348821) (lf 1026906483658768412) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 1008918475173527628) (lf 1450033) (lf 1450033)) (node (lf 396363501956268052) (lf 7010483400919983849484) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3244315) (lf 891809490222497840) (lf 3244315) (lf 3244315))) (node (node (lf 981886983818403986) (lf 8855301941074556616748) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1103473177297993736) (lf 1531963) (lf 1531963)) (node (lf 53332622901328) (lf 828752501322055700) (lf 53332622901328) (lf 53332622901328)) (node (lf 837764092583575563) (lf 8781650087062056714310) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1368199) (lf 1080990361923141643) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 981886979388424246) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 134703462809670) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 7674701303260138422298) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 864774699795087384) (lf 14026940557) (lf 14026940557)) (node (lf 10994520702001000833034) (lf 8855446063959214129210) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449862223) (lf 8191237149027105013768) (lf 7449862223) (lf 7449862223)) (node (lf 140754200477940) (lf 828759099599880230) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 711652314142883974) (lf 9150503880653881835548) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686381) (lf 9150593983432754987092) (lf 16174686381) (lf 16174686381)) (node (lf 135254830104726) (lf 765688908372852748) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195179) (lf 936856486981271620) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 8855464070661142249516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 134699570364428) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 7231979442191768993812) (lf 15504023779) (lf 15504023779)) (lf 1035926877187244043))) (node (node (node (lf 81000834017446539126980612) (lf 702645113209454616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348923200854310916) (lf 1117004865827602486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352517) (lf 5682263782215928414216) (lf 5973352517) (lf 5973352517)) (node (lf 141303419363537) (lf 8781397864592202580000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403094675) (lf 981868290106933272) (lf 10403094675) (lf 10403094675)) (node (lf 26391299309580) (lf 8486457142587358347328) (lf 26391299309580) (lf 26391299309580)) (node (lf 7584096337) (lf 5682263784414951669772) (lf 7584096337) (lf 7584096337)) (node (lf 17248821441) (lf 8781541983078813581350) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 8486529180390187106332) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 8855464095949909688410) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 7453367388276404027404) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342703) (lf 7305793463174249873470) (lf 3342703) (lf 3342703))) (node (node (lf 10805829787) (lf 8043618184630142189620) (lf 10805829787) (lf 10805829787)) (node (lf 4362584096) (lf 134700241453078) (lf 4362584096) (lf 4362584096)) (node (lf 134155788370116) (lf 7010456384819777716246) (lf 134155788370116) (lf 134155788370116)) (lf 918836583665713163))))) (node (node (node (node (node (lf 286725) (lf 1080966172666970123) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 837768495193604148) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 134702523744288) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 720658409657204758) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517413499043) (lf 1080980466318344246) (lf 99517413499043) (lf 99517413499043)) (node (lf 7046995977) (lf 666607518621007880) (lf 7046995977) (lf 7046995977)) (node (lf 140753663541424) (lf 792721502327144480) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 12013756563) (lf 1008889887871205400) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 8412697187890150195264) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 6493920523659648335884) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 999890383721447462) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 9150620974244193681436) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 9150666044325327929434) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 7674755338759085572108) (lf 122610245066907) (lf 122610245066907)) (node (lf 864774695634010119) (lf 891817185730150462) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 873787397950718084) (lf 1117004865827602443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631641) (lf 8412670159695316156468) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235326147) (lf 134701315325990) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 855766398478565398) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 9150395792063801491480) (lf 647215) (lf 647215)) (node (lf 10846928735012479320070) (lf 1117018059967332406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300482) (lf 7010483398720960593928) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 7674728328156437577760) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 8043591149838238384156) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 1116998269160849472) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 6125012663782550487052) (lf 1794259) (lf 1794259)) (node (lf 3178773) (lf 936842187961401386) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 981879282806997036) (lf 120407194837147) (lf 120407194837147)) (node (lf 531458844581576726) (lf 1080989263351119972) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123710025195679) (lf 7231817312605183361044) (lf 123710025195679) (lf 123710025195679)) (node (lf 981870486713761803) (lf 936856480538820676) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 13221601413) (lf 1035951068658057312) (lf 13221601413) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 8486529193584326639668) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125908377182403) (lf 16443179112) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973761226) (lf 765696604954247194) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288473613) (lf 8412553050711841521688) (lf 3288473613) (lf 3288473613)) (node (lf 12416491657) (lf 8265060181606887161914) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 101164197412872) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986798647) (lf 855785095276511268) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 9150422815860589019164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681342992) (lf 8855473095452583051340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497172) (lf 7231862344203410636812) (lf 134154714497172) (lf 134154714497172)) (node (lf 3277089) (lf 1071953475720118320) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 8265096202707324796972) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 1103496267042521096) (lf 32438948806682) (lf 32438948806682)) (node (lf 123710025113761) (lf 7674593213570546450452) (lf 123710025113761) (lf 123710025113761)) (node (lf 1026915279751708683) (lf 1071971067906162768) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 10268778629) (lf 136347898544139) (lf 10268778629) (lf 10268778629)) (node (lf 12013854883) (lf 1116994970222805046) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 134705073340504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 7674755346455666966554) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 9150503878454858579992) (lf 14027071633) (lf 14027071633)) (node (lf 11611234467) (lf 1026922978078392378) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (node (lf 2097396) (lf 909828290939273254) (lf 2097396) (lf 2097396))) (node (node (lf 18143619768329) (lf 8855392004271011168284) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 1026937271729553492) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 792710507210866700) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 108863999901766) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 1116987274044571692) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 1103473178103300116) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 882786897804951572) (lf 15504007363) (lf 15504007363)) (lf 102258474139659)))) (node (node (node (node (lf 286739) (lf 954868679756480523) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 8412580087702768582708) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 1103503965234642976) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 6493992586751244533782) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 9150359763266782461976) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185285) (lf 1026940568519524406) (lf 11611185285) (lf 11611185285)) (node (lf 7047159817) (lf 828744803935240200) (lf 7047159817) (lf 7047159817)) (node (lf 974947) (lf 891813892027105312) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 1026904286380720152) (lf 29139004465171) (lf 29139004465171)) (node (lf 96768634470540) (lf 981890280339488832) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 7305577262904345001996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 792726999885283370) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 810742494550982700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557064724) (lf 8855464099248444571744) (lf 3557064724) (lf 3557064724)) (node (lf 122060489244826) (lf 8781559983183671934988) (lf 122060489244826) (lf 122060489244826)) (node (lf 1035911484024225803) (lf 8191291221909447508030) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 2483101701) (lf 1008922871206674443) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 954862085505450036) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 1103486374122078256) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 82470352125974) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 918817891968008216) (lf 1433745) (lf 1433745)) (node (lf 11745419427) (lf 126452293746742) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 720650714149552136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 891800693055733792) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 8855247889082935050268) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 8486457149184428113996) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7231817308207136849932) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 101166881767472) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776339) (lf 94566456148012) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 1117019159881777254) (lf 12416622745) (lf 12416622745)) (node (lf 14967070879) (lf 7231844334202947633172) (lf 14967070879) (lf 14967070879)) (node (lf 1080949679992307723) (lf 107759119564868) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 7231862348606289805445) (lf 1117015860944044043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 8855473082258443518004) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 134702925938750) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857051963562) (lf 792718202718519322) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957257) (lf 7822284261949826400280) (lf 5435957257) (lf 5435957257)) (node (lf 96768164659336) (lf 8265096210403906191418) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 855774095059959844) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 8412580074508629049372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 8412697198885266473044) (lf 106114751783085) (lf 106114751783085)) (node (lf 14161600663) (lf 828753600296828940) (lf 14161600663) (lf 14161600663)) (node (lf 3162407) (lf 909831590682116158) (lf 3162407) (lf 3162407))) (node (node (lf 17594132414476) (lf 8265123224305089069100) (lf 17594132414476) (lf 17594132414476)) (node (lf 102816351084699) (lf 1103466580496564236) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709957996704) (lf 828759098391920660) (lf 123709957996704) (lf 123709957996704)) (node (lf 94566456066059) (lf 1071978764487688286) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 221195) (lf 7822122132363240767512) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 1026926274868150326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294601) (lf 5460866824533992112136) (lf 4765294601) (lf 4765294601)) (node (lf 62129856913457) (lf 8781587012478017601562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 1116994970625966138) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 8191291192222633558024) (lf 16040714439) (lf 16040714439)) (node (lf 69826907979838) (lf 101166210678822) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 48930482233365) (lf 8855419025868775440412) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 1080980467258097748) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 101164465848332) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211591) (lf 114361558040656) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 981883680853508148) (lf 6375612447) (lf 6375612447)) (node (lf 105565935583390) (lf 1103486372243030036) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 8191291198819703324692) (lf 1876069) (lf 1876069)) (lf 123151745204235)))) (node (node (node (node (lf 1204357) (lf 1035933474257109003) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 864790092957876276) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119008) (lf 134702523777060) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 127008828350631) (lf 6494019608349008805910) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918828892453732493) (lf 7084360455804573614104) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369281669) (lf 119855223881782) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 675614717875765256) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1071957877122252832) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 9150666008041444212760) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 1008911878103760960) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 8191020978444014092300) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 8264952087519248678956) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 9150621011627589025888) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034767) (lf 1071933684510818316) (lf 53332690034767) (lf 53332690034767)) (node (lf 1116976278524854283) (lf 104460584681534) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 4630683653) (lf 116556688949259) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938201) (lf 8855419039062914973748) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412128323) (lf 134701986283568) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642341) (lf 7231844337501482516506) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 1026904284635512856) (lf 1695879) (lf 1695879)) (node (lf 11879637157) (lf 7822284280641524072506) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 792708307113869320) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 8781587015776552484896) (lf 2007253) (lf 2007253))) (node (node (lf 117110136316053) (lf 864776894657511452) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8191048000041778364428) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326231) (lf 882802289893998640) (lf 3326231) (lf 3326231))) (node (node (lf 837756402579759250) (lf 837764097147093036) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184537) (lf 1103464381204840456) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 720657311219318804) (lf 53332690018337) (lf 53332690018337)) (node (lf 85770362912779) (lf 999907975236354118) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 581639) (lf 1080989262411497483) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 1080962875072053300) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 134703328591940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291503) (lf 101165405241370) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 8486367048604578218008) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7453367386077380771848) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 936838888352776228) (lf 8121139288) (lf 8121139288))) (node (node (lf 10268893331) (lf 864776898818342940) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 8412724220483030745172) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577519767) (lf 7231889365801174908940) (lf 16577519767) (lf 16577519767)) (node (lf 3309863) (lf 104465953521726) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 9150593961442522431532) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 1103478675124649996) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 936849887495585812) (lf 1859683) (lf 1859683)) (lf 1008905279020367879))) (node (node (node (lf 42334217805837) (lf 8486204919017992585240) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 954875276826345526) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159879) (lf 7453115184498247565320) (lf 7047159879) (lf 7047159879)) (node (lf 62129789796400) (lf 828753601639006240) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1812127763) (lf 8265123213309972791320) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 918839885556187200) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 999873891047030792) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 855775195645329446) (lf 17249018049) (lf 17249018049))) (node (node (lf 396334361072533512) (lf 8855446047466539712540) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 3557187603) (lf 9150593986731289870426) (lf 3557187603) (lf 3557187603)) (node (lf 8120901657) (lf 7674701295563557027852) (lf 8120901657) (lf 8120901657)) (node (lf 3342687) (lf 12348883032) (lf 3342687) (lf 3342687))) (node (node (lf 4228112407) (lf 1116991671687888948) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 134700107366420) (lf 1581121) (lf 1581121)) (node (lf 55531914428452) (lf 1071938082557460500) (lf 55531914428452) (lf 55531914428452)) (lf 136347495350283)))) (node (node (node (node (lf 1597575) (lf 105561572507659) (lf 1597575) (lf 1597575)) (node (lf 53330676293649) (lf 9150503893848021368884) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 134701181108260) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 101165136805910) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 90119) (lf 8264952076524132401176) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 1117015860944044086) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698520779) (lf 7674539163777948139528) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 855771896036704288) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237060) (lf 774704906270769180) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3154468903) (lf 9150620994035402981440) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 6272568601973985820684) (lf 1745107) (lf 1745107)) (node (lf 3211535) (lf 891806191687614506) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957988797898440714) (lf 810742499382820908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098979476296204436) (lf 8855473108646722584676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451407) (lf 7674521155976508391444) (lf 69825364451407) (lf 69825364451407)) (node (lf 837755296490422283) (lf 891820485338775620) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 11074084997) (lf 1117012562409111563) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 8486511179185817124916) (lf 106113677861009) (lf 106113677861009)) (node (lf 6778691653) (lf 134703463465030) (lf 6778691653) (lf 6778691653)) (node (lf 16040878283) (lf 6494019610548032061466) (lf 16040878283) (lf 16040878283))) (node (node (lf 927837191354318982) (lf 83571339870232) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879637129) (lf 8486367067296275890234) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 909828288926007304) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 765702102512386084) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 1116978477548355612) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 8486529206778466173004) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734747664404) (lf 7231844329804901122060) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277083) (lf 909823887658270768) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621714) (lf 9150449846254446313516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576050203) (lf 1103478674856214536) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622901280) (lf 7010501419716539875348) (lf 53332622901280) (lf 53332622901280)) (node (lf 864785690750451723) (lf 936859779073704010) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1630343) (lf 1117019159478976523) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 1008908577555300406) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 134703731245130) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 855768598575562778) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 7822338305145354944536) (lf 10805715081) (lf 10805715081)) (node (lf 10994520702000933650442) (lf 9150593969139103825978) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 882780300735184904) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284664) (lf 792724799788285990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 918820094346887196) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 1008922873220038740) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254024700054) (lf 765688909446594572) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244331) (lf 107764488273988) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575444) (lf 9150611975841031946284) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356244527) (lf 1103503963892465676) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 7674701299961603538964) (lf 1876195) (lf 1876195)) (lf 1080962874132037643))) (node (node (node (lf 95117487743109) (lf 6641602569237720039448) (lf 95117487743109) (lf 95117487743109)) (node (lf 88255274414894044026257412) (lf 981901273039798326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094341) (lf 5903624711100845686792) (lf 7047094341) (lf 7047094341)) (node (lf 141303419363505) (lf 7010528447911373914144) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 8412724187497681911832) (lf 12013707411) (lf 12013707411)) (node (lf 24741830492172) (lf 8855392024062220468288) (lf 24741830492172) (lf 24741830492172)) (node (lf 123709085573325) (lf 5903624713299868942348) (lf 123709085573325) (lf 123709085573325)) (node (lf 1157561459784024256) (lf 936839987864404006) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88520954929289) (lf 8855464061865049227292) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 9150612001129799385178) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083866) (lf 882782498684698636) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 7674728344649111994430) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 8264979113515059462196) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 134700241584150) (lf 35738289045536) (lf 35738289045536)) (node (lf 134155788370084) (lf 6051252714582900473878) (lf 134155788370084) (lf 134155788370084)) (lf 954865381221548043))))) (node (node (node (node (node (lf 548869) (lf 1116994970222805003) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 7822284277342989189172) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 1103489671583268896) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 8191075027137100775446) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293049477) (lf 8043555118842196099096) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565667) (lf 1117009263874179126) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159889) (lf 5903633718300100444168) (lf 7047159889) (lf 7047159889)) (node (lf 132507124760752) (lf 8781442900588476366880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 8486529178191163850776) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 8486484164185122619456) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 828743704692031500) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1035913684658733084) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557179428) (lf 1080983765792981082) (lf 3557179428) (lf 3557179428)) (node (lf 122610245001371) (lf 909804096448970764) (lf 122610245001371) (lf 122610245001371)) (node (lf 864774695634010123) (lf 891817186803892286) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1089541) (lf 112158642372619) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 8486457135990288580660) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 1103478677137915946) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 936831191771381782) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 810731504266543128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 125352782102582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 7305631303900850290696) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 882793493800976416) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 8043735291414593568844) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 6272586616372495335436) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 1071950177185366058) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 1008900880973873196) (lf 102814874558611) (lf 102814874558611)) (node (lf 531458844581478422) (lf 1117018060370149476) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 15101321423) (lf 7305604288900155785236) (lf 15101321423) (lf 15101321423)) (node (lf 1008892084880637963) (lf 8191291225207982391364) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 11074183301) (lf 1035951066443415563) (lf 11074183301) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 8855464075059188760628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377247941) (lf 134706147819630) (lf 125908377247941) (lf 125908377247941)) (node (lf 15973761194) (lf 8191120065332397817882) (lf 15973761194) (lf 15973761194))) (node (node (lf 5435957261) (lf 9150422813661565763608) (lf 5435957261) (lf 5435957261)) (node (lf 12416589961) (lf 8855355991966666555450) (lf 12416589961) (lf 12416589961)) (node (lf 112713499443340) (lf 1071957875511640072) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 101166076330020) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 837755301054070812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 9150621000632472748108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 7674584201973245181964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 1071953475720249392) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 134699301928968) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490593) (lf 6494019607249497178132) (lf 141302345490593) (lf 141302345490593)) (node (lf 1035922479140667403) (lf 999913473465630800) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 10268844169) (lf 6641530511643681980440) (lf 10268844169) (lf 10268844169)) (node (lf 15235080355) (lf 954868679756480566) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 16442523736) (lf 5436399685) (lf 5436399685)) (node (lf 1080995317645164718) (lf 936833390794637338) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14027202705) (lf 8043735262827291246616) (lf 14027202705) (lf 14027202705)) (node (lf 12550774955) (lf 9150620990736868098106) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 909801897425715208) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 936849888703545382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233367) (lf 9150539909450900865052) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686353) (lf 9150621005030519259220) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 855785093665898508) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309873) (lf 108864000032838) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 837768490630168628) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 1103475377126588436) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 7674737328758622568468) (lf 15504007331) (lf 15504007331)) (lf 105557411676171)))) (node (node (node (node (lf 548899) (lf 981890277923356683) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 8486367063997741006900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 134700912672800) (lf 141300197630113) (lf 141300197630113)) (node (lf 4353927054535982596134) (lf 828752501456273430) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 774704907479523460) (lf 774702707247513624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369347237) (lf 1035947767908483126) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 7010438362724686807048) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 936849888300892192) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 8855473066865280729112) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119165653132) (lf 8412724209487914467392) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080978823360118928) (lf 7453151215494289850380) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260681) (lf 101166478983210) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635278484) (lf 7084360466799689891884) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973740197) (lf 9150612004428334268512) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060489179290) (lf 936825694213242892) (lf 122060489179290) (lf 122060489179290)) (node (lf 1080947480969019403) (lf 936853183077679166) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 1409392645) (lf 1035944469373550603) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 8265123228703135580212) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1103489672657010736) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 1071939182069088278) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 954846689523843096) (lf 1695889) (lf 1695889)) (node (lf 15503515811) (lf 1117024657037197366) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 738665111585325064) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 936836689329520672) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525703317) (lf 9150395794262824747036) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 8855392030659290234956) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 1071957878195994672) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 7084387488397454164012) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 1117024657439916144) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 7305631310497920057364) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1116978477548142599) (lf 999906876395864132) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 73735) (lf 123154363039840) (lf 73735) (lf 73735)) (node (lf 8265006124671490523280) (lf 9150620987438333214772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026937276964839618) (lf 1103490773510832196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 8191147086930162090010) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 8043645190834743672856) (lf 3288604689) (lf 3288604689)) (node (lf 101166211170440) (lf 8412670162993851039802) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 855758701897170952) (lf 7449747535) (lf 7449747535)) (node (lf 66528440295513) (lf 855774096133701668) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256524826167014998022) (lf 8486367050803601473564) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 8855419056655101018196) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716423) (lf 7453232280287582666764) (lf 16577716423) (lf 16577716423)) (node (lf 3211559) (lf 936853188446388286) (lf 3211559) (lf 3211559))) (node (node (lf 15944663597068) (lf 9150566939844758159404) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155454634) (lf 1103469879031496716) (lf 104466155454634) (lf 104466155454634)) (node (lf 140752589668512) (lf 7674638249566820237332) (lf 140752589668512) (lf 140752589668512)) (lf 98959670804491))) (node (node (node (lf 352267) (lf 8043483061248158040088) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 1035933474257109046) (lf 1351717) (lf 1351717)) (node (lf 5973352519) (lf 5682227753418909384712) (lf 5973352519) (lf 5973352519)) (node (lf 62129856716849) (lf 8781650062872800903194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 8855392002071987912728) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 936823496263729160) (lf 16040845519) (lf 16040845519)) (node (lf 69826371108926) (lf 1071957877524906022) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 48929945329673) (lf 9150566931048665137180) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421747) (lf 1117009264277127252) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 7231979437793722482700) (lf 8120967257) (lf 8120967257)) (node (lf 3195211) (lf 114361558171728) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 1008905279020384308) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 1103489670777962516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 936830093333495828) (lf 57731139018789) (lf 57731139018789)) (lf 125351036895243)))) (node (node (node (node (lf 1335429) (lf 1080969471201902603) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 8265060178308352278580) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231053472) (lf 1103490771363348516) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726941383) (lf 792716003695263766) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918828892453707908) (lf 7527082313574408159256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517413499013) (lf 1026943867054456886) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 5903651732698609958920) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 7231979448788838760480) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 1080947481909264408) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 8855464081656258527296) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 855777393594843178) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296319140) (lf 9150666047623862812768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 1071933684510949388) (lf 69825498701915) (lf 69825498701915)) (node (lf 774704900767711243) (lf 1071961172301643838) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 4630814725) (lf 1008926169741606923) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893777) (lf 9150566944242804670516) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150531) (lf 134701986414640) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584161893) (lf 7305631313796454940698) (lf 7584161893) (lf 7584161893))) (node (node (lf 1433759) (lf 1035911484024471576) (lf 1433759) (lf 1433759)) (node (lf 12416508069) (lf 8043645209526441345082) (lf 12416508069) (lf 12416508069)) (node (lf 43985633050636) (lf 855785093397463048) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 87967910264864) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 954848888547098652) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452263) (lf 8412724216084984234060) (lf 16040452263) (lf 16040452263)) (node (lf 48384216547396) (lf 693631315408535564) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162395) (lf 882802290967740464) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615122) (lf 7822284272944942678060) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1103469878763061256) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 6272631656766815633428) (lf 53332689952801) (lf 53332689952801)) (node (lf 810742494416699403) (lf 108858631192646) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 1122439) (lf 1117018059967332363) (lf 1122439) (lf 1122439)) (node (lf 2886000675) (lf 1116991672091082804) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1103496271203270726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503521126143398363182) (lf 101165405372442) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715085) (lf 8855301930079440338968) (lf 10805715085) (lf 10805715085)) (node (lf 25841543503907) (lf 8412724206189379584058) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (node (lf 8121024600) (lf 936838889426518052) (lf 8121024600) (lf 8121024600))) (node (node (lf 10671562903) (lf 7822338307344378200092) (lf 10671562903) (lf 10671562903)) (node (lf 12953460909) (lf 8486511196778003169364) (lf 12953460909) (lf 12953460909)) (node (lf 135254830104774) (lf 7305676342096147333132) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326247) (lf 891820490707484740) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 1008900882987483180) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 1103490769752735756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 101165002588180) (lf 6913040483) (lf 6913040483)) (lf 1008905279020367883))) (node (node (node (lf 80999653353768227677749252) (lf 8855139800492854706200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894275589) (lf 1026932871938015286) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973270537) (lf 630578720528236552) (lf 5973270537) (lf 5973270537)) (node (lf 62129789599792) (lf 7010510433512864399392) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 5570224147) (lf 8412697165899917639704) (lf 5570224147) (lf 5570224147)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 1071931485487693832) (lf 7583965261) (lf 7583965261)) (node (lf 17248952545) (lf 8781505954281794551846) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929301) (lf 9150593952646429409308) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 1008926171754922074) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 855760900920426508) (lf 1794139) (lf 1794139)) (node (lf 3244399) (lf 130854232637528) (lf 3244399) (lf 3244399))) (node (node (lf 6375596055) (lf 98964502659124) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 134702523662358) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383196708) (lf 5903651740395191353366) (lf 57181383196708) (lf 57181383196708)) (lf 8456159243)))) (node (node (node (node (lf 1335443) (lf 1008918473160097803) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 918833288486420532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 101165136936982) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253963) (lf 8412526029114077249560) (lf 253963) (lf 253963)) (node (lf 8412526040113556504708) (lf 123153758814262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 693629116385280008) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 8191210140623480274976) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657363) (lf 810733698457960476) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 1035933475868033088) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 909820589123387434) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 837764092583657516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 9150621013826612281444) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 675621313871790100) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 864776894657298443) (lf 7674755369545411149892) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221568645) (lf 119855223881739) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 8855446060660679245876) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042086981) (lf 134704134553680) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878251) (lf 7010528444612839030810) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187857) (lf 7084387477402337886232) (lf 1187857) (lf 1187857)) (node (lf 12416508041) (lf 8855301948771138011194) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 936849886690279432) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 765702103586127908) (lf 8121147447) (lf 8121147447))) (node (node (lf 6641530511650192507012) (lf 85770363125788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 8855464088253328293964) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216432660) (lf 7305631306099873546252) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178785) (lf 936845485422542896) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 864785694911365164) (lf 1286173) (lf 1286173)) (node (lf 34088820293674) (lf 134702523547656) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332622835744) (lf 7674584206371291693076) (lf 53332622835744) (lf 53332622835744)) (node (lf 918828887084204043) (lf 936859780147445834) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1122313) (lf 126452293746699) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 1026922976333217846) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 134704133767248) (lf 13893165251) (lf 13893165251)) (node (lf 132507192058063) (lf 7674728324857902694426) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 8265060162915189489688) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 1008908579568877626) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437688) (lf 855785095410728998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768341) (lf 8043735265026314502172) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 8486529211176512684116) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254830006422) (lf 7453277316283856453644) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260715) (lf 999906881764573252) (lf 3260715) (lf 3260715))) (node (node (lf 87971467575436) (lf 1026915281496997932) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823350956091) (lf 134699570495500) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 855765300040679444) (lf 15369789635) (lf 15369789635)) (lf 1116991671687872519))) (node (node (node (lf 112709673787525) (lf 774702702415675416) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185315) (lf 1008922871206674486) (lf 11611185315) (lf 11611185315)) (node (lf 5436383241) (lf 828743704423596040) (lf 5436383241) (lf 5436383241)) (node (lf 132507191877809) (lf 765699903489130528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 8486511163792654336024) (lf 14161191059) (lf 14161191059)) (node (lf 26391299260428) (lf 9150539929242110165056) (lf 26391299260428) (lf 26391299260428)) (node (lf 132505178595533) (lf 6051198665889813790732) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162371) (lf 8191291208715307974694) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 9150611967044938924060) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824099) (lf 1026940570264436826) (lf 12550824099) (lf 12550824099)) (node (lf 51683154018330) (lf 7453376395475658784780) (lf 51683154018330) (lf 51683154018330)) (node (lf 3187075) (lf 882809986475393086) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 8486340042399976734772) (lf 12819112095) (lf 12819112095)) (node (lf 4362469408) (lf 1103469879971020826) (lf 4362469408) (lf 4362469408)) (node (lf 1099004218327990436) (lf 828750302432985110) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 981886979388424203))))))
set_option maxRecDepth 524288 in
private def p36986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8280cc6b1203140f6023903ca0371ac480d4ff981c23fe2808c0e5202117f635985fc87371adc1cd4fe380b63f8a159c05b0565151635a854488cb0174232415b80b2056a2fdc6b30bf5180635986008bff1acc2ff45498d6a15222a1c6b50a85151e35a854687331adc1cc439d8d6e0e721cbc6b7072d1b7e35886de8dbb1ac436e51258d8e1b6a814c6b720513f4e02d8fd28eb31d6416c51238d8a1a62890c1710441447e02c81fd02fe056a85fd0bf00c142460fe805902ee424288ec06d01de07040cc511b8bd20092872c319019e0fdc1a2470380da07c41de80f500a60c8412b839f0e051d760f88053073e4392034c03900ae0354034470385ba1c0c3ae511981ca144a88bc5af0ebf14942c8473d8ebe1cf288ac0e50a1d00160fa80048e6f1dfc39b511380d6031417b803100ed44461039106a21f03ec012510d82f215727f9c03f1fe50a9e02982a6a2170374390c05700d1029e39080a68553014c1cf82a8a213039c26f80bca20f039c4a0c4e1017924ce49983e1128144161a880bca2070d4c05e510187ee087a87fc0db012943f606d808ea1c34384111508b89de1582154c2a9014d1dbe18e908a8edb1db43c0876ea1f70c9c05e436186c202f287cc045012143de07390f580b60ca405e50f38a061a2a878c043012d429e014807aa13b0364345508f8a0e02f24d7c045011d1c6e38d80a6934326bc4df83e313411d561b284168e471c8c1534711809e42121a4c3f70691001602787110ee61d54152800d000a423a388c04f0e221ccc85342a9a13a0aa2877d0a10e7543b612e830ca1d703e43ad50e9865a1a0a85fd0bf043d439e3868714a1cb03d40a650e387be0fe2870d0a10e851d7e3bc875ea0ef1aec83b50bb81b20c1c85d50df8466077286ec2410ba5436e28c856d0a7143660af8388a06f0dc41c447598eb240dc1a250d786e20f1286ac3e107f1434e11d8416a1a308141f950cf81f606f2866c62b0da5432e19c83f2a1930ddc1f183c0a18f0dc41e050c589c602f2861c4ef0b5d42be06a90ae8eb70164104815a8e3b0b64053871d0eb543063bf87588ea31df43a850bf8e861c363be870c8e3f014438f50bd86e20e1a816c0b907e51cbe10685608e3f029c38f87038e061cbc0a94761807640b2389c7810e250d1e3b08346a177010c04750a980de014c12b90a905b21d3c3c0875aa13b42743a850b98476106285bc43b0bed42d606d84bf2167011404950b1818a0bdc1a350af8072023a856c03900760782855c71f014d42a612b82a6a14f0184001814ca14b01dc1a287638e261e043b150a389ba02f284fd09f014d1d9e3b380a6a1431df4397509f8e5e42763be871e8ecf1c84815814c8e0f1c1c3b3472b8efe1caa84ac0512129421603080a7210a1c2284dc33507e51ce63c087388ed71dfc3b5471d8f021c7284cc73f0441425e067821f014e421439f509581ea424e053871f0e061cbc0a7509181f2056a398c7310ef21d4a847c14d00c21cac3bf8708a11b1d04393c7810e4d1c8e3aa80a70e0e1c8a845c2570549422608081bca10f0d143b0c0a70ec242163bf871aa10701040475081815641fe05683f2a0fb1aec375507b8d821baa83cc29320750fb635d86d287d70fb405b83eaa0ef15bc83ac63b0da141ce35a86dca0e3099413386aea0df13ec2dd506d847a0d8c20c506b8d2e15f2834c0830991419e35e86330da141960cb81caa0c71aec376506186760fe236dc6b10de21b6a82fc25f0049415e358851d20ad417628c857ca0b71b0c376505984360fea82bc13b0a89415635a851d025e1512829c21907f541462308430a09f1ad41bc81350731413637a86b107661b72825c6b10db50da611d85d286ab0da41aa80bca093020c11c81dea08f08dc04181dea08b0cc41764515893a1302285c50b015e1452821c6b30a85410636183e1074540fe00a802108a13cd66be82f71e6940f61c980fd027d40262139008a0771adc1d483969d5b05dc07c813e968b3ab45a286290c6a2d1a5a2cb490c562d12756cb41167e18bc59e4eab9d563ab42388eae9d57121c23a8eaaa07340e4675847119c11b8637986e0a07340c4677847519bd1d361a3874d206f1dfc3b05035815602bc2d75033815e02e41235031890e11bc671502f80ba1b2c232502d80ae03740c18068a0571de4398502986f20e5a813c2010b5d098605a802484bf097c13086ae8ab31b2c2ac805d09ca1192812c6c90db5408e06e81fd02fa0912810c6830d160cb480fc4ef0179407635186a90ab5406e37a86e0a0331b1c36f50178b2e16fa80ac0dd03fa05f4123424f81f20502124c24f01560922809c6b10dc140462e2900f89c2144a806c0e306d5402e1968666a0131394252455f8abe1a942ac50078b921b92802c5c30dc9400e2708513015616ba800c6fb0dc93ffe2ad85590d963ff27f8c4211fe13ff626f8ffb80ba107c2324ff989be144a7fbc2010b8a13842d74ff580ae137c2324ff380ae03840344ff189723fbe26e84a49fdb149c29486ad0d3e0e5c7f5c29d051200927f4c5730da9098e13182ec9fcf0224282823909923f9602481e29fc7186c7e94fe181fe041c0ee4fdf8d7e1b527eec5210a4600927edc6d51fb31a441c34fd7868219e27eac37707b60efa7e9c263065e0aca7e8c34105f13f3e27b84fb1671) (ReplayFast.packedGroup 6 0x211c2b1878d10ba1ac40358f1f24521b94378885b09f6363c25c850a9e3f3b4c831882f2442211c2b1878d10ba1ac4038922f0dca208437884f50a163ef2769d063105e48844238ed30ac601c40379233087a10e4429882124623c7c91a84c6a463418c4179221108e158c7699233087a214c918843910421e3442e86b100d648dc26486e509ba1bd437888150a2603940f18d4304321eaa91bc4bb246d48c63c6885d0d6248c291cc6f10dc948de0378f21246b0c143005233a0c620bc91088470ac61e3442e86b100e201ac7d08d7d0dca1bc442d84fb1f4a48b625d850a9da74884423878d10ba1ac43e38ed310a61b9437a86f1102a216c1a084fb0c6e19e2769d063105e48844238563244a177476985fb20c620bc91088470ac61e3442e86b100d6012c916922f097a12e46c792318dca13ec378885aa45f1e3442e86b100e201ac6c386e5097e1bc47de84fb10b548b6831882f2442211c2b1807100d6208422884f50842361c7de922b81b6024a769c07100d6352476986012453011425e922788421142912c26f237d488e1b78386a4431e3442e921f8de61df290ec6ab0bfd486e36485250b4246542ab8499092a119290cc5970b79485e28f8544a42b12748ca52138d2a17c2908c51f0a8d483e1ef83c2a41b01ac03791caa41706ac0f05209888e151a903c56f0da9481637c83650d09480e149839ca38f01c403591c6a3fb1bdc372485f86de0f841d2478d90be1aec3c686d4a3b71aa42fe85fb0096108c228478d8f1a15a441790638a3a15123f8c4470bfd1e363c68839021601b4038806b235616040e7882f0d2e476c3d5478d8a4a1e34423810b0fe1200e17383d48fe3217c036806b039e1eac8fe88030fe206ac83185930b19480631a86d2a3ff177432247f187b2217c0d583d10d421b943f886fb07c220528fec85f00da43243f851fb8df608ec20a51f9893a162a3c6c85f0f1a20bc2b291eca3ef47bc29288388f1b042c036806b0f1a073c3d54fe98866150a3c6c85f0d7604bc7f4878ca3eb06ac2c651f38bc200928f8c06d00e215fe2cb857ea3df01b403891aa878b1a5c1e251ed8d761b528f5c6f906ca10628f4c33107dd479e35986e4a3cb1be437251e38a721a3c36a51e185160e6a8efc21b0b81476e09d91daa3bb1a342f851db87121f6a8ecc1390a8d40962f09024a3af13c42dd51d58a3e162a8e9c1ab06c314942c6434f869e0d828e8c239045202f28e7c13b073547360978544a3970d0417d51c9822e073a8e3c433096947161498396a3871a7432251c185ce191a8dfc5dd0bf946f635a86e4a3770b9c1e751b9a36620528dbc07100d646d627c84b2a36701b403591b1843207328d7c4e10a1202f28d6c13b0a8946ae28c8580a1a30cc41e590d0a353035c05e517381ca45ca4a0c20101ca25028d3c1c700ed46962f18644a34700e404851a18b56467e292858aa33b080c08081b4a2cf01dc8b38220a33704141bc81b4a33305ec0ad519783ea0e7c0a651958a4a16842c551938326056a8c8c0fb03f6074c0da41b9836a06e4083858aa31f02ec287518d83fe09328c5c08d03bd45768ae8666a23717ac88d46118c22185c357475d86560daa214c42b08521aba398c39f0eba1cc4152476f873e03b43b78731029946268848450a30f137c23251858a3a150a0bbc1d902ed460e02e80bca303016410480bca2ff05ec09f517d8416056a84cc72b213145ee2ee85fa82ef05dc12246818d021b928bcc5d70be945de060802900c145d605d850ca2e717141254199877a0c7c39b90c10332003416e4199877a07c40cc517187d202f2883c32b041a441a80fc20d203d45be0a0814901fa0e5a8b6c6670bc6192a3b4c65b01791d5e3b48756a2d7012c2285169844201e48b3c7130e8145968848454a2c713bc8a25161862e181c3368656a03f0ce480f515f8bba192a8aec5e30c49456e2578078a2b31cac89a51578b7208828aac14f205600428a9c4df0a1945461b883bea29f100c372514d883e11428a5c02308a545261bb83c08e9b0c5c303866d0e9a0a9a8a3c71b2131451619c8666a28704941408024a28314d408d50ef829e43bc0cd473d83321cf416e513f84be0a7a89ec4ed1ff544ee35b86b1077144e601e8720a26f03e40ad513583de03d40a7513386720fba898d02b029d44be00f810307320a7a896c41f08a544ae20f8454a25342840a7512780de0bc412a8758a213109421186aea1530ce41f850a78de2404a852c0e50a1940c627b84b0a04b177c0124753887214da0a9c7532056054a3acc3150eb11e0603590a48e47014c391477f80761c822acc5590ab50d2618c83488efb1ac4812477b80ba44223bcc06b214d0c7618e90a88eeb12248184061809e01820ccc06d03310a9602982a480f701ac03d42d980de0b620cdc06d0335067e036819e80ef01ac03b445d80aa1172155c0530555054e0288152829f01440a7415180a205420a6c05102991246038849080f301ac03c477389f212c216ec06f05b90b6e03782da833b01b40ce47498efa1d22394c77d0e511c6e3bf871a8dff1dfc37f47698ed21dea3a5c7690ee91d1e3b9874a8e8b1de43a247018f021c02382c7810e8d004638280108e031c0400846ff8dfe004285fc0c9009e42fa3b7c0530edd44760f3911ca0e71b2483946e18d62)) (q (ReplayFast.packedGroup 6 0x4bec05a80b100ba01642b785631062157c2d792170eda4bec02c8057262a15bc2b185710b7e20c43c98211025e06441d887b0a62b1db42dd53018bb617f240cc6a90d4615723d8c7b1043220627e6c6cb2601189e02e8fb50d963f32248c41d09a202d405886030b5e15dc248845c8c47189c3518622a10b00a4842531388ee3d9a71bc46d1eb5329e34082d08edb017402b876d194e32ec2458f669a7f4c4c71b81c51a7d4c4e0e381c11a5d4c4628e9208a61f1aec374530d893a1912653cca7091612243b6805d1f6d329e3b692fb00ba015c986856f0ac615c42dc88310f26329c0c29062a61b1db402b805d19c14c2e2c385aea12b0234264472384a61c8a3b6c47308e211bc02b8cf289231db42484c9783de425263dc5190a6d31c66378c7d18da070c63d4c6f98de31c40e28c9698df071c0e08c6ea61309d42fb530799764c16239847f1ead4bee02e805925f6157a7e6c0b50162017402c8fcd0b5d4c0e7088caf02ca39ca980c05d00b214742ae52ff8d824bf632886e8a5f702d4058805d00b216bc3648fcd8a4a15727ddccc102ce3232783c15f19193c16782816502d6366a782cda902c237fa0a9c15305553246648815f19013be67dd8f051df218147834fbb9f9a3ee43038fba9f9b18243068fcca5f30f8482d52f78356077297ac39f1d4136760b2816b1b39487614c921d072d4bce02e805b25e3176c3124723862e1c8a977c10501fa0772976c323054d4bae2a18144a5d3098423252e789da1192972c6630bc6187a971c4bd25c3108425252df81de07140cd45858b0a06f296ec527085e1aba96dc0a90842012401252d98b0e402296bc495234143be0f780f50382057c87752d5889a011c2ff52d384220fea867c1df219e078a968c21507f54b3e96792d110e604544b052d18222045c47552cf913e24a40898a24916f22dc31588b4a59b01d40e852cb8d7a1b42964c63507d94b1e29084528a7710f429d86930be94b1634a838aa5871a3c29c52c1887618e42f852bf8be61a3436952bd8d761b42299c6930a6617d295dc1df03ba010404952b9893a131a95bc5db0bf54ad631692b38bae17c2913c5fd0bf6012c91352b18bba0b843235213a4260e22957c49709894ab61be812907354aae2cb857aa553023418652a787c20fea952c045012d4a8e145839ca54313dc339529f8bae1a6294ec4fb0ce54a6e27c85baa53309d41c552978482106294ac43f0a6d4a4e1b2868aa523193c375528f8cb21a12946c11707114a2e35f86d2a5130dbc943c11107114a161b78388a507042c0f052819af20bd4767527f8aca478a93ec51f0b21404e1db9012a4df176c3574da39b4649bc6d581c51a75368e6d18e32a4f70b0c20c52798d6e1b9293bc5970af949d62b28fdea4e70cec33b52718dea1b726d1cda3038e34aa937c1c103863422936c6e324d709a413586aea4d3039c288526780e2134c38d526584a609e2931c3ab24bf04c41ce415182d2054292ec0d90606024a92bc205079606d2925c0e3247149260718f47840202f26facf5d08fe3db2180c327060233de12e82ec96d335b40178dd8816749240ff824d048a495c0ff83eb077246b492583d907e202cc19a832b06620f540e981d5034e0e6c88f826f058a0a44140828b052600946fa8b690dee1a125b4ccf71e4e2da41f686390c762e725b4cb691742497c5d54f278d7a4982717c6bd0da533de67b8b9f1752497c5b34df58d9617943104cf7a4c638bc6fa8cf69c5f2ebc4f2924d164937d6318862d174533de67b865124ba2e8a67bcf471bea365c7178cf71e4e0bcc0b0888ca4c72dbc4e48aff16d619441a086311e8d498631986d2a4bf18dc92ec43d0bed496e31a85f6a4b3149c2a7842b0d5d0e9e02c83a6a35b14748d6525783fe42a292acfd30599494e0259164a4a3146429c524f895612a4685524d86820fe2925c37907d549260ff921f0499491e36086ec874f01742af43a187421a441d35245808e0512921c61b056549068738076a28300d48a0523f866202f291ec0ed01ea33ea91dc105037948e60ff80bca127014484952378096009291ac6f3209548ce1ae80850619214e2728852a13f07a484f8150a46308141e591e8a45f0f2c822522180ea12da8fbc3d905aa0f3a8dcc0d901253b4e04681e290bb217420c4d8f89de402a3edc2410fb5217688385d290b7175c2f948478766406a41cc12d073120be1458396902b04d41d58398829303ec0da4143829200540a147c786620fc23d5c51f0a851e36358923888b31e3442e87c70de6211c22c882f1da6158c8f788390de2216c27d91f70dea205403585c10b7608642c987ab0b1a162c0eb86c91b1e155c26e8853884e119222cc45923091f6e2e985cf0832441c20a47c78f1a2174364878d2096217222cc78d10ba1ac48e3878d10ba1ac4372884708b246e4417844710a61f6c3e384330f1a217437a86f1102a216c31b84fb0bee09bc8d986790f560cec90dc08d062146e62198ed3021648848dc8846a38f1bcc37247db9da6042c21984590fb620bc8dc88470f1a217429e8519243620e28dcc5630a7d1f6e3c6885d088e214c8e387db02761eac91786f30dea46e4423522f8f1a21741d79012a38f01ac0378f1f84ea0bf2410c6950be911668e38820889f113c00c84589da73b4c831882f2442) (q (ReplayFast.packedGroup 6 0x50ce1e78205036d50c61f883cea85f022c18653d580da01ac8e44d2f80d601b469c8d2f27aa11643028d36a85b0fdc373881ca85742442af542989ba144aa13c219042a23f2a12c35705960b341d88720a8473f742a185450842049c0125421842e17029c7d38f1299507e2b7857511f9507605c83f0a21f150c2a28421221d506e7ef8a96a83309bc2fb51d988924762a0bd37b0da950568c885cea82715bc7ef541182ae157aa07c331040a0fbaa06c10b206d502e01080190289502600f81bca80f15d436a540586de0e2aa01c4f10cf150062938024a7ff140c37b85caa7fb3f7c55353fba5f22a929fcc10b07114fde1ad8310a7eb1b0c9f9c3e10dd54fc611280bca7df068c0ef53ed8d96155a9eec117206d10be21793dca7d709ac12e85fca7d318ec36953e78c5e0fb29f2ca5527c715a48f653e1820206da9efc6970a714f7621085faa7b749445bd53d9909e1b4a9ebc3d9032a0f429eac5db27954f4e10c81d0a7a3175c31485f0a79f146429e53a184de4e82891c5d706de448a9e6cfd305954f2e363861ea7931b2435743b584560ed420a53c7822e045443d53c5804a0e043d8c5290d5d1dd63d88774a787045c08a886aa783165c97c53bf8a324aaa6facdf51981436e08990daa77b1bdc2e852778a3249da9ddc35d06214ee605b824ca76f0f7c57153b586ae0c429d9c04b09914ec608b9284a75f045c29c53ad88964eae14d85fea753262408b8b6aa74f194483d53a583f602f29d1c35f26714e8619d8310a73f09bc1c6539d8c662e2a84fc051213d4e6e08b838ca7330a3c2ff539784324e561ef83faa4b710f492d5393851e17f29c8c35708214e3e10b88d2a71b045c29f538b89f617029c4c21903954e1e10d8866a70b0ccc342538381f6051a125c1fb04954dd61ac8310981b4dd42d985b918194e061ec8416a6ff14e49bec69707114dee35d86bf13ed4de695e93779fbe27da9bacc0b0b6e31929b9c5650ace22928b3c0c322cd464e1059192a2870a448a1512f81f244ba3c0c0c50f011d6603787589c5f18ac7175315819e4c52673c0c319cd4ad621d92b4a2430324890476f83ea1dba398c3210e613ee6070877e8c4f03bc7dc407b806201ea02dc05b0c4d49960169264a2b7031c8ad524b8656492a8d3c02f234d0d260678348a617081c9855321840e4c82995c0d926553f260178fc8a6e3082484d536f8c52216a921c33724854db610690a8a2e708048b952038752480a3bcc0c10ef14dae1bc83ce8b0b081c2c2432f876a406a131c32f04c54da6021829ea6cf0b1c34353658b6e12ca9b1c1ab0b1d4d860d5935f8b1a1ab41ea535d80da01bc86b535b89de4d6619980bca6af008c159535582160e329a9c5cb0b9e42447ff53518d8e41329a7c0f9002a00849a6d06308a94d2e3558624a6930de41e85347808e051a570c6350c5e2b829a2c1170ad2229281cc86d0ad221e2425c6370c6218ec5cf47b18f6240e23bac7b119de1dd467947b190961ec2920c029248116160838584a34703548d153438a3e16329a0c20702914cfe3579109267b179c012533b8aca1b4299cc6f90d114cde1ea83f2a48303049208060a66b041c2c481bc82ef07f406b8176a617139c98553338bd2126c322519981f24662998c6cb0c3d4cbe10483f084b7096c159532d85ce0c2a995c303135d4ca61b78698a5db18349765315838e4c52993c1d50121339e0178ce6a64b042c831532381da0c5c98f53218b0e06da98fc1e9263d100e20183f0a63f033c849531da0c6114298dc1e9263303b40a75317a42e114298ac2f700ed4bee1a083fe9f9b1214627434587f60d127e4c1c7018601e27dcc02f038a046a7dac11b19e31ca439d4ce7838e45a203dc2f700f502ce20080b299c7102c3724cb38d461582653c65107c241ea422cca70a250e9e35686a70ac1004e0098593074d210623a848119a5189e3138f9b091a3e72313c4831081016e236847908ee3eb2009c627108a004c02d483184ea0e32009c46d08ee004c41886e48027004c629484b88ee11e42398fc2908b016c313883100ba211462c86e4908b189c246805b1062017462d86e49063017441888450b863ed42468fb8908b01743d8483188e611e423b8fc90b863f0a313c05d00ae189c81c8ce300ba015c81c8cf300ba015c81c846f19dd1db6671846919b9189e02e80570c4e1db4248c49119c11db6313805d00ae1db4669848119c51db602b876c90572f1c23a8bc28edb11a423a8cdc8c4f016c1d38013200902d60b381e90445004e00e80130d6a1acc22a405b80b61db497d884b1f9a2114319883080b702d43b692fb1096015c41585690c4e016c248ccd908d633ca02dc76d25f6212c415856900ae189c67880b500ba0074009845100b640e436b405b894e015c25c8ce700b6015c6598cf30922182442246278eda4bec425882b0ad202d423c86d6816b1db497d884b00ba015c05a8627105615a46708f9b108312147db4627a30a02d63b692fb109602d4415856925f6212c02e8fb70c4e18cc42240b58eda4bec42580b5088e210431c8830909f1a441c448318eda4bec42583ed109d02d605a80a900ba015c286931510621ec466f5315816a02a4286805d00ae1ec4670483180ba015c3ba47b18f6212242458fb68f633ec42468fb28edb16c43b685bb0b62) (ReplayFast.packedGroup 6 0x4bcc9cc81ab26be4db41e95399ac064e62b03c4f51435581621c85631f49580e173808d051e0c3ab00d0c10e7d4bce2ee82e70c8e192c27486b32bfe5804353960303564d7c1e991e5203e4bcc8b15603a7321acc17385dd0c96191c27495ff2c021a9c9d692a909364794a8992f320154e6617385dd0c96191c2749399094945c61f39170ac030f541e781a303560f9c05e801d094a479c20392a8abff02041ae830cabfb15ac47d55fb87661b82afcc575113157de2b48575110957d63658620abe7107caf8c55d22fa155aac2c6ad23b206acac255ef8d761afc55855ed8c5618d452655eb83561642af4c22903a61f1aaf3d0910ab9579605680ab07e1578e4f08275149d561635695850b21578616891390595577e3168ba8abbb0ea48f555db86560fc2aecd5b5072d575e29392dd086157562d091d28a77045429d4f3593c609d45294ed19e6a3b42ae9c26f0be957461f0924cab9f1474a6255cd9fbe47b4553505188824142ae5c6f906aa1062ae4c2332b65571e230861eab8b1b2c357933d8bca4cf2aa8c5e72aa1570e2208546ab83065483555bf8c721b5aa46c6f9291956f628e95bb84ea56e61c6838702161a54adbd5870a8d56d61408291004956ce1d891eaab63149c2f294d0ab5f165c47c55ad8d8653d2ad5c63b154556a636a868d0be5569e148839aab4b488c54355a38112078aad0c27526dd567e2c986ecab3b06540ee559b8ac641baaccd0551219565e10d92a6ab2b1a3c2be559389f21702ac8d2231521563e2b3811526fd563608a838cab131b24ac4558b84ea488c45e5589876e1b7aac3c4330be9213e42786ecab0b1264a895583825602240f0558189f618dc339557f82f605fc0ee557d802e007c0a2557b84ea0e1aabcc1151061216e316885aa4fb06ac93e55778ac610f463d5575822a4a127d0c55b0aba13ac2d744ab88723e947d084ab1af955ce0ee81df2ae301040a2556f81721432ab6c0e5049a02e4288556b86f241e2ab4c3ab107153ae2b394eaaacf3f7c54a55658b2e065482e5563826e0a741cd5561aa92557e02281e08f8f0f543e383d0aabb0d0433a555b867e0cf4053555986da513aaabc327079d55567ef89f2aaa7164c2dd5551855e1892aa7c3b10325553610d83feaa8710e4aa1554ba3da2ccaaa4c1dd03c2035c0495547802e008c2285545807e0b32aa1c6d50d1e14daaa0c2950c0154fe2b59528aa7b1afc35e8a82aa771b0c37555398ade2d72a9bc563153954d61b786bf074554ce2b78af6aa631af4528552faa5a29042b18a2aaa5b15bc2b48a22aa5715a453f55299206549e2b188f0aa4b544c1e7552381ca41a2002c321073e05840658004a95f1aeca57552180e612daa8fc6bf0da1547620a82c1082d546ea8783d12a3307fc0ee55178c7628fa74fd51307a116e6a8b8f8d0b723a7aa8bc5b50b663a6aa8ac5b71e7d3e4e74e8f8b0b6e3e4aa89c37f07020092a88c4fb1fad543e0ee81e101ae0932a86c3cf0c7e1aba846c11b211a0882a85c6b306fe178435754b5825e52d2a84c36d070d4ba62f085db25d152a6a548386aa0f042c9cf550584de488c54555038c760fb2a80c695070d4a0e0399282a9ff0f441ea8331265d522e1a0948a896713e403a84b2a9fb0d0433b54fb8bb617fa99fc02506fe4cfaa7cc2f7071953de2cb92fea9eb165c37654f3888e17ea311c2bd0c4553c65498b0b07c22e22a77ca9328de273aa76c04101b2023a9fdcb7d174e2e3c58c859727f553ae10d85bca9d31c8416954e78112112426454e58d6a4792a71c4f50b751a5e34b92aaa9c3121c24084751f31537e35583cea9bb042c94254db8c724a2aa6cc6390da5535e2f082830bf92bd642786d4937f2bd403a89bea9ab178414385fca9a701d48d854d18d961abaa67c2af0bce09b2a66c51f0a86485ca65c4212993012422954c784de51641fc54c5a50a042c2a254c38096011c2a354c18d421b92a5fc6f9252552f619d947ea97710ec2f854b9885a155aa5bd27513e152d611981e2904320841c354b38ac610f429b54b180961152a57c6bd0d7e2ab2a56c4390ac631eaa55d223152552a61b683cea94f123c9df54a5887e14f2a51c565152d52869288b7ca93f4a14559549d81ae023aa4dc113114d526634d869d0c3d525e35991e4a92b1a9c355861ea9274a14552549186ce1a2a8f9c6010bfa112c8f9506187b24182a47c6bb240d52361b28412a91708641ff50e9a1d21a2aa44c8530aad521e2c486aea90b02dc122548384ea4e6a9efd3df0715520628185d0a8ff08441ff543d8ad250f2a3ec5691fbd440e1b39102a8f7086410a889ca8f3140c341517984ea45e2a3bd28514d951d61b79040a8e7193c9fa54718482173aa37c275244551b69808623056a1a1aa35d27f172149be365926ea8d31bc4341546783561b9434f858ca8cb01d417e546380ea12d2a30c0430121517e1b7944ea8bb0864953545b86b60c2aa2cc33b0615515e9428a9ca59718ac965543786b650daa2ac43f2885514e06d8090a8a315bc833527f822e49faa27c26f070d513616991a30621512e0ca8360a89313742748688a88f14b40d9858ca88b01cc1885443822e4df69be853ca883045c8f1543f89ea12c2a1ec639257950ee7c58f8508ce3dfaa1cc6ad07a150de147830aa73310849cc543587aa)))) (q (q (ReplayFast.packedGroup 6 0x5b2e0d59438ad93123c32256c781ee03b429c4cad82c2057c65656c586ee0f6c1d156c38df20d7c34256c185ce4daab5fd1c105ce537a1dac6f507694c560179314a637057c98d56bd811a131a03dc0c500f5469e06191a6a253058c894476780a21d9a3edc6fb0fb54d160899344992f01b464b56bb807a417aa7cd4f907fd5ae61ad828b05a50d761ae834d01795ac6024903f02815a8e1479300ad230124228568386fa0e62b34c0e521890ff61a083fcacc3044c29c53f7865a49229ddcdd71982058470e422581024eea00ec01d0526592c2fe83ad0d521aac35185df2ac60e6c09292e92be1007600e8225011a0a3c9fb4225aca60074a5694d7044a111cb5585fb0d52151caa0c12729d3004c0124225802608948bd449180b61242381c853230e1302112c225003a525ca5694d70e06176c2fc83b92a8202b41a994e8aa830ee4159966906ce0b2a381d4d7003a52b422180250e063c3e29681a91cab12742c84703aa8217f413794d7003a5ac411296832cba12e4b5b82ed2d460074a6b94ad292e110c01285290e0603e40ac950e8e071564b3083b9056639547878f511c3a1c0c7745541a9ae0074a5696b10886009408085fd2d065a44b2e46a58d4a1a9c0844225803a1774a798224a95b112caa04225803a5ac4a6b85dd0bf617f4225965d245212e424b96b70026324c11280bd04620d9ca5656b786a6197434356b5893a06ac3af56b381061312b58c01d0bba17ec221844b0d664794b5880130bba535c35996952a2600940d3951b01f258543e380b9041a40bc2af56b1803a17742fd844b0886535cb0dc0132a26009408f81a70a52586a00ed60f00395abe06a8092ad57177c22285fa803b5aac00e56ad889a5502b55c5dd0bf617f4222844d05063812b34c3b90e420b3a00ec01d2cd15aa639c870aad4f186435756a58476078ab3ac3df1151594e35991fcac4b08341f7557f8b1616448d08207017900762ee85fb0bfa0a54141801d2a3b1114702c0132c4900762ee85fd052a17ec91396530c96007404990b524ba035434586f92d4e1acc8fe85dd244e47fc32d85fd052a007404980ab23b617ec85a864b24ba1a2caf585af0df20354b29826f1fa60b44228841f1c0a55fc2af4e05a3fe193c3598e04803b1acc8fe85dd244e192c8ff83330cb617ec2fe829508a20074b29903f2a3a1b94b3a867b2d4a5a6cb4c95490346093406e96a79fa60ee416856a58462077c0d180bd295b019c074518981c20b42702c3cd23121ae4a5695390daa3812a56d4ad2d4754bc9119631aa5654daa56d1ed295a58c2a8ed03f0df20d94b1e82372a3a56cc868969903b55a868f481ff040a077ab4fc0ad27715a760fd81bcad37078c0ef80fb24895a660248144acc7598c592569783fe076ab4ac025034e3a7ab49c5270861586e0aa8108945f288c63d8a2e853b0a74b0d569190a64c2c2af568f8cba59dc344568d8cba191a783c5a106c13c167828ca31e0e31fab45c2d5032a0f0ab44c2f107f15a1e22285210a8d5a1632c86468f631b2c3d856838bba1964323968184c657d2b3fc1ff2c9e0932a04d40905d935ae7878f2b05e635aab3ec5af26163b0610683d09d7b3af47858d6305ea3b0275ecebd05e20bdc6ad4ebd9a920bcc75e499f87c20f7c4cf43c187be0f02b3dc12d049959e61ed89f6aa6306a4a985677864e0cb432356758bba1acc372867d244e47fab34d669237d59be19382ec9c0b3814b37556f815655bab39cec71ad60bdc7955671809617eaa8ad5151d0559be5b78c7b1711456e019915aacdb0de41cc566b840604040ad56698bba489cb2e4db3840a06f26cfc3792ad1324e2108024959b15bc2b48acc9907324c6d98c8302ca367ab17c35f06213816b178b4a9927599c649816b1c09599e0af81611955583621684a4aa5715bca9554adac1a0f84a564e4d83aa075c0c94e399c9a0fdc71c566589d6119242fc6c310bd598e57683db1565598610685af01760fbab2fc1bd03b959762ee91ff0c960974b24565b89321302b2cd18725ce1a1a7b9cf730dce3ddab2bc1a50b19594e32c91feac7b1a2cb1e8684ac373facb229652aa7f586ca9f565586521882b29c1250731594620f9644ac9f02b405583eeac9b11c42458cbaac9717f43558396ac93192c32e82ec8bc317f435585df0bc20e6cb23c125004959161bd837d0049590ea5786d4ac8327542b189c8ac7f02e4232563d89c61432b1dc4e10a19584eb09950eaa7f2b041f18a70aa5354fca94857116b558e60d48590ac6f0f7c37656358aa60632b19c13b073908960d0811f044a076ab12cfdd004a049c2a2560dac1a2c4aa9cd6250ad254e2b18c6ef20f62e042cb8b94ac5f10e45b7562d82ae083ab15c08d098958a6096839caa6f54dc54356278aca2962a99d53315fe158c58955338ad254cab12cb6f0ac62e6ab11cb2520ce2c7ab10cf511e560fdc748561f87b62322b0ecab507c6299ab0dc3e107be2992b0cc3df077d585e5858597162552b65498a7b150e52b454e561581fa03fc35753f1815e02e4126423184624fc2b09c20103b958461b8836f14b9583e2ee9392ac1b2bcc58594ad15fd582e27b8678ac0b13d4b0256098102077ab01d1d1017a020486755318a5a16329ccc56914594d7e36983ed2a6127e64f483e313f14bce2ee82e70c8e) (q (ReplayFast.packedGroup 6 0x301e1a986e327092fe619c86468cc314c4330476f92ee045c5ad46618d6a1ac411f810b0ede56cc60795330cc2016434d86e30d3e301c5fc8157186e1a142ad83f7203e3132603c059180e408405e46618dc60d4c61b868507ee19823b7c15d0dc65dac603975106a65b6c342817d06660cdc19c8bfd185630943b78c4caea35dac02c869b0d3e5b7405e56db82ba1b8c1a9868506660cdc19c8c2b184a0b44626876f02fe2ff2330c339189908fe33086e30a1208faa9bc6b70d621ad4a9786b32c8209d4399cb630ac62e3a330c6b10d6a58c433087332a651c1e2b487068e6754e4af283e11899198611e95b28a6319842988732a043016434d869f2efe5b6a617c64f0dd1301e371868321d2016434d869f204202f4276855697f3055cbac976b058e063a399c6b30d6a15a431c87078ade2d52298d7510a6211d4243848d090254dc359869b0d6a1a7c281844f189e30ec38385c502fe156a383c3b10cd2042c37185cf180e15440c68bf9058e4c6c3428c2f0e664db4383834918915d46bb986618a62016435986e30d621ad423a8487091a1204a9b86612a5214042848503089e313c5e087210032461cbbe976b2ea65e0c05e4661aa6e5d44bc08660aa6f1acc35a8c51178a315c610c03f2255198602c810b0d361b8c35886b50d3e198403297852f0e5e2cbc4855b031e2fe415f82c72a6e3084342839f203e3122bc5c18918755e260c08c3aaf0f1acc35a912aaf0b1a6c34f855d030230f2330c0590dc65d645e08bc309be3ff405e86612f070d4c34257818d661ad40338bc1178a141c2275751aea2019c2848bc4aea3016437197812ea2172abc0c6b30d361ad434f8503089e2f04bbe817d0b8a156abbec0590dc6173c2d4977d235d5dfe05c86e309c24082bbec3532ef7197434257718d860f8c3764531aef65ddc298977102161acc37186b10d6e158cbbe8a49171e045c4bf82350b9e07742c985a1032a41745be577daeee042c37186b10d6e18dc5298b97022e262411a85cf03ba164c2d081950afa2e12bbbc6b30d621ad4bbb577b8d661ad42b486392ef318ec5b05771aee25dce2b486b30d6a15d431c88eaaee31acc35886b52ee25dccbbbcb632eeb18dc5b55773822a5db2bb8c6b30d625dbe485863712295db635886b70ad62292bb5c69b0d3e08040fe855aaed318bc484576796ae15cc4765765914a09d448557638d621ad435b8a2b11e204444b357618aca15b447f575f92ce0454497575d8aca15b4480554f8466553abadc26f21795d6634d869f02ae156c100818c80b31a6c34f805900ba1572125c24b07a14fde9fb8682aeaf1ac435b97559222045452757538cc259a2ba8c5a9204108fe11f85d2ae9f1b0c1f186eaae9b178c323574b87525232ba4c3db1faa0fe4a2cc2d528b15d1e0408310ae8b585401257438b224d042c5574184ea4afab9fc2e307a9452e00b914aae7b09d485e573b886612dab9cd28b11655cde2238542a7ef13bc9fb5363893a4d8a760c2071d815cd6292960c81a7032c06780d319515cce1ea83910702051200dc0230036005ca9257318c6a25eab57c597261d423607681e921195a1601c96aea2ff14748318543009245faa43d0630092150a2ecc3e306ee0efa21bd48707a9003e2f19684800f0bdc00780070e9e1c4c382807b04f6176421b85f0ae5f12ec020922aae5b03ec07f858c9f7719648d24e49866659a271acf4b0c123b7a708c06f00da392255ecb1f157a0f8c5374da78b2e56543744d3d8b9603942e74bff9a7a2ffc0e38bcc9a7b07140e08bce996b32d40e281c11a7932d669681c71c691d1e6868daf0386369a38cc7470e3132be7dd817102ca3872645cc8b02e2059470b4c8b995e322a644cc8902e23842657c16719693226657816719115cae00f813eae5308341f95727ac2a04fab92c0f503355c8e0bd917cae4349ac17641b9840a0f2c0dc571f89ce4b82b8ec577036d37ee212845283d707ac6fd571b81ce143ab8cc3210e355c5e37d91bca2ff03e48bf5715815602e4287571380ea2232870c01521c15c4610381b4ae1f012c01284452ded5c36037806d1a4d449e6828cff224e340a870c02108a525ce0118021070644220a6c1e921c205324a7c97310ea086c4a7570b81ba5c260fe824ca2af1bcc2e94f9381a2455a2dcc5b91f25543ea8781fd03b95c1e01d8144ae0b03741265703ae062c5446d821712a95c0eb818979042a2412b81c21b043221ea267c4db099e16eab80d0a126315bfe1d8948cadfb16342c884e7084245c474f56fb826a0e72b7cc23b07715bde025829eac970ebc149964aadeb5914012812107315bce2f284610c4956a631a95a8ade3139c2524f1d8d5a1a9c2ad48859e3a22242b288849e7727244ea856711193c762b9856d13891dc62cf819b0e721dc26c0cf871e76360482282f31e395bbe2f18620a893512432d8644addb0d5c99656eb8946162a1f2c1f907ca5b8ab74c03f0e415b9e37c8365251d5b961e9841703f659a2b71c0d3099a421ab70c04b19254e8625b86790bee01cc9d056df8c1a181c7b356dd92825b6e26f8556adb307ec07290a2adaf03bc0f3819a84d70bb41358644a24316d40f69120a643040499056d5897643fc048804326595b4e20486e4ada317743234e1182ca3842b67cee9073e3d42b66c5e32381) (ReplayFast.packedGroup 6 0x31b46838d01192e0c5c6824c9799f6054c68884cd019a325a0a6c14d05530fdc68240d19a0e34040a98d11019a03440f28321055103460a98d11019a341c680806d014233ec101820519f2003468440cd819a0344be94153afa231b4be58d172fa231b40a997d92602344c7fe84751a195f6601f8d1308ea34349a6c41f26995f5e33f8512afab178c32086208197033c06597d399fa0aac6364d079a0e5f4668b97cf891a344a683cc6d0e3f0afc68342ab82a65f3c01f910a82a7345c68584811a2500360fa8051073e054c855871f0ea2003415541538012002c0a9531d897200fc98e431f80de0c7c8555237a21248da152c00d05495f3e0c48d069a0b34141638d06af9b182415357cb858a341a3abc757054d5f2668984751a2d5f1e04081e2af8b0d9c34580e105a5598eb318cd908e63e92b31c46708da33aaa94d5290ad215d42b788e8a6af186c19b84ed26ae1192b0fc56d0ae62d52a9fc35b2d1d39fe1fb8e7ea76f4edc58c4ae9aa7e2b9455e8e2f2cc52af655e8ae907b62ab2572caa716360f6c572553faa7e26847178a6194c229b41f18aba94c30f841ef8a5e93432af41f083df14c1267e4d0899f135a0f6c4da48dba78e587c46d57c384b60b4a703ce030b66381a9e3d3c7117937fe7488ca302d237fabe0c01705655efea9f9662ac4f54fc706ce0d07be5eac1f096269c1b58742b28d9994d60f8c55c4d1f82d205bc0b88d989a37346c17a82f11a3d346e68d82f31c19493e57f8953022e284a79dc9ab250a266a442c8851e7522de45b88ba9bd34bd44794de3a49e378a257c4af1bd212b468844af895e12a468757bd983601645f157bb8096115abdcc049028d44c60f791308e63094c39857b780b22ecabdac0452f0d5bbe2108454aceb1964b77549b87aa08141e74963845a1732495c22d0b9d21d643a8963022a24aa9e3d67511554bd69e3949b1261269e4f789a704ea2a5a73cce0925ea39e2bd9c6ab0c7e4cdabd8c35b2f5f09bc99657ad843622babd5c3df07c22972bd4c10503692b4e5448ad307b62c02bd3c1c322cd5e96b3b977aaf47086c9ca57a188fa3ec2bcfd227089d5e7628e94d0af3708540e557998ae647b26dcc2f505e636e2bcbc6f72f2b0d6c342579384de0c2269fd16d0c911d1e69f8746a6971a9c9a5579183860882bc7c6c90dbd5e36429918709895e2e0118021070556de28b86932b6d5e260348310af0b0a2cb145783804214acbbec5912e22162abb6c30306560f5410280bcada700940d98e9eab0b1ad40d5958503be5b4c1e857638bba008417383812382457c1ea84e9036612929d5c44d27555d66173932d2df30c3cb6dc0d901215a3e145830a86eb18dc950410d86ea04341c455ed83da42faa93c6e30ba54f865e48c0f981e3182873c4e922891de687387788f271e4c515534581ba44e205ac47308fe02d2991c59323f143e644888af022e21a2810c6e30d1502d605a8c5a981f11cc62d4bb7abda29143178a468f2710fc50e4531a1ea188205fc4bd21f101665db810b0a62016405f8535181e04542b48792985b38bc47f47938d621ad4a9386b10f261a743718903185a408499185d32d1e4742991c6b30d6a140c2278c54985b1ac448189190d3a1b8c48a93230c9e19146168679268a2364b52823b0ba64e8625d80db09ba143a9a2c33b0d621acc48583410bee22341378311274202344724c2d8c9e1a7435887931232191c37184f10cde172c2e985a90b4e08e411d91d121f648fc46c82e9185a0f7c46353238d621acc48586e30ce613c42e5859323ba1ba2607c5692ed930261f68a2c976f2edc2b88059176e1ac435a856f11e12ede5db86b500b21ac45ad857511d12ede02c85310d6a2edc47986b10d6a0fb44784bb7817e0164085816302da05bc6048069176d302635886b72d4a07841dc966b17ed2ede35886b7177e5be45db4bfd8476173a05fc0590d6a1ac405f8bfd1812045c81c4c0997fa1adc358934510cd2ff635886b70ada0454089892e817f016435a86b72ec62ff405f95f897fb5d8c35a857510d902fe02c97630d6a14c4088928b115d02d662a804b2f0d016629880bf00ca0164bc386b50d6611542108c4502ba0b1c0c482bf0302316c62e8c37181e30945fe807109a24c8a02cc0bf00ca019c02c815d0a625e0c1638189058a060462a8c37181e30745fe846908f6033c076931b18b6318439690a11ff2137c28787130e4e1d0c2d884a700f6450405a8bdf037e023c03380570d361a7c1638189030230dc1858c0f0aba156c1fb84eb189a083491f40bfadb65e0c05f853117bb120c62a4bcf84a60c5c15340bf80b25df434d869f2f1202fc0bf90110ab502fe35a86b3089e12fc253843302ba11dc05f978518122f5c38587131f9102fe35a86b3089e12fc08581e3031a12e4253815d0dc61a7c26f85512eb2173c2c5851327c202fc5ff80610e161c3c389874500f22f3c8908bdc99cf07b467357898a62122463057858d661ad4030848908ee030462b8c4f2f022f5abc1c53118895e0625f844eaefb14c4bbe577f897e43e2bbec02b17915dce35986b10d6e292408b897eadb714c45e44c0781c60c42330d4af0da508fe12095b280b31984298823f00b24084b468c0701795a36371822d270b16a42e750218dc6169c28085ca980f301c615c69d2d19))) (q (ReplayFast.packedGroup 6 0x4e52572cb6528d62602530ca6115c9505678385a1282960b61ef90c6b05704140dd5829824604cc012579183ce5e42c05c0e530155e7635a979caf071264bc156d581b65b52380c0e70e0151c637d947097fb1bec5fe5827876e40626fdc6cb1bf533e60738cf8af0b0eb4bc2570b82fa5c2ab79c6cb2de55b5e0e096d6abbf0764aef569783a65a5ab86c06b2e195f0e28e9486a113080c844577f81b65dfab5dc0572d7544a60769128acfb139cb3e557f8a4a55faa5cc427297144be00a912eaccf058cb3352e98bbe4ba29acc6450c9613b49ac52dfaf860b42678d2df19e2189ac12c51d20aa162c0db532781ae4c9a82fc04720bd5e460619790b04704fc0a180490f555f3618b97ccb04308ac2085197830e3ee2152d0a10ea20a948cb566388e23dd27ccc045084212f4229415389ba054a670c3cb015602b46d9940901f65f1a66fc205247d101e20386e499a7334cb31847708de11a466b4cd399c2334c241847b19bd334e7cc848919a533866708f9aa60f4c1c7b1581f8272049c99e581d826a418a960c6d10d1a4b02c0dc5bb0af613c424784c0a8070ceca015073ae4641cac0cc3eb1ea9605e1b18237083150be1e6942f2a255ffeb6197ff1e8d4bc63639301056e4bc242ec6fb10ba47eaacec10b2b396056b4d8310b02718dc7eb58118d8e412ac07c6510ce560361db86e08ba308d42e8580b89c633fac04d3530a855b16b62831d1fa9601e19b82d0a663138c99857d78d6a47f2a40c6f7290134f6219922099c333847d845cb9a7a143c2e54e95afe23f4c1e74e21889e115402284c4998f3a547108165198d4216035804f01824212380c4e32fad001e129805305ee00c4035874f000e1c4c38287012226043413c58058d961572c01d57f094202f4c00c5ad2cad5ffe271948d23d6039467f57fd893a5d0c29681410092010495c57fb8c9619149fbc3330ccd382e37d92789a33194468c4d1da7ee1a2a38ec06f0e39346e7058d1b1a395fe6071824cafef5e2c21457f58aba03e4af857f385d609b21deced9077a3b7abf8c3350565419610a9064afdf0e5c35386dcae47147483185430092114c010841f0aae5c8c2ae57ed89f219e2bf5c3e313655fa629291f8afcf16d41fd5501aa0217cabf2c5d50d1a4a4432357e39a061aa472a57e1887a14fa4e3c115138d3b1688d864a9c1f3aec762839f1c1d088e30c822320e20e0a597c43d08762cbabefc6cb22b931de0b2816718ed5f760f48220afb719f43724f9382da3e4abecc16d22815f4e088811512915946378979480bb0174b284e15836a06ec103858a9c1701cc68d8e0b05ee3852be8c017003e0502a42c0ad2909551e00f80232a8e47cc22a4a2780924592476c395248921d643a88ed0226045c45048ed91da044451357cf81ae0252be5c1df00820772be4c04700860782a00c0ff28015d9e2d385cd09be157aa1ac2e72ec64bcca1a5761a0e20092b53c0fb036d514e0209452ad2f03ec0fd81b6abbf035cae3c0410121548eb8182491d21506635b96450d5d4f1e325830f09d24b8a425c84b277618e43198b9ca777212c5d185ed1096577a933c02305da0ccc999523d8bd6340a809c6f1202548e61d69628a24f0b9c18750c589f219ca855c1370551427e32c96cc9e8f1be41af868a8ed319743b44f0dac8a0e6a761c4490a8d3afe35f86bb152937fe29384610ab937ee2f295c69bab15a436b4a218042006409f496592ca044c08a892c92cb25940888a2892bf37544af8111144137560898115124935964f189d509f2270a6aed7612ecd352e2738f4699fb33f46b28d4b05e235726cdc9890222294a646ce1b1baa058465f4c7fa77631fc6cd816f191931fe0b4816318fd3386b31847f19c1346631486729a2f47fc6fd8644995f32bc6ff4d158a3a5cda689c6f924f1344632796d09a1f0dbca2791be9a1b10cca0c4d0b8c7217da684c2e70c95341e95c84411a0b00942f582eb1a07127432540a98152548c07296e10989340626090fd098d33fe19c9238819b033c06648dba78e236c1f083e3117d33f667e8f0d05ea3b0a67ec2f705e63afa67dc2052d2d33e6196867f06d5325e0228c9298db199c274864a8ecf54a46eb471f81125a521a4c49723490aae25e90b285530de41cd41538972143a065cd1701965f3c63640cd863642aa065cd052f961d9c68c80570e3e344407080cd02a6137c05e8cff0552345c336831301960aac67e860704a60a9c3a6875105e21d946818349066234223b3c0570e3e344407080cd02a6137c05e80cb06760aac67e8333067234241fb97cb224d1c7e68984871a2d184e868841088bb214c322441d883a1172279c1ed24cd0536073814c86530ca415942a98e3e3402111c6132d4d054ebe48d0c829b0cb486240d18dee174a066c1e51a0e34040a98d11019a5f4463682ab19fa034468a820b041a081c67c8d0919f648f4190839f00da088c3b384f30299088e0688d15041633e4be88c6d055633f40b38d1281a35f4463681531a2202ac068815d0e4200fc685847d1a2d03460a98d112fa231b41558cfd0b6e13340668d071a02014c0f280d119f208241018d0919f60c8403680a70e8a0aa411140d182a6344426697d118da0aac67e80cd2f9234346838d01192e08146848321073e034430188531a1e01c484f4c97afa2) (q (ReplayFast.packedGroup 6 0x5b4aac2c0132b0940960099024a78b004c9e2510580264412b87c0132e1d5d4e00997529c93004c7245525802654921aec01306b959a60099668adfb004cb7e56d980265b62b6ec0132db95bd600996f4adcb004cb72569580265a52118c013046155fe009957e8bc3004c2f04c938026324a14ec013053945c60099170ac8b004cb2256038026580aae5c0132b9556d600995b4aa27004ca894e9f80263a7a99fc013267d47ce00991f2a21f004c88754238026508a87dc01321f549260099248a47f004c91f524b8026492a3edc0130fb50d3e009834ea353004c8d451d1802647428d7c013235d25060098940a287004c8a1501f8026407a883c013220d4446009911086ab004c1aa4feb80263faa7f6c0131fd902f600980bc9fbb004c7ee589189e26242c79c379075a20baa5ed223250a09bc085921b297a3b4ac78d11b23814cee009808d1da64254b5e96d903c1477621f91dd267563be2b686d6a2af08d48ab581b98f610ccc0d58ed832a0b5486b56618ada5982c75c2d50c8d63a613a9500ab3b567486358e7811a0c3ac72d1dd0da51d6e081875a9f5f142c7d44fa381b6143a731cfaf1f4615e473154ad8026177424e864b05d66394a56988cb1cb004c24e85dd0c960bacc6f85150896110cb694d0588923412c71c6ab26da191ac70d343041a1ad48f282e907e114560098e550362127428a8507211e1da41748648b1bf004c72a81b323f212741e58ec50c92407c28398dd80fe1312a6fc2e729be342296ac44d25aa151a683c0131a0e112495c58db812e4a940208546ad975b2caf558d9acee635e06c836ab1ab0eb48145163a2c60f2c72a58d389de445a8b1c49d1a0619242f19162837347e49b186a903715bae00981ab31a647d409b98ac8373127468181b90b1d0096009988d2dd60092c69c2a906f206ac9b197c910065522682c01308a639540d98d04b1a31abc88dc0132235633e295858ab19b0484aecc0132bb1632e04098849a230b5468858c98676631e1d88410b18b004c9b091f505c66232c61d69d03c563062208542ac8f004c09b9646b17f1be434550b98df642e2c5bd8b7073562f609d8546b17715dc25258b98aee066ac5bc6ad0a8d3e2614991be9def3e5c77b86091f115a261ed96891fa962d608a937cad9f10cc8bd4e1dad9e3872c59c13b0a8e1ab41cc58b185260b22c57d30d0d5247e2b04c2372c1162b6356988d31570bac1ea555f8092557ac54c2e710060f4c355820d21524702c53c6af079a5c82c52c637172d41b61d8906c902b04d440a98a38d5a1512c50c6450c960cccb904ac789ea13ec563508f89fe423aa85c6b32a164f12c4fc6b52c2a150482f589d8dc61a12c4dc6e30d053aa633586711e8937967548e6303823792c4cc63715d55d865be8597171d5cd6272973484cf2e5c2b48b5880af107c02b8fd308ca214c89e80bb0566099c3264057b13600fc15c8057083e625c30e97870a3a62640919760b13700fcbc3841f05721c84057902f08ca185415797453133418cc4bd30108a95e8623597a0b12b3eb47db84671f8534c603580711a61624e7ee8546b12310fc25b4abf87c62afac47d8290a8d6236296852b004961163549844b117061c7b758898bba5aa6c2797faa1cb4d1cbdc85fe9c67342427491c08633142434442a5873e439418c82a50ec937deb6b96a9005507d62f582e50c8d07ae0f581ef03d207d471941eb83d6079c0f88e0083d707ac6fb58879fa6191ac42c2e70619620e0d9852d02112cf680e95f4879308141e497a8965b2cb421e8b3c926b02ac05c8512926724cc49a8946b10317a42f59828b0a3614480e574580ae00ecba2587f8a4a156ac3ec84b1ee95b7e7bc96df1dd961eeb3683eab0f317a4251864c9e83259443b8117114536e66dc80ca9e4b3c946c882f31e8161de7e2866d1e7d61d65d68baf0c522e9ac39cb6f0ace2e6ac38c3eb2a261f1ac37c4a10b1e164480f86a90c9902c6bd4982b01625e0cb22402b805603240b58060b0db039c28956639eda598c7b25627ac4e54e26abc06f00d6355ac35c2e72da1473e35685210a4656d48e758698b0a4d042a249af898a26bc260586785ca09b2c32c49d2349618e36094f4b0c361842b8856b1445618644e85631131617e2328560af2705fc124476380e65e4a03dc07b0ec642c2c2ec4e30a254b0631c92c0b0b7418ca9458599fe2191297ac4e9094937a60cb90c898f3059c63c4969a5ea37a44b481111459615e16a974cb0ab0b8432458539d7e1b4ac28d6651031613e33291a4b09b24fc08b8a88926724d4499583b84fe0a340124935b07625541f189349fef3fdcc24495f92be239c08b889ab09725fc31b8988b09314747ff8542b08f22948f688a6aebf611cbaf8113022228aac23c8f110f2045c4525415a82a418a4f3c3e107be279ab3cd67914096116084933cb0870f7c37686910781366e6cd8914b0831aacafa583f9dea0c7478d583d87b64522c1dc3df07b624fa75ac43909ea158c29f85c1038e12da704cdb5195a3822743ce871d0219b475a4e878ce219ac743519d8a4a4672c1cd037250a298a4aecb3b12ba49fc5995837947624a410c8a0ca33b46742c558358b26416aa25c593289560ce32186aeb063240446b821910ed46762928361233a1562c17cfd305660cdcb68546b8382) (ReplayFast.packedGroup 6 0xe72ce3d94f2b6a0e72ce2c3790d6e45945138291055166ee01084613375670e23099b8acc30decca78ec32c8924fe95e86d10d1e1afc45e8a892cc224fa8dcc3ad2c8a46e2c66c3a90d5a148cc3bc5212bb13aa6754987684db0abc13651b9adea007caec4bab974a18ac5d54307860e46e2b98c3ad319a59b293ac97112c249d449d52638522498aa5bd9c30c5e5cc2136c2e304d9289651294b7147549568d19254b387260c315897cb383042c9084aa9954618ac55459bf86ae4a5a9b5ca8113e249fc49d4e199c3205a465b4f53950a18d45404205840a42a27a6c1a729d139469a4936b03460ba405e4df79ca23d3465b8f531d1237442bc8df6b2e706c4a9e858f0d5a3b02a9ec1b10b212af676087c69343268455e529587724b7a53cc68f0d7e1af4a9e8a79252a2a826aecd5d0c56587a556caa70c562ab254cca990c562a5ac41c3813105587eb0f997284b70d9416982d104b60cdccb4414982920e62881c5a5220566f6cda8291050266cacddc5272be166e6356837d2be166de54f8565151166d61cb839d026e5912cd9d6472c8a0e62cd8c20d0412157acd7c32b2aad197e32f80bca5230f6494859ada4fe2a5aaa1c5692a8566aeab79668b35354fc145835b1fa60c4416682cb075a01a2cd3c5a130116696bf391ecb347145c2a25311888e4c42cd0c15532ed65eecbd830ab33f10e4596599d888a410accdd967242d197e32f8686afcf4be41f097e6b333176c365851d2f864614222950aa9e7176ca795239852648e2ccbc44506f6653acb1c5a93011642635a9908ac9b01a41664f63ac9a32fc23c8f62b05360a483157a98a3a162c2c899630b5a5ea2ccad06332b21184bfa4a5f9fbe29b454b8aa7116a5e8c52f599385264c02cc8c143019506bec4681af0b2143ce37b90f2967f10e459f598f875a1adc1bc90292cda0a041488121267a5342cc6cfdf154523ae2ba856911d5572e99e8620847b0eac1f49171047a572acc5c4430bf566261ac806705a5661eb0a8140b30b021426259578086011c0f142318462078a73fcf171cfe3c2a988d3110c02049ccab575daeba2d642b988eeb3074c04cc0d4d7052a53a2cadcfdd32b565fe07f9698b2fb02b405d851084cf15bc1335957ad561acc2fd86a90d46655a637c74708f211c46378c80929f196c97048ff929e085410c88fea2d717ec8b585fcb2f303e409f804732f144ce1029132b2f7518418659798c0217f42269024a3e7180422191f2b2ef177cc2848e190e6238403a888aa73b18e49ce597586b64cb2cb9c8fd0aca23aacb8d2592cc965be1ad82e7255165b628e8560b2d718cc5d058018a4a6002cb4c6f90d0909ae1358648b2cf147cba159658cb21a0acb1c6b50a3e1abacb0d48729d164aec9581dea21f521c887594f827a653acafd95f0a8a150c2209828b2bf14847ee982908921522caec5e70d521794cadd8290a8901fe262858b00fe6232a3cd64703c54ffe37b94789a3b1bdc28193ff1a3a64b2cacd7c308a64612cabd05f0a8d55160259544b2ab18e45b25953841a02f2ca8c0fb0375653e09494e8b29b0fec0b68388b297049cc49594984de3f6aca3c34121c56516281921b2c56425402596eea0770ea4b36837920760a0414886b70bc65346a0094d0b287149cae2594181f60502c9fc49b1a0164f61d8885ca52f0ec494b593b86f20ea441759398d965c8ac9bc3b10fb564d610a92a6967b0dbc1f08b3ca11b057c84659338bc65e72c98c3e32b59602628e980920c5631e12098c6b25f1684c3f592d8dee140c2e9592baf9648aac94c64f2be9649e2518644b24b567c2e759238abe15642308852b2431adc8fe591f87c6416c2c99149032a4d0a9fcd3f920c5434e37d90d2b23b0ea495152978df64a5ac8dc4270abd64661d4978525460a2c1ab813705a60894390485d847621745fe5917825a645a59ec6c30dda164c1d183a50dd60a840a5864f1679645e11a81dd2112063ac8ac6630cca02f2c89c44f3223115421084c4b21f198c97284e5234938967128ccf02ca3a72c86c3b12ffd642e1c095f0b2131474ae259079fba1512c82c1091d8653a2c5bc547316e148c2908297050a53a28c7c0ad231d640e1a58e7386b202f26fec0ad066e1c841664245815e02e41224ca183460d72644cc89194239cc0b48dfc994332246505901a2361932c7fc01705d9630ec6181e0a4fb533493e58fd827659b2c7dd40321293a0e4b984529917322c74158f984121582c7ac2cf31ea0b2ac7bc2cf059600fcc7ac0df0e41543eb35950eb00f0cb4c035519840a5462882c3632209090e12180bcb15b036404a4013802662b2c4fc013313d624e0099892a6b7004c9ad53a580264e92847c013211d6236009988cb08b004cc22588f8026623ac40c0133101542e009950aa0bf004c82f51cf8026473ac1dc013307560a60099828b0df004cc375871802661c29acc01326b1607e009981eb007004cc01580b8026602a66fc01319bd2176009885c9a3b004c68e542f802650babffc0132ffd440e00991029d8b004c7624f0d80263c326a5c0131a95551e0099546a803004ca00533d80264cf2ae2c0132b89506600994188ed3004c3b4471f80261c7a851c0132145325e0098c96a46f004c91b56e180265b820a6c013029933fe0098cfeaedb004cbb656d38026))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c1d4839d072e1ab4355837d06f6579caf881312372155cbc190032e520d5ca76966f34221792b94c2c908220ac4b9458cd86a2671a471c23d075263322f2c49b098508f611e850b11c60d442f29a2f345a68c2d1ad16f003268ceb32846533e767cc2ad5a2fb45e0ea428e9a3305020a44d00841f0a8568ce2f288e306a268c61d499c6b45f08f42858774b38f0e5c167837b0565179611e850b075268bc23085e5345a0ea41ce9691092117962f2979d06fa0decce35a2f847a142cd178f89089e334ad17c3a90bca5e7436588153371238e11e88e30a1668acd16c293089e1242d15c3a905a5238e1d488e3073a0a04c8e839906fa1aac353966d073a147435b85492dc26282471c8e307520e4c16948e3825204f440a83a9072e642414088e2847b0d9411e5449a8560e6435686a70aad2066ce4805c848f003c429423d8752091c11e86f90832104c81690a503fe0fcc19c8688847b1be420c8413047a59b409890911032117c8dc48198df22064a245a25a2a64536b1d855e848f1be41d48413083207fc123914d07e55a0e848968302b545361d4903b04b540e6d0484549c5b174c2e780e70d0237ce270850e99e737cc7168cf29c1315c42ba89769b433e2c23f8f7e99d3107c8174cdd8af233a2420ce0902d605946d0476d8eea4534248ccdd195a1234240848719ad016e248805b10821db26d6cdad344a11b423f8f829b5b3df466484731ef5369681c856b0aea259a65ac5e31bc531c62859a2a8e8f1d1c638846d196a032c6d681c31b4968ae2278cac9bc71ec4ca194e89bc3214c97391fe9b5f4b84bfd44af895e378c6f04dad9b5a11b46d74cdd995a3374241847b19dd337666e84891f5157deafb9a29939215ac44659f3817244daaa7c4c110a6334a90ec02108a9444e10090c29a874d1490e4d23827667ca38cd1ad089d09f601882f722261c6413e4c779a4631dc6a14cd9825a553a656ccd9195a11f423f8cf2995b33ac2428fc2992b32b464a5a278d5a1484ca7839ab44b332c2338cccb44733dc3254f61b3921084d0048e385a23d8496f97f10df6688a46fc8e3120213dc46f5a23848e1042d00d6453401238e27a84fb11c56886220994eb43f126c8dc5a1d8a26138c99991b8b43745c4822864ab4333ba40b48e12b42f113c22a8421266600842f4864b06660bb40a0966cb42b24d438090a32349684ed0986070c123da2d09cee30c0a3bbad08cc930c95640628784e321466402d07c50b0e024ccab02cfcf16922dacb028b96b41b31b432359d7b3ae29dad05c33305d9496e43b887310f2496c4364261b016402c63685e904c1602e88d8646a43b1d841ce4cd99f5a3e942458cd8a197012422a43ab87561be4161921d0832104cb36822b3016432c343580bb016481283fd07f0821682620f8774b40f008400c8140b40745bc1ce4247815a091a83fd02d126a41fc2894247816e091a989c4df30d94c1eb708421051211527b0c2d12fe2104a3b6c05b0ed93d6e9898cc499733d6c7b0848b08fa32e27b0ccc508fe3d82982d1390e4204f41ce4f639ec6680a71bd307260a38dc65f59f3888267cac66d8cd0a8615142208129340b5984aec4f43888e142a754cea91f963d0c3378fc2b40733147b784731ecd179635585e50bce6806ca78398b3ff24645cd8217131567f627a8b48a60b4c142338cb8a05b02ec816424f872e0e64023824ea4f713dc21c9220a43b060c93d4f5b9ede32fc2428f5a8533487414c99ebb3d60e72cfdc4fb284167e621e85370d2617c2cfbd1d12f95473609791cca8d760b4a359036b3eb10ccc7254a38c9e557295fca67126e296453e8a89032e0f028cdc26f257d29e653c86d0a18b528c540509789f24314ac9929b0cf2133c18d81ed212d05268cd8148ae8f0d3cba380bcb1ab0a4cc6a58bdad2a62f4a7452c78bbe3fac8f951cd846a078c0438ed3239a4b1c2a459f3acc20e62cf8c3ed151121c62b78870b3db0fb4464565b8886596accac21512a15f4e23095f0a7874f0cbe988ccb1f704e40939024b17b069ca8c9870aac74254649962aa90b5a8c14793cd06153d06c7d921a92cb3d044b288eea8f7436442f54278d961474cca51a9a90a46a22f0d5630bc1473e8e798bca70f51ec9c34975888e18024a8c951043625d29c7d9f1284e4e3c58756dd81765b72b30c6ad2cc15cc61bc9730b2ef176ccbb43198dee0c621b4c6fb06d165fe2a0997ea1bb1bec86e598b8a0613224b1c5a912c5177e2ef998a9a6301b469855c38a42570a6c0c2ef1b014f1e9e386468153020c05450738d9241cabd9c3392f6544c607a91308ee307cc3b8543f887250fac01c5253005551e00b9546ae871494ba1400d8642003205ac48b01695d460729750ac8367b4b2054b98d9252e214ec29d336967c64a68873043625c29c3d387124d67be7b08f6708ce3dbacf6c5690ade2712cf5c04922dd67a60d395b4b3cf0ac41a582c8a6eb02149ba5431a93650c2cf2cf8719a211b47c059e388c25a4acf0c04908ad677e8e881dcb3bb0fb4cec59db887a10ec46e525f8522497acecc5690aea23cacebc43d14e92b0e21e843b1585675635b851d20c65f0c09495c484cf1b3413359d387c22db2ce8c28105220e54c8359cf86f259b40949908b39b15a42ba88ee9c5b058471659cb8a4a5712ce4c2910092) (ReplayFast.packedGroup 6 0x3a84b819831274e23fc46a4d8182b615540558935260a1dd2689c39d072e40a407e86ad0d4e0dec6898d8122de00ecaf89a3505a659bc0074d819a2667ac1ce916f007608f4814839706f61aac35386ad01fa360405680ab015e0bb40ad8db32ffa142c11e902907d6092465788db059e191c9218dac9b6716bc323856124860b3a6c0cdb31c1602ec6c04e0b817a59dc1694db3816e36061b582d29a270e5c1ce902906f6653c68986ab0d4e1ab435b98a1093e126c35b83970d5a1aac3539029314240241ce80fd1b3e02ac6c04d9f82b616bccb64d81872e0dec35b86ad0d561a9c81498a11ec24c142868e368c9b16bc35586a732da109c23086670c99348e35399b89a27128ccb34ce18d562054b224bab975618bc31a8ba099b32d2ca32898a967f128cbbe488182e23a4a40cc6a70d5a0834c7c48158936192a207c40f13c91cbe9ed8b608bff12848d0440f931667fc9668b4a8753068c1d443ab881e077a0b2ccc51d26059470f43a987d24d22183c5e5174d0a7643f88811112221cc98888e847b382c11e4297a2721c8401d839c847b0ea414e8297053a08f4cde802300420c1c1198d9f025a58a4bc282c305721044b79904503ba40b46d9914530f10c1ecde801900420a7411e80691a861c8405680ab06c610441f981df207606ac670911b34190a76aee823d0ec2350c1d5839c852f0a5c11e86b720f20a4c9018fed0d4e1aac1bd9745053a05e42ae88190bfd0a7601d9987088a17fa14bc297047a1adc145882f06ae64ecc8e86a70d560dec3b0974508220b2ca26968f205a5fc49ba923f08c266c214bc23d052e0ae4161803d05020a74b3683990d5a1a9c355837d2c8a5bcc183872f208a40b48a286468e5f1044c1090150aba3e84429977c860f08f4161803d1a861c848408410853b08f414b901b05020b0c01e87612802104414e86a30d96212c183881500ce0484b7a81790e5e117c4299a1a8e5f08f4161803d215e66c42af900f0e5e113c98389ae8e5f0f64c4a84312c82139c8b8923f1b0211bc79243078d961a8c8578fb90e4202bc18384650042107c2a18140860f212ccf78307098a6884b774307ad623d84bfd429d847a0a5c01e828128020e4c35b829d2dea05e4214855c853b1adc11e8297007a0a04a0083930d5e0b0c3b084110e4243ac05680ab015e0fcc81d85e908ca157214bc397047a0e7401d964506f61a9c356876120520a5c16584112fe20cd49b883f308c21cba14bd029072e08f41ce803b2c8a0dec35586a70d5a037c15e966f0e425bcc0bc8f1d0aba363c429864c847b08f41d4885d060e0a72142d9b5050a0a5ccd94307b23208f214ec23d07522cfc14e901b00390a7659f956b047a0ea459f829d00463fb4183823318e23364149982f0591336611e83a9167e08cc1139683046e0d4483c80bd0d4e3c7427599b8860f08f41d48b3f053a00640108fed060e104483f8cd903c654640ee83f31b6602b4b2d809299b3008c0968c712fe262c2183c23d07522cfc14e801900423fb49638cd9025a58a418381e299b30ea463883510526671a638c0210d965f4a59fcd13167e08f41d486b718e20e6466c86e51a46074c20483d09a470ea411e8399024a04dc1cb86b708220f9c69195c525bd348e293914299b308f41d48c71073204dc09d8b3f195a41fc88c901109be50aa656d039092131c611e8cd906f60df435386ad047a0ea4656901b2a5257c463888190922137c84d85132232118406d9478995b0dec1bc86ab167e08f41d498b32c663d84168826334460cdc3264b3f86ca409c6918b3f047a0ea41cc8137024a55a435b99bd3286406ca94987c991b44f43ba4b3fa04e348c6564b37967e2d82594cb5508722cda46ecb2f165210ec21e84fb191a2372656c39306f20df4353823d07520d441b1829124e232b4119818b02ae078c05e830725ae597a691c23d075204ecc5998fd07326724691845308420d441b1837d060e55fcc61502786ca409a4e0c43b087a2702813c3a9047a0e5c35396332c520e74092927119592ca621d843d165132b635386ad2a5257c498988191959400e8c2841f32b108f6705823c944f277431b89e2847b0ea480d823c91c7126c8af423d9a2608f22f2c97f16fa2b8c6f48aa4847b1794471823d144e400c813509b90a6137c7fe851301b6131a813c85334560a4c145829122563402801c5e507521184801839d07320df4ada50038bca289c1d486158d6e0b4c02383930502378c30a82d0944f179411e83a92626289c1ce839921760df440c84c3084e56d2513c23d11c61794513885306a20d5ca76909b05260a4489584c3126a1dea513c5e508c661b436588e30d6e664c8018a270921400e2f283a9103212422f2cd1311c6179411e83a920060e641cb9079008e0a0442592632372579c16892df1d2a5fc405d97830822409ca2455e78752400c1cb8399008e41e442592632372683c7b15263aa523dd2801c3a90d5a1a9c1be837906f657c493191b92f06579c16892df2fe202dc05d9002abcf0df435386ad2be2498c1b19a1d07523d8a84dc3a9319a68aa2f2c3a90bca57741b2974b207607fc84d82d0a00710442d794488bcb1b2c11e83a92076179414582810522400c1cc86ad0d560df4af8934b0562687cd1150038d961adc1c994012b8a0484bfa45e5a076)) (q (ReplayFast.packedGroup 6 0x1732094c05d0d6e47f4127966d025240a4140837900ba0a447ee8543329e107c7b098c1047a1dd4b8a8299a32a1932127c23d00ba37d4127882f05164a8cb5c86ad0d4e0df4d0382991e3a16a4af884eb2cca679c73982d285330a64705916f0082042ccf583eb2cd63fdc89b917d1e0e02ac05c85cd0622143c278833b061e131c32085c30c2a3d4436e976f0c76673236ec6dd0cf2245236ec679339918567a885751b4a15ac57f8ad120ca2d422e1c8db12662984bdf85751ee62b4c21e8e611afa070c753424f80ba093c1cc86a70b861bcc36e45c3849e0e641ce829106fa1a9c35682931bea170c89595f08b87093c1ce8399052259141408df500ba2bc411e829304de0fac24885c318fe236c92d86a71b6664bc78e884b305640446f28cd1090614122e1c37d047a056c05b88731b664b7a127cdf5049e0a4ccf58600849f37d4d03805d21961b8411e8df5340e12441278ff722e6156635b85c2849f37d4d03805d0ab2093a2e1cf1d203a157caec87b1230d1566c9686f70d6e38b402d86152cb114167bf8ccf090a3e52127cdf5049e1244d03805d0d6e170c28280150082576435685588a0b1414d038141011e03fc2acd0050ab2131a2e1cdf5049e1244d03805d0d6e29bc00a82912bb23c742e18e2d05a529be2489715029208f46fa824f14dd3fde0fe96829fdb175c2f892b5087a2b0c53a83db15dd3e8631d863912113c9653095bf2f7d29bebe883eb0d6e45bc04b826f072632d4425816514de3a846bc8e5d0386496a705c6f32fdd37d66fa8e09b1460e626fac129027a3c942a18e091f42114c20f8e0b212237d47fb87749c1704a479285431c163e86ccb91c49e4b1ab4c3b4e0b8252017411e83eb0d6e1b848c28e092006509c7058caf11b647f4755c84b1cf333447c384771f29382e89b917d32c6173437b97149c131104d024df7ae2a143c05d82ed320137d6a6699669b671a9cce14da18be618dc59785f4849f08f41279137072621cc1694d13abe65912670c0e1052d29be46d8d9f02c9091e05682b280bb08f402e882f05164a8c35686a706fa0de453796b9048e45bccf5801900820c3c18882e106b2344c1248caf11b60fac35386ad19c257c4b328f1c99c34064d0a952919c1344e89b97f5017224d423290192a5237d2670cda1199d31c621d99d6848f017441786ad06f64a8c09e9a010d4e1aac1234a6f852e01a406f8310848f5fd4213845f03771184bfd405d80ba429c537405d9a260a4412388dd073201740a080fb004208f40dd901919c231c41e84ce1a0320a440a080ff0042237c36497f491bb0de4b22926719c1091e53790a71a260a4402e8a6f048e4064140823d0d922374b2294e9073214a407d8db311be5fd26d9c7c701723b04c2f4d9f934218b453048e1815e0dac96f48df88ca4b9c42980bb04d5237611e829100420504c3d966d0bd2142c04b82930502685c6cf8db30a16092478288db11be3df46ba88dd11c1367e23096f30572334a683c00f0bc61964b404a6f9a260a4c148805d0376091ca948281342e08f412486b715e25914a748399196a03ec5378c71b0e258fccd84a6f94de3ee48c3805a94df32b416182b92cb2588470e989514da18b45374af1804217a40a083992cda1a9c63784273371091e35b824f0d5a1a9c35583792c8a66e421398a08377344c149805d05220a04a94987d0d6e06ecb228cb4837754a42938c7130f90176689829105260a04137823d0d6e3f74d0080210bd201743a3878d03760a5c16182b901c202acaf2868702b6193c32c824706f219341e786af0c8200942c9854f2d2610cc35c824915e2341c37482492e0622f47558e789b03242c2b788fc9a0f15d42b88b95171e4ad459c4af19c3a58845368d0b14e1091e3438659004217a46378af1084e091c59fcf551e9611c47a742479342298431699ee837701746898291050268040dd837905221d1c2f48281339e091c74a84a3237a191433e82d08e8f1104c9f4247acda08f401083790c9a55bc123841f0921091e010864d1d820a742af41bb80ba344c1408291340217a40108fdd047a092446a81bb048e31bc7b0849f0936109c04b8b3f07321d1c353956f1b3d2cfe14085e918de109c24d823d05223f7435b8393196a2cfc056836725bd2cfe1f58caf11b62cfa637d6490c892cfe2f484311b5a127c2864af19926592468b42478bd200840ad80b7015602e417688150c96091c2868f6119a523560108b3e80bb08f46898281052268042f480211fba0a4c13786b700ba0de4b3699cf0d5e042c364884b11aa0a5c03480e101561f1c32681951a0e150c2198f6f11be2bc47048f7495e3237cbcd85f7162e13dc57848d5847a344c1408293052201741bc99cf1fba680474a82d1341e68242a14873816e02ac1b5464d836e1f1a14ed66b21d60f4202eda01004209bc12488d50732570c353809700ba21cc14e8f05052e02b405580af05da1932439c5e909465ea214ec8db07d609240dd829d1b4621ac43b887311be604a02eda012b86025c285839900423f740ad966b22fa02ac9828c6f00ba151a637c3eb04921d1c6498df70e8e10cc530893318de17da3a3c3eb0e8e24cc6d648d5b40217a40108fdd04921adc1c98cb50d5e1b244258d8111aa05946d9c297015a02bc17686670c8d23561f5824911b6) (q (ReplayFast.packedGroup 6 0xb440c883672496092a116c03700ba0484c6a904f089e08f4b369029045a0b0c0bc82670d0e083cb1895332a7253840f5855f07c24db47c04267806e59b402e817900ce6892107c20f312908b601b805d31aa413c227805a82435e3c090420faf423e942388f9a83d711ec2348fb283071b24aeb4121806e0174090904f205209bcc6a884b30fa58c4706928b0e65048602e998f006f048441786ab2726048441786a70dbe00da058c84b1f2d00de02e925f02420a2c397882f006e46e435b91fd06f61aac9519a1f266602c4bfd832909de13f40c185cc816308f402e812105165bec951872f105e00dc92f91b9266602c49ba83eb322a08b40f5820f05a507ae8dc86b70d562054d0f86a70d5a0c0c26384c5225607aa107c1790b52083a01bc1210516099c01b41eba00a155a01bc23d00ba048414596fb2546042c4ec844f0e5e16c4417837b07d6497c8dc88d532a22ca4177815d109666241948ecf1cba3e04ae3818302f200dc6bc8ea103d65e9a594d44d165246945a6c42729292ca61ac8663322a143c4b14acbadf20c2a397c12100ba1cbc098925f343e3eeccd449d994c22b4c68997e0936b39cc78d8b628e5f0484145813104cf0d6ca264131847a1bf493c412184ce648402e812124be687c09891b9050217a4765439d8b424672090c05d24be1adc3978293073a0e5c09086ad0d4e1aac1bd8e0a8e5f099c370805d24be1cbc8dc802311a91cbe11e83eb00ba497c04b89b514c21cbc1838acb168a170ca5b8d6700ea276c9d389d895972b2c567d28b154d2b2e9458aa1274e2a8a2f2cacb14c20fac227884b0bca3e042b48f1a8e5f099c370805d24be26d4594872f0502235411e8a6115962b3c2f283070c7651f45514acf8bc61adc2b48aa5174e378c35686a71b5917962f293fd174d179695e85e48e5f0174594925f136a0e741cb810b0d5a1a9c66c872f15972b3c4b08b65169a37a4540472f847a29843978569154a36b45d3472f8e5e528246ad1b9311a23524dac2670dc201745948acb109626d41378c709a275efc2b48ad2936b08f4565884b00ba2ca4227925f07d60e741cb810b02420dec66c83291a26019c4da8df71f0211ec7b74ad395a6350eb0e83df07c22962565c05d1652406492f86b7089e38245658cd907320484ce54c718bee38346384cd98d5a0df470c4acb84de08f402e925f012e0fac5658da10d2a350c6fa83990d5a60ac66c86a71bc933662b4843d0bee35bc6ed8e590c6e33626fac26f1b421a4c0858df5087a14f26facda10d2a4afc6fa8e0d8bee4a2c7394e09847a406402e8b2924be0e741cb810b02421ab41b686a71c32344c6a18de50ad210f429e8519171236b45494de5847a350c95f8de51beb18e4bba4de59b5a4a2c5b74dad8d861bb42c9855708c246e26a1d7bf0c7215a494592be9a27113c1f5872f2f7e39cc7bf4b29826a3822565cd431b4239cc34985f70a6e5dd2133d78f04cd0ca61698329059d26d653089a11b3e3fb2098c39d072e04c435686a70d563792133c2671bea0a44140805d16522b2c11e97bf1a26099c6fa829105020fac4da805c9597099c6fa8291050201745658b29b43e3c946374acb84ce08f46838df505260a441408d1307d6017459489b59e4a43c4149844f1a0e0a4414086b718de214c8dc849f1c1a36b416186870c8250ecb2094e101a1251e4a38acb00ea26d2706c50d0d0202b403392de965352bc6cf8e0d0da1099e11e82672f7e37d41498d1307d601747a4844f0a1658147c58f7d1ce61cca133c23d1bea0a4c1378d1307d601747308f490a16113c1338f7f1f16350c59b84fb16513d261488281343e3b2c792c5e92de93b2e3259a0b0c89398653086391cc2383670695389cc356a4af786d09beb0e5c1bd86ab0d4e1ab402e839d026204846898e610bfa37d47654f1b887210f45a04ecb847a5efc098812107d631bc6f28e192012324c1838e731ef63dfc23b910d199139ce21d843d166137d611e85fd07d631bc6838de51c32402464994af1bea39ccb18856f273a4a2a739cf850da211ac7bf4df5ac4e37d2730c39706f61aac35386ad00ba0e7409881210216344c35b8e611c1608f4bdf83eb1bca3864227850b012e0c1cb028ecb1f1635d47be85ef2c820bdc33c8b2e9cc31adc6f28e0b1c321cbc133d63104ce38b631d928a9c335df425191b89c17180464998a09beb350c5304de58d6e687cc50472f9a861cbc31d9075257a4b0c5b24d438c724b04cfc92bd1665344ec0e805c99b307144c44baba5962682537ccd913c91b765bd8b6121b625f22e1cbab30e90a6670c8f50849f2e6c829898a8293085c10a8b12825318a448a40d19e363ccc1798d7880c7240c10c88d880bb08f402e8129052e01a46a180ab00c65794070829934060a04145829301a2685c36e86e134060524137824f11b629ba127c6dd0b86093c2ba97be853301740948297047a018c05580ad1a260a04d008fdd004215142a183931ec2109414582993445344e1cb92ad0d5a1a9c68985429afb119c7c04af188e211ac7be4a6fa4b605047508d790386397236ec3792cda1856ca087c68b87170cd0b84c88b87113c792824e8ab344bc0ad424f9e9e3d5423e8f4882833e84bb74129849e0de4b36829d20520a4402e823d02520504d0380fb0f8e0f4476081ff0ab2) (ReplayFast.packedGroup 6 0x401c4edcc85028218ec31c857518ee276a3bdc391072a08f41668ddb065a016c248877b19f20b9ca4d4ddb8bc657d2645cddb199205ac74b4c7798ee4c0c17b8c8a9b67245492688d89b5b36946d0c56b16de2a1cc9a8afe9b3f4c0c63b8c8b05ee26ac48d89bd326a27926bec90b087a23c264ad5e511c2143a642d9dd0dad018e03188789083210464a8c8486530ca402298c29adf3e2c667848b1f29359e010864c826300dc1d781309a470e44c9948df86f264ca399c85311be008c3994ccb99966792638d139058631c2665cccb199211e47bd4ccb890a11ac66544ab936a12ac319999e9a27681c8654ce1af8a1c82638c5090d152cde01f8ff329221c82599d67706d52c9e96e94e8852f459414b844e92670fac08589d91f023e1c2348f9481a30344c1f412d92662b4c09689d89587298421e8ad292af338418e8f12927f10ec561843d33ae255c5998de9164d0e5e4da8397166e23ac31d893e872f676c21d86390aea4a2c1cb48398c72626431b8baf155e37a45c2482f8bc6613cd1143998682582a1cbc6d714f50a5e22a86a31255099ea1484c6825b044c46d405d90a6237c215845f2ff500de35b805d23fa00da090cf751d26059c70f4037872e00dc090902906f220e411e805d052620bccde98fd18e21b84425812d2666099c14b95e51ea9099e814837905023a5414882d1335e099a1cbc12106f20f641e782e9006e59b48148291337a31c41408e95107208f402e95e9052620bcc7e86b70dc2212c0969333089e099c7dc819333dd099e417823d25be0dac0578266832749642e6412180ba1b8401b8193072e0e6411e813b052609bc1f58c71109604847aa4d0b8b420092670cf131d920bd46b742479222194448c4193806e66f400c86a70d5a01740c98ce12c5200dc63899bd00320dec1234ce187260a2c194c37d31862374aa48093015606f2123c32931ea091c14b412d98e208f40964c71806e1adc6388379205259b4cde8291024a650a638c6b718e20e5c66cc281052232d2638c6cb00ba00dc3568193322e00dc6d999bc832746542d099bd084e155a02ec05d06f200dccde88392cda0a742f481930c8a2d34b3e991a969b06ac29584a30b212cbe5978b3694db07fcb8248e1817650720ddcaff16de4fd45434193806e0174cde8379105e17a48148291050220e411e86b70326429c6f1812d8eda0a5c096419380ba0de401b883920520a04cde823d0d6e238432c8e9503261b9424d867b0cfa131404195e08327017401b83790d6e08f4c7e9029052620e4470865b0cb2113c0c995e5052e1434248419380ba40a414083791d2a00dc41c98fd2a5208f4b36829d05260f4470e8e5103a60d9cb10962314ce29c4a1e8a6c80bb00dccde81bb00ba00dc11e85e9032619144178b4d3351064e00c802100464ccc399980b09460bb405680b70126064a0ddc05d266606ea637ca6115a6268421e8d9f25652ca653092b3134106ee0dd842b006e2ca402e86448e5f181c3028ef2837701740dd803723fe1cba596d28b2189064e0de819295e32cb45788f7b08fa3e0a596cf871afa3e3a0ddc4210a1607aa02ec037337a00dc02e8b29004610ac92181bb18de0a2c1ad82ca8377017401b842b165213b40dd4b29884e66f253ccf851f1611c47ca48d58c5a3d52299c53f0a6614da02ec03700ba235453c99c9337a008c01084251d960a2cab18701243529e6b5e99bd0bd224ae933881491c31bf437248d5806e017424d99bc8327077cb3d98c283072b7c58a83db153d01760c9964b00ba00dc0c19057089d1db605680af0ccd060e35b876d072e0e6414881252236060ccde472f8a161c640f54193806e064c91c883900ba1cbc3b6c6ab0d5a10c4cde472fa0aa113a0c9c0370e5e064a399c5e918dd1cbe8d6801d089e016c67081ea8ab30cb41b54193806e46b428581eb1f12113a096d80711c2199a02ec03700ba04b4cde842109d207ac28690a500ce064a125d22b214a078a107d30b0ac1048653097bf15a610f4685405d80ba348c417405d8d6e00dccde8d2325ba0e5c14984210d9601740f5867b0dc901762748667016e128c2ac90c30abd00de02e803731e6092c0909731041e107c92f8d008e0f1c1c399420f806e017492f973100420de4090823d041e1a8c3b680670e5e193496b80bd05d220523b6c23d00ba497c01b98f32e620484107966d00465004125802106f21cbc326858b0aa60644a4e917309891cbe76094108dbf1bac37494f12c2e165c9fa8a9c8497048402e925f343d083eb36802328020de435b85e90d5d0486090805d006e5cc40108379047a1adc10784270852092c37b83790a9e4654495864c895718cc31c8b5e8497017401b8121041e0de4b988427004208f412542678eda5c6c168424ba32a1934b8a8962845b1bdcc92420f841e6484090420f80ba00dcc6a904f089e5cc40108379047a016c03381eb2e2a143c32684dd09c2633a0f5c20f29c207ac7d4846f1f39048609090a7047a017401b98d5209e0484c79925f012e59b408590292e62008c1bc86b7331e3a54116885308521ae42aa845f04960b0c13386870c9e1b7c397844f095614fc78d906716591b7e22786df0e5f58c4a9993f32a711b7e36f88d50dd60f6470e872e91ab65545b7472f94ea2a0495a8a828dbf3eb453c89b48497)))) (q (q (ReplayFast.packedGroup 6 0x31bc665918706f902c6248805b0bd20ca2026c84b05520fac6378ccb06fa137c026405d800e00dc068823d072a04ec09b812500ba432caa3844f084a126c999864b2ff61db47e984e3059a558c2ac405d800e049409b80d122361244194805a800f00dc1d780d110960eb411e838506f604b403482c7058a0afc15483eb062209e4219803f00ba2ca43908f871d9e35e47998ef50eda094c00392ed016109e61f583971d9e377c6bc8f331dea3e0401a82f7018a094c18b82790e921c543b29315068904b611e8037075e03441bd812d052e0a2c154839b07d61aac1df8ae91d550efe429913d0c890a5e11e8037075e03441bd812d0866212c35b83bf05220e3c214842b07d62ca46f28296885700dc06881310856149e831844e885713f425c97fb33a21a8cce24429a69a1dd21dfc43310960aa41f5830796520174755412d86f600dc1d780d110960eb411e830705160aa41cd83eb0d5662dc0968ccb06fa0ca642984df2ff50c1e183837b006e0ebc0688131075a08f419490ff21fa4e8427e801905225fec23282a90d520fac2a3812d19950ca6425954f21e20aa41df430786f600dc1d780d102620eb411e842905160c1c1948310885312442148379060e5c5402d8853230e46546b3442980b60fac4258853230e418c8ca842b125604b47c0893f0bc90efe1f5837d072f418c096437d99a23e0423f8f8e86f700dc1d780d1109604c41d6823d0d6e0e541c8837b00d200ec3b091970e4202ac05795e506fa10cc6898541255a446c2e686af0a9e16843268b291f0e3e3c2378a7886fb212c1be91850c2a24ca1bec85308ca130c8019a0686f700dc1c88395075e03441d6823d06f60aec7e9837d00825a3c047809721fa1db4aa78f990c910df67e9884b061a33f41be8d1300924ab41cb8775077e452c64a8e95133e3aaa1dfc4b91d890e5e429913d0c910df67e9830706fa1dd464a83cf133e332a1bed185340e5f4423280bb05650dee01b8391072a0ebc068884b075a08f4166837b29da0104181834b2db650c4d0685e90bd6653c689870312650dee01b80d1072a0b341c883ad047a0df418782e506f6344c02492ad329e446c649841f0c8a5fec271877486fb0dec6898049255a0df48a58453083e1dd43ae80e71bed0df63a3911b2f1a2ccc073877486f70c1c194c05b0922137cb8d4307898e214c02d40d1826200dc1d68329058a0afc0688069060e078c1cd822904726454c20430780d21adc01d87610722465c09d81250e42077c2e683070e32551c96d84c4860f41a40f592d9234a152c30840d1806e0ca415f82c5058e0eb409883af047a01a418885e30d6e0efc154839b0d5a1a9c1bd837d30821994b9080d1007e6842068c0690c060fac831812d01a20c1c90a839712ae3bc2183c6dd060d0efe35b803b0722465c39083bf0852675414b4429815e1adccea85e3340e661c81781ea877f178c35b877a86530ca414583bf0a4e0e6c3538037026210a41d6990f0c2e486c76982293205185ea13844e86530efc8d68429089e149c1df85e319b224ac19495a708a9149e21483bf006e1adc1ca8391027604dcaa38cb486530df41bd86ab1d9612741944429877e04c4293828b08520e6c35386b7321e124480397c71da6143a214c527077e00dc1c8828b0d6e178c02d88392c8e10a421386170c8920e62f182af30cd1d76073875d2aae0daa293c3bf006e1adc293849110720a04148838f196920e61cd804d0d4e137c972404d8736013446e922b222a078a026c04d01123e8a293c037077e12441c883950bc608f435b86cb0d5e149c41c82af2c8d20e61668cf92be91deebf994d08c3b2c6455283e1174d14f615782cc877f0efc01b8d2320c50c1ec258839060d141600f977c877f14f411e877b07d600dc1d783ad0c3a04b409886b70bc60efc282844f2efe12e432582d513b20a2c1cd90070d5a0df470a8da3128a24f47ea895293b3178c765882f2a8d14161df853d047a1dec1f58037075e0eb430e812d02621adc6658d9f08c214141458f0d200e0134645808b136914166cf84f10a0a68a42b58b6316d6604c57f43bf8bc608f401b83af075a18743bd89d90d4e0dec1c783bf092232b400c80451c420c3c6b7c31105765f521dfc36d025a0fac248844f1d9612749148d6f060e04b41f58da5345236b441c9281077e231a6cfc1411afa3e024ecc53d23c21adc3bd84910a7a569c14b453d847a1dec01b83af075a187435b839107d604b468986cb0216178c35785050a2e36946d08d7d0a7a23c23bdc9d9006e0ebc1d6823d0c3a344c6fa839506f204c435b877b05764cb4704932d0bc60a74be894d10082401c6cf4e099afa245446c888d0682050479b4d9f9b5a367a6fac037075a344c24849db92fe4b4458c461d8c3a418c4ed4de5a64a377a4edc23d006e0ebc1d68de507d604b46fa89db089e04c490a8f950dbb050431d86390db937964ed8cd98d9667124edc61d047a00dc1d783ad13b204b470449d98d6e0de466c82a88c3b00dc1c89933006e0e441ca810b047a0ebc09883ad1a2637941ec89d907a20f3c14e877b05ce0aecca080411a26016c30e992f2d2e276a6f2c037075a08f46898de51c130fac2828df5b39a18eccee4de58d6e00dc1d68d13075e04c41c883950ef60aec996829d1a261244be88cb50082) (q (ReplayFast.packedGroup 6 0x1944aae41318a0a3b2a068caa30c5e2a82026c5750ade2412003cf89000d00deba488ba800f00dcc908006806f00dc1d7823d009a0eb406897bf11b629840c185732b7d034600380d12a7e0b5401b83af047a0134098813d15ba2a747ea8b12827b04c400380d12a7e0b5411e804d027a06ec56f8fd5153d06ee11e8037075a013400380d12a7e0b54098813d23da06ec2ba8212843b059c1fd42139faa22ca0ddc04d006e0eb42ba88c2827b2c5455c85d914d504c601b83af009a06ec00380d12a7e0b5411e83ad0426087409e81311faa15c445d421d95da3f54559413d8262416409e88ba842729c459285d9158106ee01b823d075a15bc0dd91ed1fbe416445e41bba3da06ea0c1c1832f5636620ddcfdf14e504f61bb86c307f61bac1fc821b043a084c267831b0f2a1e4405383a522624522098d059118d03460688037075e0eb409891ad2a5104de24e96b3300504c601b8007009a08f41d781372f7e341c1d68131027a18b45738911163a2eb4bd18b94827b242c5d38b19171e5e8c5714131847a0134092c3eb1f29034601b83af047a013400383ad024a341c09e97bf0502034495a8130835b5334ccd413da95e53640d686d4824b0494026823d07d600dc1d683af026e5efc125849d04f204f40dd414982920c1c10d897684f30d142929322849708f402683eb006e0eb41d781372f7e001c092873327f604c4316824b2a52418c7c3847708de33448cb8f8e849708f40268037075e04dc9fd83ad024a0facbdf81ba826324440988bac8377092474e8f95060e18b447f4193994a0584700413db33654a209bc23d009a00dc1d78125075a04dc09e856f0aea30b209ec639009a049411e83eb17563e5209bc1ad14bd04960038d07009b01340038193335101361bc804d024a0a4c2f04125809a46b435b800723fa00dc1d683af2a520dec01b83af047a064c092864f037604dc21e853f02160aa41378532826f2e7c5d3861d20f5049635b804d000e47f401b8137024a0e5414882c104f21a1c2f4824b09ba1912092c6b7000e47f411e827d032600dc1d68379025a0aa4855812522360a5c32241378d6e001c8fe8379006e0eb411e9333026e0aa4cf4951a809b3e240c98007006e0eb402697d7027a0dec2b7939d0aea5ce20d6c5751b0104f6003804d2fae04f411e83790cba50c431f864105d60b543278037075a0ebc35b81ad05fa09bc1ca82911fba1abc35c92170dbe29ba17ec3790d6e0aa4d13810b0d5e103c35c86e90b26475436f41ad847a00dc1d78007027a19741bc9431009a0eb4beb82490c820bac0c98fd305aa04b435b91bd2fb619ec0d684c1098a26bc1378395058a0a4422080732bca5b4c9fd82fd13c22234316884086f7064cb2141ad859a42bc262404d800e1adc8fe804c81a306b4485404d832608f41bc813d0c9e00dc1d6812d075e0924a94804d05520b14641837d123222ec9fa88d8809b00dc1d783ad2a5208f409e8379000e1974a18864103263f4c327810b072a344c1bd837d03760344207843d00990df6a94964286f70dec166870129da130a1bdd0af232e130a156c7c733620f42140cb3912b6414c579413d9f1204f20d6c61d13b504f601b8007035a1adc8fe813c835b0b149b39197055104f60038193047a00dc1d68379025a04f41ca828105220b0434390fd06f60ab4c498fdd1fe219143248d170bd2446c1749905035a423a1bdc291310656d488d9926855b1a1c156956f089e1934010965900b50ab6999978d08aa016a09ec037047a064c1d68379025a0aa415692ad027a602c88d82eb0c8a653c2518296855b0aa401b823d03260de41d682ac868b2a945d392f916310ca6429997123a90c1e46c814912a50ab60969a0730a21914429855f1d824c2c3e34297acfa214c2af4193832600dc1d783ad000e1adc32c8fbb0bc657d415d91fd001e0bac15b88df0d0e0aa484f972f09e20afc7c4823d06f204b414b95290492344c15683071da231dc6be4307911a477c4ea42ad91b231dc4de4193806e0ebc1d680070d6e19642f195f523fa003c17582b711be54a415482bf1f120de411e8193052e092468997031d6e32ac2428ea6832700dc1d783ad000e1adc8fe88df03250a5e8558cb4832754a48f640079f12001a09bc379006e08f41ca8137024a591c88d819285174a9c555427d86f206ac55e96ea84f30aa4148828106f208f4ada9695034e57943e3809319f5064ebf982eb055a50c2098cb1d130a64d4555412dacd653fa068d38f154a2e9c9538b18816302c40b88167191d02c665281691c01017637e91d103bd013629f8967150e2bfcc9a88f0800f04c400381bf006e0ebc068884b075a08f41c2804d00d20b1c16282bf062201740f181e105520e6c114823907d648ec390803f239e4ae46378ecf1f023ccc77a8d7905ee094c4e0827c80bb01a435b8391027604dc3b091970e42644c05795e500ba31bc578819308c9017609b8125223604ecc8986b72fe6591c0c981ea809b04c40038037075e034411e805d009a04b4145829101624d342158774825b1adc154839b0d5602c41df8775200e3b4c38c40b187d610cc4258306809b001c098805d01a21adc026828b07361aac248900700b63b4cbe388532e2a4d62026c007239e017411e8037075e0344425804d05020a4405898bd07d6) (ReplayFast.packedGroup 6 0x2e4410c932503a1043635d9207021a210c54b9289254e435442f92f927ea0cf44ae493192e224eccd2898091fb4a2413e864d237e2b5c47e8a1f1bd22dc2367c0d113ae193403391bf306e27c49538a4a81a308b44eb893120c6042c32691bf27b21b3c831810b0a3a53141c480d106da64ca367d06302165f0c8c291bf0dee669cc0485932e3e2bd47dd86cf175630bc68b4931a37e1934525893107d908b611691bf0c9a275c4b08a2515322aa454c836f251a2d92554c36f23da4a34bf38b5492c308b48df864d24e908b68df864d13ae2aa44b08931045a56ac9d89778845b2ac41b7928d045a2d92558ca81155b15a4a20493193e224c41168a4a92c325849f1898095532aa41f68b650dbe292a554d28b12752a66cd68a8093af001c4eb4a1f84fa147490b87ab2e86521c09182971925286ec988b1a93af46fc033864d141a286c831810b13ad286e00391bf00ce19344a68af9141a045c4ebc067237e1934a3b499fa376418499649998aee40224bec2d52c3108b635f92a707c208b24bcc43b31c9193631c864c92bb136c98f491387c241f2326d8e50866461448986d30d7e1932489c0070c3922de354858c8c2f15bc960441787b253d204ac5d712f9019e0038417237e185c489809514962604553836f250e243403385738c762e9204ad1ed0ade105c30b8913012a46fc31d8b8c812b47b44898417237e185c3668095000e019cb73851d12ba25e42b994c5116d25e647e897125122a624aec89f0ae628ea489c61707da46fc56746178c72244c20b83ed133225744bc83ed082e244c2b78b990c2e261e21d95212769257620b891307da001c4ae856f13ae09d485b497d84ea17ca4bcc913082e0fb44be89872ffe0ec44bc8573251622f24bcc979153e4a2448249998ade2cea4c3c3ed082e244c4be856f2e82275a4bec00712bb15bc52149138dae18d431591ed12ba25f420b91bf00ce5b9c55689132512261a4aec00714aa5b9c5284095882e46fc366809512ba1c1c4cc91ed15c926660038a3b149641dc523495d8c7225724becfdf1561257694584172a5625f420b92bd258225724bec639000e105c4be92bd000e54b24beca43145a477450f4095882e0254033c3b106ca1be4033963c90eb54bc0039378812b105c00391bf012a21d44cc86352c3e4b3c4be4999aeba25944be48759922105c04a8007237e323c43a8635144921d6bae9554812b001c20b91bf1332267c902865918ee02546ae8875259e3f7c8f18a8090eb050c315887523da032c4ae8abd00ea261a4cfcc911333001c20b91bf191e481432c8d5d282d24b613a80751a8924762b495f8882f001c20b892d123a1bec1d890dd28e2138463782cf05a6658c87b491d882e46fc48e892d0df61b34cd3980932c65f0c83194270b265a9c0858a21176e170c4278389250a0f641b88aa91d3e2b824becfdf23c63d4a496c417237e247449689310c762d844be93b1154524c631d8a46925b18e448ec417123a267c86e947109e2164c831810b230a10cc9ec99bf000e4dec4968999133a287c910893093331bb433c83d90676631a496c92d143648844cc499fa37e1984a13891da37e29e48df8c95133e66fcba083ed27b2272c08b891c933f66fc00383ed14960fb44cf899c9923001c1f68c90992b0fb46478007192325a49ec4c8f800e0fb4645c8a731de28b24e0d741138131de1ab93b524aa0c2a033c06706c60b4a637c0e10a1d105e37d83650d161404902865d0a1202f41178417203e173a20bc6fb06ca1a2c28092050cba090e37d8243082d30b62a294870a86438409f4bab8c7265aa136c5e704d906be00a81ae902b17a440a4b378a426302111c00704452ccecbc8142965b0cb46fe4b29800e44fa1e5c3cb31c109b61bf826c964f176ccd04b15878e638a0dcd8df22c606e2578c0bb31112ba6057986e92bf06fc4af4acb81b25db255ec9ad123a2674944888e94f30fb45674a73965a1b5a537d32d224e089404389db22e238cc355911b034e200a13ec2e72eb2179413e80150032484452f86ab2866200a52fcd091c6612924edc2e729be0f4cb5f84e91941276624791b49383223c4d689cb0ada547a4cfc6d32e824dea4abc93100ea287a4a7c35522e2104a49fd2a1206224ce32796c892571474c4748ff8bba192c4a796d091bf09142d385cd09c6616246ec23308311e5635498fb0a8d0da61b48bfd01ce37ca3bdcde329d21ab42308560848708bc121477986ae52123aed0550ade22723a3c2eb1c091cce0d395608e334eaca8e435db00208942ff980306ba0b8418546df822e4f6236ec3d922a119361f6984d27b118769bd86d28c2f13dc59d461585ce4f1a308c77922ed1796bac8045224d178636593c4845b0844116455985ca4f1a29fc85325ce1922299d7c92a91141616a848f22bd130e355984488571aa43224429971e25fc10c8b18881f039c28643af96b610fc59c43ad887a14ca1cdc63733f10e5e5938d0087230ceca22437d966e0b32123c24712290dee9db8ba6868b18b45ca42fd909617ca154cd9d19210a5e1728aca812f3fbc3414095a1e262b48578095012e0b3405697c08527191c32485e909490a4646383db11750a06a74940101f2156a13ed7590082449a13ccdb91b6d092ea7484a31d89084e88d992729d106ee27797fa827b))) (q (ReplayFast.packedGroup 6 0x25e6618579193100f601e86f71ee6479c7b080190096011c02199572416662c11c82290dee47f404b8769238500f63c6825d000e00f417680ad016e02ecb5b850d003a3d84b7b9369002a272cbe4403d8f1a007412e800726d2368c9058f61007a0064b7b82e91ef6655cbe481fb1f0a3e1c32c92e719a53e1e12e8f61007a001c34382c12dee32e27c2cfef214a59a432286a90d465b727bdc78d1ef6423c00e81a31eff5f247b04f7b973200747b040978c82025a7b9c25d05da0c04bbd4f6184ba001c14f4f5390061aac684497d8d2a25f4bf24f49a2be2bc467b4ef18bba61ac17393ad102a5494a89833913ad336613a8cd89a471bec8f34d1f825e08d40f14cd9800e27d2643c10b10612b86003900107711a06188868130d90d16831810b000e29041a2897715c209bc68f4345990e14742a184331a2a2e3ca438b3729d2001c5208cd913aa4c24c528d2306892b860df8ae09a3f0e2c1b78a9c95c32cdc28e9487190e53a40038a410a8610cc68a8b8f15c2275498498a5068a1b2c15786592b952b86643851d290e001c831813f0a86446c5708ef11d39321e0038a4120c6048c093890312ee4a2454e454f8a9e152c12f4153a2f647fc64381531d19321e8ff917b084246fcb68825d0096177460283bf2bea17849c9826282a73a4c6028479194611c474780e109ba12e40a98c83a3fa143263ed3f10eda4ee43334c799906347c63c966702da321a63ccd1f18f231f2712c90511660f8446840b18162389279bc2e1061d3bce0f18ef303c13cce00a921c9e4b4b742524f1ba7e24462701c0ad22e932a66d88ca902c2380a789c1e303c207ecb824f0d89c6199a75cd76511193a1e00f8015053d3a167438eb31d7219bc7424ef589ce16ba779c1fb2ff13bc649d86149da3138cbfd4c6f98de3f0a767cae521293b26cad8fdd33393b1685798ad21e20b4a755c43304de1802753c5dd34193a7624e977c9d2f010ca4e4e958a32606a739c5dd261939862cb85ba9cb313949ac4e51941a086c44f4e2199261312130d67704c1387e25181bb191538663b486829c2b123c3254e0d96ce045c4c24e0b9392045c48d4dc7a94e58aa133c2670a1536e60658db905ee371a704c5e9034e446cc1d8087224d380648d8111111937f60cb90c69bef54a44da844f1b5a142c7d24df59442570a6f9c1392abe151a218c5e308c2126c22084309bd347647024449966e381422481390a912ede1198bb69bcb17a4c284db7969610fc5b74dad9f9e67f45cb4da588762d1a3aec5750eb9368e023829e9b43193c8d24d9fb22a191a6ced80b0c9613a467f4d9985ca322a577c43d08762bba6c0c0150352047caa44d7d8c821a1a6b3c65d286133ee07193a4995b1bdc2e882352fae47f463b8bb7195a1a8434e8c09010633ea6aec441093613026a2c5eb0c8d348e00787471a0d344e8f68baa9a0b115486595a28e0711543814cfb9d821da25ccc08927651876026864d0c3a33ecadf8b990c726772572c08d1da62b940ef4b99809a193430e808d094e17b40ae8235176e3b4c0ef811f0c722e6490a90cf2112081c78e855f22565af424d8853307620e4a74461d800e18e430e4cfb8d6a2cdc67d9007212a58aca73849d1c0a09fc680c5eb0ab133ee59b8ed3185e049c7028cd9b076332e17298e6995b131426481e30936432a655c1a707a906ee0dd8644809b18e40264ca1893653a264ac1a730152e661779885224e0b041618c9496772e643548b3a992b33143088d6c99235af424d8284991f001c1b44c8baa6200921b4c63906d1321696285f298ef069c08f81dc8daf125c27184c086d30da435a90010dad31be3b6985c985f04e4ad14ae581f65a621b4c3690daf0fb436b86d30d7e2b924edc9db31093026999864705d653a25dbc12b2b451c7e2f585e90e3e5a547f285eb0bd21aac1e7871f0c86131a5ccc49d2bd52cee24e930d26c606accb998d293974ae40de43698c9a0da44e5808d047666fcb4d93b493971b5c2b48c092e820fb44e548dd876223724e0d59d206d0da61b4804d87da1b5c4e0864d20aa01324e0d28b336d004e0d591f52f96004a4d4c9a92d291b46b35815b07020f421b4d71706d266fc642436993821934368836893831bec94b91bd07da270464546d1a9ca1b42595c2e72bfd1b46b7394af0c9a57241f699d90da12bd624e999a95cb15bc54f41cd80e60732570d18520c6657cc40827f0ab12b3e0cb9276957b3e1c3068ef495330b9c53b8a9911f92ac613a82f895530cec8794a99902a0e04c1d4a7785ce4cb489388150116544ca9288e1159528961b6826f133d287e17388152d7e46ec1e997db285d286624e852525ae1d7c8fc82071432131404280bd0ed2615250cc67b30aa423a4ebc2e7286121d6366974110e926b6682851493530baca92496183ea657a4aec49d0dca1a7c34e858b0b224c34103865d0ed2256684799848c3b18741f6928b2e8226b249dc49d1a12537c35481b892630b9c8dd8e33246645c247ec2e72d9a1994a18422d8c7208b2367d14b2ded08b68cd810d800e019c8df864d143246fc326806712b229dc942810b022e418c59540d1891e0b543254067800e08b406886cf13ae043413e864d237e019c4988a6120a62a5c47e8b90821b275c32691bf126204344e989a928ba277a086c075021a) (q (ReplayFast.packedGroup 6 0xddc57383190dee479c37291bd0a062e7c5b38cad2bc65d5c1c649c193820fea1bbc3771759301e0408c072f8d313685e826f07f251648a84c49a81a4b4c76943779cce0bf458e83df06ee4e544e0c2111381140652782fd175a2c741b091d3032a60b4573431985fa2c7418c84ab975a0f8455543198dee5e54beb8b670a02312425597d706b6383418c8c4c9c1b632c80f4c4d85fa2c7496993bc98935f5c5738c4923fa64845278c4d046a2702626cb672eae40da624d7d716ce261473393dd15cd12ae37b84ab237a2d9a255c4ab0a0326140038e0d149d12ae00e91fd0d6a0d6c6269945089e12ac6244377930a0bf4a358b1c863313c42818b67168e10e425b807331090bf67c4837715ce0bf41af8ea71f424e8c75a8b95063214048b84eb585fa0ddc5738ea707ce0fa47c48fa12746423c5a38f85130a3ad4a728b669f433a9c5558bad0d864a427c3c35f1e8e5b0c271917101b662127c2c37715ce3a9c7c482fd1e8e5b0c2718b2b965645c2753cf8905fa5b0c7538f8905fa0d7c37c837715ce0b9c32e96e49d4f0bf47a38f8885fb0ddc5738f8905fa3a9c8dd82e72d7e537c40a83d309d2402ca174ea79f120ddc57382fd1d4e0b9cb5f94df09d21db4805997a9d4f0bf41bb8ae71f123a9c16f834d07a63e140ea830c9f0b2ea417e8f891d4e0d348698b9506ee2b9c16f92a9168e13e41e981ab170202ec0568511079e1aac35680b7000e10445d685af0b2e0c340eb8daf0a8e37b41d8975516cd3a9e17e837715ce3e248dd82e70d56683217ec37715ce3e241f382fd173e24461738ea685fb0ddc57383e71f120b9c7c29a0d0baa17b417e424b8366092a352c2170d490dde55583771702001c5278f8712222eb4c988b952e2e55d45b34f87975a0ddc5c08f89155664c4cdf8b949c1b4ec4555437786ee2d9c5d6991f15550dde7338bad1c1a0e1455583772192042cbaa819521bd0dde55583771f0e3e22706c52f15560ddc7c48e0d175a3e1e1c58f870bb13e767068f9c8263177424e8525295a04c27ced285155524ce2cb93bf12661ba27cdd46f15553e264f08007149e2aac7c48007149e343c5554f978c9e63ac2ec4f89a8de2e7a7c3c2d51f0b09bc1ab830a9ccf001c5274e1da59e1874baf4e0faf7e18745304337866e3f4cd064c8d991a12426dcc6c50d822aca6bcc93d022e2a1a65cc26f2b490b5e7f9818f04e301147f984bf2efe42d408f812f089e40949c9421f8b0e5bc2053c71709a601c406191a7014e087c13882d72ab60be2084c6a90d560422593c89f114e34644514731941a18a45084623a43e618220ad24d10f90ed650788a1043628f213ccdb904f10eae00b972a86a31b3464783b883230d941a88191057a0eac1da84ef2fbe363a1dac365076210540c883ab05860d5c0f583b52d0a52d48df844e876b0ec40c8901b06ca0eac31182c3076a212c2fe8b2723e50ed60c88365076210547b783b107563d9c237836507621054b3183ab858601941b2835106c60ec420a83b506ae0eaa0c8c19107620d947b1841589c2441c8fd986c875713ac1d5820d23050eae2758233082a02f482a820707560774049811f23e644ac260419184660ec42758190876b08cc2739105040e0ec4106841523f60d941d5922d06ae0d8c1558007076a4154105815d197235e416186011c3a383c7c58efd1c4e399c3988ed49c1f58c438396412a5e09d47074e1d9f0a3e1c70e87072c8209d4a974f87934e13ec1b4caaf06d22a8a7c2ce0f2c623b1a6bcc2330762139c0c8d1050416064265cc2bd197135c607785790ee133ee0e18d6c9987212c6ec4b1f9c16266a588c237017926fe01e85fc934306ec2c54397a9d244241cb4957ab5e24623aec6cd0eb908ee11d90d3245e077a3aec75d2a5d2556106923e867f136c18d81ed067e451a4a3c44b0c0124c613788e39fb21b4a30ac5dd275a0b9c8e08d0911c65494a8990e7126223f22f2c5dd25e60b9c30086151a061792352c56724311a1e28e86c9230a15142229a332fe914fe92691f705f10c06378868485131b0c1d1424f962210bc1279009094a46fc274868705860b047b1424f96220c04343863d0bfa17ec025842f19f63e1428f9343049e0a24a0c8feb329e154c352424f96220c0434586f10d0e18f42fd8f85003a10bc32086590a7e33ec2fe804b2a4a193cc5f8cc327264d0c2c9851f04de636c4d086ef12aa093ca5786d3128e35d42388d70928f255c85e894692ab2c7c4aa8b25137e18cc6bc49a19342060ca2897be9f0b10bc58883010d0e18f48b54cfb99862c44180868b0de20074343842f0c7a17f42fd864100965494985919c933b0a6c14394e8860346fc4ce8cc3261610bc180944733010c068df83010d665f6cb68499d8bba17f42ee8cfa92af255c4ce4f7bafd626aa115c22b2c5933ee67d867d237a489a67dc42f0bba45ec323804b1d3e0c02661cb110dee1a2c34190e909d218f42fd85fd25c2012c661858719f64ef2661d1030b1a0a0cc464b11a37e0a0c2ee917b09ba4b84bcf851f1622443c9a14c998d5e097c08296e0962317745888c990dee5e948d74c9989ba45ec97084210b0e380c8bd91bf0096177435993930dca3a7c33d8cf70c8d2c4626e917b0b5a4b824e5c1e303be03ecb83495192a2085ccca8b1085db18e428e99f50a85) (ReplayFast.packedGroup 6 0x3b6c87d832b077901560f38b4721461cfc7778cad02663b7c19880551dc6109c32385e3230d01560f3806d00aa1364066473f995a0cb419c8edb02663b7a38bc421263915060018dc103ce3e4c77384d122423bac2a88eaa89a3079c0018dc101de384c2688cb12252120c39d8ee1033615dc7f844d18422000c0c78e131b8203bc6568ff31dc24504138d1590e4904ce06791008007000c097cee1023f3ba42408eec8007000c78740f59d5a3ba2020c123330246fa019d42b0b99000e7748bad008232c40248b470e4205e401980031f3a04cc60f9005309101060208d4d006601240018cad183e017c2688ee71ffa1b2c7ce854101ea129cb9b861105de2ca416740f589be01240998b47225a594c28740eb891232c2020c0032efe2fd2019c41f0092000c0998b47003e01046a690832b8e5dfc0198cb10e421d84caf85cd08aa5a8cb32403380065dfc019404181f2384c07d8e3b03de03ac77481330b6232b40a790a10e865e4473a876116ce32c2014c47b1dcd000e0148ee100063834773400380523b840018b951961000e0018d4d03ae38ec02081bf02662d1c60f811f09be1c840bc8e131f9e03d42d88c1f09763b948028eeb0af2134c3b8411f9dc600a47c28ee08053000c6a6804102662d1c01484bf0e2e047c1388cb0823f2e0477140299dce2e7c0018d4d03b201040998b47083e00cc65885cd0e425994097811f330644aa001c003196200a4019c4d11dcd00a639f8e75000632c40198ee1009204cc77481bf168e00a4755871789be1b84896801d0a1d00a601480c1183e129c03c90050e2e3bac3a291208e7f000c0198ee1037e04cc0e98e3b1f4232b40f7871b0b8a3bac89a872d0e725c942bb85791fe23b9238dcee7196213462448ee880073e8c0018ee700663b845a38ee900e608440ef84d108de3b8a268c0491f3604bc3904003826600cc7708fe5037e16c46568e671fe61d84709812f1cea5f743a190a100063b8c7cd8844800700cc7708e671c2606fc65681330b623f943b08e752fba1d04389874321421cfc0f480511fe604bc5a3885d00d6053c001916700f20bbc2539691089e1084b298ee50a1e134405d84e30e360dac7f6ceef06363b6a7f2c0c701863b9c73a82351fe500ce01980c1018632c47d1c7611ce900ce77484330066384c2418fa319613f662348ee29f4746146d24033806606fc7d1871708d2456c03c8ee31dce129c26f8133168e307c7e7d1fd0a1d3e8e0df81330b6232b48158745226a5f7471d81d31ce93e868488e129b4b03e401d81791b490e4e1c993468267042c099978f1dd2001ca9792852c613e7600397b89f37012489580fb204a107c2288f9b03ae660cbc64f9b809244ac00390e482673ba40998bad975a3b9a68bd1351c2504a60949769121504a6315812882672d1c0998d171dc2454c7c4cee31f0b11a47744d1782662d1c024956f1c06143485184e31a2d04ce09991bc9ccf05e47f94845a26a38ea099d185166e3ba473381230266211478784df1ff23ff4817867b2b953c3e7748eb59dc63ab623a8eec908b2d1c60f88449d5711dc7714e67968e307c77491851fe6211665884771dc6137c42240ff828604fc07f854282ef01040ec8177047a3ab2656ce671c2632b473a8ee93432058c65887611b81399e6568e7503fa05745a3815b226e00546e08ee902de1c846584405880a23849254e0d88fa3bb2656ccad1b8205b47744cad82ba32b46588b470efd019e25380669b4b001c0a24d9989123b9a656c1711dd12d1e5a38bf59dce3ba45d6c4871dd92ea60e3909926352e7e77184711dd92e562428eec970311e47764b67891a3bb25a3c0e723112c765fa86e495cf1e3400e4ab187c65d3c3279835315d0c6604692b91e1e127498681f50c921aa4355869d0d460b8472a8319246e0c424a0cd4b128258aa555d8ed03c1293e0d582e7155527861ed8c48930b6234b1c94e892a309fc645491186220c2c0438d988d2f177ccc091f289572544c18439182c218421bbd3a914a50c66b1591110b150bf610c83ff07224f4a145c007149e0a2c2558f9c85170bf468a828a85fb0a2c7c482fd06ee2b9c34b8a7685170c645ca82fd163a12ac4c2821905162eb218ccf89063212ac1bb8ae704fa0b9c34b89110bba02b4b3b997a8d2f09bc7c48b9f000e293cadc85210a47148cc1d4501a6fa3aac9cd44ab86ee2b9c25582fd163a14045d489e106821a5c5cf8007149e578c55883f905aa0f64a544aabb1524d82255cb67155612ac5a3850117522e541bb8ae7170234247048f529703123c3b94aab8d2e36945cf46978a0212ac17e86fd23cd14067338aab13c2140401e91bf1f362e7a280caab13c22eb42558b950a022e042cb801d173e09d4656864f0c920e1c2478696995b09d47ec86e88a030e141bb8ae705fa06ac65689e131521402656c4ab06ee2b9c59d81ab05de3e6c5cf91bf04de4d542994aab86ee2b9ccba826f24462aaa5b3ce6705fa2c74a5e8aaa8957399c5b382fd09562c725b3c38516ce2d1c6568b9f1c1a2ea418c95e31d4f0e1c34a843b0be9383617e8b1d16ce32b45cf83f9067649344f0837715ce2eb46d282e7265a5f94ae94cad85fa2c741bb8ae72ca62ea492692f313c12d9e17e8b1d16ce2ea492689e107f60fe4108833b1da6541c90d4b67870a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d52014c28b2f7e00a201ac6bd1b7100a671a8f54802302b41968530800701e45fa8f0f002239d40018c1f025e3ff401f8ff30d9605f4831912b32ee1884a6b8de31e3a0804ba9901080232fd409780031b820154709931b20561c3c008802b1961004602a8e130006370498d90a10e8600e4656803501365f742d880291dca2d1c0088d4d097e42d4285850d06b6138c7f64035806a015470980031b8203b40148ee509a607b41088071195a424c06180c91a9a0b5c658405580aa01e665883bd1dd9015601c80291dca00d426980031b823ba42da80551ae238ea02acff3007e00d42c98029183e080c08080f51dc6137c20f902f29d260942a696bb2a8d00e60018dc1037e071cbbf8d4c806b2fd47748b6719623bac1088003023e3b847f9818f0aa23ad2014c00300aa35340758039014e00a477084bd02a900a605f81bf014e109c27280791c7600d477581f30006370407780551a9a3ba465691410e4a1cdc0cd85770052129205fc0551a9a03ac01c8ee9168e02fc04840a79dd23b8c02a8d4d08d2029c77040eb891e106a01ac03500aa353477480bf897a3b84014c4bb005100d602a8d4d1dd202fc77080352d0a03aa01ac0bf1dc201546a68ee9006a00e4075c483196100d605f8ee1006a000c6e080791c7603bc02a8d4d1dd232b45a38091037e450439281bf1c76000c5a38c1f03ba1b946a582e11db2066476f840907d502fe02a80a71a9900d603c80551a9a3ba40018dc1168e04642c18035017e14d477084bd2166011407540358232160c03c80551a9a000c6e08b47004e00d477084bd216603aeb7e98a8817f0eec0018dc100f238ec07780551a9a32b45a381331cea03ac39d8729033e046c77081bf017d067e1008b471a96046427380031b8201e471d80ef00aa35347748cad228206fc0cf8cb108fe3b9c25d96d50b8a45cc1aa8510833f00e485791a305be12640ced51307a903ae5a38d4b023215dc1dd80031b8201e471d80ef00aa3534774819f033a07bc0f881bf1c263b7c19583e72daa408c0758ee682330eec27380791c7601546a68ee9000637046568b4725c63b8401a8535026639d408c8d4a826703bc0e08fb5223904660018dc11dd201546a684e725c63b8429a80352cda0eec03c8e3b01de32b45a3831305d23b64099811b0e4a43040cc811905b63b7c128825505de407c75d96d126d104ce02a8d4d168e06fc099809100325bc2099c0031b8201e471d81c11cea01546a681bf093604cc35595132cee00e402182c882670ba41eb880306563a5c85782c8811f00541c08803011d046618983bb05d20b7476c407980f23b9c774847b02323b8203cc0551a9a123c25d8079037e09c203cc21f0b12307c5a380551a9a01e425d8ee90266595c8d1977f08a232c2099cb4700aa353425d848f214604cc138d1a3083504ce10f8c1f168e01546a680791dd612ec774848f03aa54c473a81ed0266106c18980392d0a53a417782e104a207d476c82d92c021cfa099c421084e04ca10fc0551a9a12ec26e8ee925c64024099cfd91dc101e625d8587040e087c01080190bd206f404991c1200a430a02acee900063704039802f00f239d406181c7099a2fd477580551c76161c7f88ee10a6a04cc709908d0b624c2a099c1e32641015603c8e75099a3bac0018dc1038e2fd477480ef03ce134410580550e525f640998ee10e823fc439c98b880ab1d0c02a40799dd209c46588eab04e232c4774848300f23b82138cee9000637046568b47183e150421387171dc214d45fa8ff509b2149c709871b1c7609c4313471b8bc607ecb6c871b1b3e0ba4b4e471b90a6007c00a810519691c5e001871717e9150677480031dc63e24770871708de3b9a293c17d1dd2000c5a38c1f10a61c842a6803f2032151c770952908f6401c77344cd891e106c0018dc1005e3ba46568b47183e030c0f681c70b6a45a45fa84a70e2e3b8423484cd1dc513660018dc11dd2307c5a384cd09723b8429a84a7084e1394817885300e632b426c8eeb30fe149c28985b1200e339c73a45279dd6000c6e08ee91dc214d4831998b224a4adca9487070c3a2d6c24185b5196205f473a44d98aee000c6e08cad0aa2161c7098e3b03de33c2266c4e51906143a20dcee91dca32c46cc8ee91962106c25c845088373ba4658841b08a3120c770441b80063fc490b979f0bba113a1dec48d1dd1055621093172011046623780791dc5029e0019063168e12f485980450842583c22b4079800601e40538ee919621c5c5d6407990a610840018dc1195a2d1c775841b1c7604641de84a7097212f401f8ee71a9a1c8401781c5018e418c03c84550e2a660c85081551a2d106e21084e5205e214c0018c1f08365cd42f18c992602149a20dc85309ca108400184a7097212f47738d4d018e133420d8e130e360404831803f3306115220dc06b000637046568b4701da07dc849931906261cb49d287131f9239d21deccb1014e046425c871a82330d8480440a7968e3ba42448ee71fe212e42c38f072c7500460f480031b8203b402881c7018600bc0388cad168e4c6c5d4872d214240ac2d887130e4e1d0c7e4811b0232129c256852f1dc200fc228963b08363bac05380108267000c6e081c101de32b47748541228232c438b8ee080ab2d1c85184dd0006370439d911d00aa) (ReplayFast.packedGroup 6 0x106a236d5172579106e20d8a3e88931764092441b8d761d7483a40d1a8ca0344a3143c18176129212cd8430782483c2ce82590e390cbe024860085ff09d41a082ff071a071c97d415582aa1792092c12508360cbc56e8acd000e3f6c4fe432f8f1a2b6c19784492c1e26c2224c847157211b42248ad9027a2b7a224c00713fa0cbc0928449007111b60928039065e18c456c800713fa112695b843326fa0454c1388c2883709bc8df832e824b049456e841b1fbe2972092c00713fa0cbc092982708d904963c6841b08f6211c092441b865e112420d846d9186297494494d72d565ab4702894288931124ac48adc88930cbc2ba88c3082b14748df90630a86048c099432f95ae0cbc2368adc865f2b5c00389fd065e609c2248414865f0cbc56c447b95b218c456d432f865e001c423862d07d6060c55c88c313fa5844ca68f94865f0edc197818307d623521f2c3e50ce911b631c861d12f22b12224c8c30bda1b1c52e86b10a3a51bc94489b1128646142a290192e4611040938449011a60ec234d26b061d04960c18124882b609c46186c7007215ac892904b15b61bd420a86370249106e00389fc882b1bd40c143d798b611b462a43bd911a266c08a89c887335d7c32692ce872f07548d44355a7862482196c63b0c66243a195d7af070d0b6e51b896f25122a4a116c22d135503d6088897681db488c075c0ed05b6228420d88a301ea227427d80eb114e0ef409b889e85b7106c45180f5113a13ec07680eb114e180c1de8687113d0466363923481eb487c076c41b11460cac45240eb81d6227c44c80ed112e10fc20d88a3089e13dc31b8faf01d6227c07a88a50de6229c07688970836228c27b8d1906a903ae07582db1a46046216dc8950836228c453889107c2105444a88a71122106c45196a3194e228208cc899113a211c9b940eb81da225c453841b1146611c075832d10fa046445093510732225208cc8a70836228c0768897065a21f4328955d08f503ae20d88a30232611c20d88a301da225c45382db0c6222849a8921f113a03ac1eb929a85b721f444c80ed112e106c451927b10cd03b616d8623113203b444f8469072e2272234c41b1146229cac0959b0c9e164c2cb98af113503b616d889908d203b423dc847112911a644d96cf18f50b6e453841b1146229407a86bb113e0b6c83a441b914e11a420d91ec88d31e34452441b81ea15bc44f965311390f5e2c9859723a6226a1dec3bd1136487c44e859725fe22842f686c907ae5c8c80c43bd8bda1b243588669242e2c9c45085e32c2a608c20d889d2baa0ef220dd2170d621b242f68669164e22842f1961530460f5c93e83d70bda1b24358841b0f56485c228c9732991106e44d8893326222421ebc5ed0a3a16c43348b37290e18dc59388a13266544c448889307ae64c444d43d7913a229c07a88a50d6213ecc0788a10d8e147c2f18af5093a340c22482e531410ef607a88a50de650521cbc0f5243e22921aad811114103d607a88a6868f1d8c8d8432d865a0466318863702310cb627b980f11425a8c44f843b0bc624fa195d503114d0b6e68a891c85b3147c8ed42d791f215ac5a842c9ace217f214fce5719f63a4a14dcd7913e9092e7a88f4b08ee32da101c8e52e2621e203fc07f0a4a145203fc07f0882147c22389ac80ff24ec10186f716761be437886e3000e12747dd824b00fe0bac14d82e9215e0114a4e932b311a39540d99383079a0e5cb1a9294853712741259973098a0ba48474287b4265b7a03fc203093a092cc57997305d619ec03f876884e31acc93742038406092a12ad171079d094637286a1079d092e24e97e3247a192412581b10cba1da484798dc845b3364552421f966e6582101c49d0dca1a7ca9e858b0406087c26242038d3e162ca9e8203043f13fc28390fb26b61a12101c69f2bd624ec84e89ae83e7657c6fa41f1800e27ca0f7d9152d990736baf9990833f0d94879419b822604444f5419980d2272a0bec28f0bc9047e08f93e5145105562ee8d09050e0a6cbb184a329d104be16f83e707a5047e0978a47023e055482a822c82ab55542ba88a2825f04bc09bd1bf0bb6461483186cb088a627a099c445330104be7938a4c823f047c68a864d148d047e988861d148d03ae44a80eb1125046644f96a3114103d6176943d113103b690a88a70a4a39540ca91f90b26227424e984311262cec9c388670b7e13c40e684c481d7226444e811f0f1a618407588971146227444c938b01ea0464076889a81d7227444c986101d503b644e8899270e1464c3094b31d2a03b444f411fa6e6611a08cd387043603ac44b81190b76164c1b08195307a224208cc4f108fa13ec63d88a311361bc4874813681eb67e444f960f10fa54443c688a281db164c076889b0b2e229a076d5310d2d03ae21c8753287e538c63d8517091e164c2c5889a817f08cc04681df07620d5c30992a8814f5af424d8c91072a332cb23409b811a2aacc7340798046006414f4055810e0c3201cc03900aa29fc0038a2306de00e404d807916ba2d5c1f0982707f651ec474409b8efa00e203cc0390de22d646538b5c807300e4414882d16b629fc35f8b5d00f22d546478af707c20fe41f686eb0dda0fec18d84db019e07b431a834680f300e4b0789c480ab211c57b4039800e288c53f946f1a1e)) (q (ReplayFast.packedGroup 6 0x114498086868037415428e86b52cd6418c09c812703ae006c36491850aba107ca74905f08d1006e01490630276074c0eb812702721ad4372911b00361bf4194840b0e860c34188988530760ae417082b7058a142c07496f3300606f405c97fb1b5e109c669401ba0c6049c09c911b005204ec0e990552cd61ad48c2976700360b9c172838329d20ae468595b11b5d006e82a966b20c6074cbb39717024e04e488d81d70a3a0c34325980b2cee508cc918205003616a41d54329a0c6049c09c911b0d6a1b9401481d720aa59ac28e86fd06520c34325830f30160d349858c6d0d96097c2a043298d6a1b9401486fd20c6074c868939080530d6c831812729ca075c09c90550e860c3418891bd0dee1bc41dc80292dc253a421382e71942128c0de80ab2ade1dfc71b4029a0c604ec0eb8139024e1d0ca74830d29ca48c48de86f120aa0cbc1dc81d32cd60b9c88d82e11f761914bc582b30cf6578405581bd065200a459f88db14c218e409047719fa65092154c2a919511d9e12f8d008ec70ee41248e930ebb018c326938e8eb7108468447539f56120c7e24743a1da0c4237ac6f52f7d1d06c1c854c8e7f008c39cc5eb05ca0ac232fcaa5171e2df45d38549b2622b8a20cd4e92a265cfa197c01d027e011c19743ab8b42580a183c67b0a150ae665094e932be288422096bc8563191c97a864a8293286437e40638292018a07fc2492ebe36a46e88dcd07ee0c1a01dc6ad3215004e16582d3057e03fc00982bd0df2106406e8413066a07fc32f90a31f75004e07f8013057e001c15c884707560ac401d94fb0a921ce442e83991bae374c2408dd88e731524a7d88470e721cfc0cc83988e7f15243b3473981ba1ce481980690a26132239cc0dd044e0d2405e403b80d2004c07f82af07563fcc01d82b9260200fcc8843ab81fe004c15e82bf000e0ae41579789075600ec42e968526021ce4647961f1bae59cc44589c7132d1ce642e8847260237da1d5c2b901fe4c0408682bd057e001c00982af2f125a1442383ab00760e640e68dcd1bae36ec17b888487570ae407f9301055e004c15f8007108e1bec1d5853197d61b921d5c03b07310c5636599ba81ff0af415c8fd301fe01a418440ff875603fc00b8013057e001c15c8847062a323c39c810d10ba14c439dd41f30f91ce639c9063191e211c6618e1d10962174b0f8f74862b0eac07f80171fa6004c15e82bf000e0ae442383f50e7201a4425831519851ce637c8ce0862b33f46b68f2d1e222da4446899b062a04443c0453181fe005c15f910b23d50eaea6b80ff857a0afc15c88472fe20acc209948d015a1bec390803f0c0214c4c3e40579c02266a01dc549007e641a009c2bd05725e240098c8f05720afc15e80070ec2106439c86fb00d246fca0f967280270afc15e80070ec21044875803b0026050c07f83ab32fe015cc0297f08027001c08588470026527c52b4013857e0af4003876108321bec08588470026515c09840138ec20af415f800708220f64875810b108e1cec4fa873f15260e2442783710b26004c532473f8b2e213a39dc10b108e4a1482d803b0b26165c2af8a3700ae1494b9692ea8e73042c4238f3b237e323c37d89df13a65e6444547258a9200ec07f471da2e20f4222ac7250e39011622a804506211cb60299718833743e40cd8937022a247a394c3d50eb60f4a392ca2102861194b32851d33e51c7631581428e37447c38bc1030f61188e31190e08deb193453046ef9c1e092a36fc0070a991af681b81248cc716fc10881e30a9201ccb9d41298252243c31b89068c571474bfa462780962ca2311c01f32be3cca309c1a7102a446ca9282050c8d0e5e0f684db019909161cb81d504890d863058361117e4134364860a86c30d8446492f911510d8630586c90c26049446485930b2e2304c3f966b06c1184e90f860a8773001c1dc460b9152184c46280070c15184e463863933da231a07fc0ff0a91182e8df826f01d917f62cb86ee8b3b15c42b5803888f70584713434387c243541fd834308f5160e1379746872f07ec1cb44318a3a10c22b6c5e31bc90ca635a8328872703f41c9426d84fe09b20d7c01f035d153608f8a528693198c1a445418d961dea29ac6f718e114c68c295288a4f182c1d14515ada2141e16a8fd089ff0f7c4be44d984de0bf2268d75b237d1336b558e04894b3e1c8dd449985ce1a8461589d688f70dbc9fa92f92446410426d81ed0e4511262ee8d092dc23bc4bb1441b8dbe00e2098c44902622904647841b147511264238130867f52ec21d85d5127d04c619f8a3d13de290c505813108f60b54173844888f751ccba6446d82620cfc51e8a43213e049400782d50bb227ba19fc33f083618b451d441bac1e04c21d9c1310c5e18ac51f82e7286e28ea19fc603067e4d7c520433f9486282c19f83b3147d0cfe5058a4313de04c4a399650826304c4505841b067d0ece65389ee826304c452083b30262406c520441b82621e34520433f9486265451f95d113dd04c619f8a3d0d7a04c48668a3a826304c48bd433f932a1f543eb841b147627bc3268c8f0d7e06fc5058a4307c20bb401c91ed0dda435437583fb0ada0cfa20dd2b7026310cc4ca85dd0836249c0988a17237e09bc0684131883610cc52186cd088e54bc2368131145d106e52186cd003a) (q (ReplayFast.packedGroup 6 0x98688d8d08841f083c985808712a24c2c04682612616102e84490090d621b241d385611e4a02e499a4261811a1cfc04381a7297253a2107c77d0de2083c111c081010e023452781a3034e0b9c99681ef0e7e446c130420f8efa021c21280210bd2128c24f842d084e06f411183030c824f2c20584a32112109c216820e844702dc37886b130166834363822322b910963be930b0de20754043808d084a0c2c2288c8b29d2402484482b11fc232ca228c081011a1ce40fa81a509426454805442583aa021c35882e50606190ca748fe1020a1abc363840b8db24f321f3c06d00de46dc1d5c81710c6483c402439d80d601bc6398d5b090635521a6cd251a72181c69b429d8d8658da14bc2972bf60a72197c11301d50a7614e9001052d0a7635a8833053a1ecc14b86fb00da01ac8e492790fc10a7614b806d00de0cbc1a680070fc2400434e829d06bb38cc595434d8f960a5c6918857000e1f84a3787f4865f0a5c86983570f960a5c869833b00d601bc17d4307a6ba0ae214bc307052e211c194c83d23e22192183c84710990a5e4238296853301ac30386091b0619046ab4297852e1ecc42682992d6a209418391b710c10c1e0d5806d00e201ac03786f923ca519c3508c0118062f34273871d0c82036406d93388533001c14c87e0852f0a5c15cc0070fc10a5e036806b05721f2c8e48833039e0a5cce042b9a7aa20cc426807100d6539443091b5104a01b4037893b053b435c4034299a6ba201a14bc43300e201ac0378f1f10ae518c2238824840b0b9ca6f8f53040a1922125c24b0072096e31c8dd48497092c2b295be8497185c2b7861d2a95087e4889957191506de17680070c7221d20bbc4c1099202246504171aa2663420a4d66b0e51004e1b286f902ba004c0a4868b291a0fa41f391eb0df20394a729497129e423c22784df108e54a47ae8f6508d63dd20a4c15d0291004e0ae801302935b9c1b286f90d1665a412d85350a12197439097c10595004e0ae814920365b9c1b286f92ffe1a2c12d8ff3215e45ec00987251ee6050c1cc8dcd1b92032c6eb82f31109052637c981723d6089c1b2876932d1048e35a9529188103f68d98798810b1af409840338d6a006c8c290632f8600cc68a84452ca61774042976301fa048c3d8839d11be36ba042c99d052e53a2019c6b523fa03a459b92152f86418c8c2851d0d6a00cc36585e332661d9cb0a93c52cc20e0a019d18501d2021425c8f99166e006c90a97c320c6214c42580330b525a9cc3898a90eea05dc0a4995f0e860b0c2ac41498772383c7aa408581d2418c00d8149010a05c42d385a9017a5aa4c2781778d466204003845482e303a48c284bf20c614742e6803302ee156c80e86cb077d052607486b5098a401407484c52f86461428e9849269e446c32582e5043d03a6831801b01d21d848489185035a157c8b9877481d346140a490630772048c0bd81870a3a1ad4a6481ad29961094b9198050d4e03a43728645060e3232074c51d300a157c074801b232a5f5c2d4829d109606dc73c87c70de90526831801b0d6a05248c294c9035a532c212829904965f5c6848170853b2384af299b1247e576c186417187d65efc0b8424b8c9a47f468483eb14c205c67a5824b1ea211bc0b88f4e8533418ca648425299606b400d851d0d6a1d7414e82990c9a1b943228d090dfa19ec1f58a61167d0a662148299055b4ad4145429da99210940d686cb300a05e47b186e5060e187a14cc95b15e6086459c4149a0c6052474782991d1a11bc74842999d1e06b4745847d1d2506b620f94c8829305248018e8c8293418c0a490632fae3a440b88477194505c67dc817901c25d9c287414988b605247dc817901c245320a4ce9308f2328a09dc55f19d2156a074d06301d2006ca2991a3230a532420f8f6281d346141dc801b02f6571c057851d29923e64212841f300a03a4beb97fa81d3157c00d90351a1206b200dd0630052147400d8df320aa1ad4093813b01d2150c0a4829d0dca446c0b88299055a10340ef82b904fe0c14a11864a8573006c35a9055005204ec28e8df301d2150c0a4829d024e446c0b882992c120d743b893c685330a7435a9055003600a409d851d1be603a42a18149024e446c0b886cb053225ccc4f835c855b0ab482a801b005214746f980e90a860524093911b077e0ae414e86b520aa006c014813b0a3a37cc074854302921de40b842b9a7763d6cc3e42ad8d6a415400d8029027614746f980e90a86052414e812702e25c5c64782ad0e761ad43659933053211441c1826924790ab600d851d1be6150c093911b29aa1c6214cc51d0d6a1b2cc998767070505c61dc82ad02e2236c2ba960f30fa383c365845082e30fac1dc810b196e3d4415c829902e2424474442b981d640dc30542ad87d60ee4bdf8cb705723d4214ec51d0a86049c00d8df320aa0ab4b0484190a3a150c82a8df301d2049c20f95f10d4e0a7438e855f09c21dd2156c419083e57c435382ac829314742a19055003637cc074812700521ad400e94e5237a5f5c0a442b9891a3d520a4c3b922360ae41f58329299253a48c586ef02924fc481787668653108420f86450cf63d8a15cd11b0eb61062074c7610e4203540ef4029a30a4154831851d0d925fd420f812720ae006c6f986b529d2106482f926b31ce) (ReplayFast.packedGroup 6 0x35c2d98db11d02041c0b1966b1c0d035e75780d72a290686321864128d263642da85b72a2a0faca168f8a820f1e0c3c383410f1d026632180010c82003422a809903aa0274a3498d9020e16dc2da8fc4820f3a141d5409988aa190403580991b2616cc6ca4099801a01ac0008455013213743218641020e144c2858935015a4c34a04410780d6449422c88530532365a04cc64104c635440ea809d1cf616dc781400d801a1904006800100da01ac32180991a6a39bc04e8e6928d2636472780d78cde0eaa04ec643245a035c37897a531fd0266006800104c601b40358099013a59bc19380e7002e0dac8928459069a035e25d922a813b0274180922c813b002c05180a100da01ac6928d391a6e34a48b086070ead02660068643000201b403580991a6639b4a3483ab31b2169c7254099801a190c000809d08aa026434183aa813b1bc422a83ab013313e404c920d103a202c2cb930d101d02663df87cd261a165c3e0400d80da01bcb868e47013202747218e450b66003204ec4bb09ba0a4c45b8646813301b40378e472e1a0004274863d0efa1bc49168e430de25c34036806f08aa63642db8e3d1c62035c67f8e111c7e19c4118400d841e2042000c10700020274698806b00e201bc6ac839d001a35ccb278cde801b01c404e806b000200346c6821f073a10b46c486e7060900360d08107043e0e74000809d1a624224216807100d636248998d730d9200342b08529037a5a74ab78d411b0a16dc22a400d80e201ac69890891a4201bc6ac800d0f1a4fda006c099014601c403586030c3600346a741a1820e01c404e806b0002087c1ce8d31211210b40378d592c1e1e3426296bd2d4235cc0d08d8d06663c34363860300e201ac69086b10132028c014800d1a9e186c1d392530d010686000807100d602741ce806f1ab25a846b9842d1b12087c3738450820f087c1ce8001013a10b4035807100de356469880b9037a041c91d86b1034218fc9e441a19a62422480e8644813b10b41ce821f013a02ec05c84e907de0c6424b840a813b10b41ce821f00020274b86855931ce4aa4c8181a108b51566205970c88b7126cc1d445190a2096612c883e813b1b241ce821f0c821ac404e91e9063248ec99a9832863310b41ce800100da01ac69a8d391a561b9c0fac81d10120f6c3fb409d885a0e74320800100da01ac0fa845126665a8404e8d351a72078469586e72c8e0c6204ed33303ea0e7410f800103f651e404e831888a310b41ce821f0d6240249708f2508160e74000806d00d634bc696806d00d600a440c8ac31a5510b6000842d040e08040ef442d843e0e740008ef50d921ac4698923b0b0a1abc2d7806b00e213bc27585e31b1a35fc22c86051b150e76000839d05ce38cc704970c873b6214173970d0346640a10fca4f0052087a18cc80926ba1f8a10fc007043e00041ce81a50f1a01c4035806f093a4ae418c84c51ab20ccc7868e49304e2b921cec49d1a6108c61188816843f1e34000806d00d601bc29a8451043e349cb508d2b046246dc30e423190c60f7c402421f80e210b4000806b034a01bc6ac91e91ae60e746a091910462087a228c06d00de083e1078850873b1e3429a83f7042206a40148001073a10b6985821e873b078c038806b1ad2357c1638c7500e201ac0378d5905c255fc172839d085a53a4b23812b06b26052216c0190bd2678c70f439d80e201ac02494e9083e35fc23b8d868463161c035807100de00046ac82e12afe0b942ff81a9034a1e34be38c07046255b4b828d8518ea0e746bd804b29d2107c2398d7e873b01c403584831b0d087e29286c903520694014878d00021ac48cf84a3043e600c2288f3705c24ac4b5d97bb0739087e8cf84a30bfe149400081a9005202b4216828505ca116c8c88359043d116ec1d8c06850b0c3c18682851de510b62c584a30f1a1ac4118812b19161d0c17281f5201610b4187445180e201ac037991508a2356431f89a088a31284320900b06190a169228395050910b6363905e87cf20049ae87d8878b46ac41a4305878a2142000c78d000102761e2845080030234036806f060a0f9c04e8001078a083c408409d885a2142000c09d060a0204043845b011a207c0408087037e0264000806d00de200c7a9873f25e60b9c355838106f2325c421980b07a6390471987ed1b3a04c421f8339230238c4942908d1bf1116e036806f10063d4c17386ab070248b4c058e4307a6367480f8e310b6e391a1f3c06d00e22124431857f10750c1604e808d08b6156418288171046218c27a83e707c21fca1f3c5590102021c036807100de39947218e5b06620f9cc6284e732a50c16046806d00de293c29a86170d7a390c72d830506060cc4b1289108d7b01b403784f9104e483c3fd4617811a185c27c861d904e0f7c3fd461780da01c40378e651c860c0c3208e4b1cda169e3368e6a8ab348b43af453580da01bc3fc90d70a13001c3e94469a36e202a22dca4f08ab2144228c81100da01bc107d20f02490276107809d034a06a404080872236191432582e526b6322a216d1b7104d1096036806f241d02761778425078a02721d5c06d00de0eaa1e2c06d00de0964407883f241e1ffa12cc06d00e201bc2bf8581078a202204ec099013a027c050806d1022214441b8259024910961078087034e)))) (q (q (ReplayFast.packedGroup 6 0x3400586bf0da618bc22c863500da1f14b66947310b101be006920d0011002e004806d001a002c3f7817d241a1ee2005c00900024b243fb4009800200243f9800b0fde0134beb87e9287a1fda005c0090fe60004b2987ed291e1fda004c001001a0fd436680090146027c35f8fdf0da601bc1f093f525f2193c2c9800b0c06181c04c9535074245ec8ff96d11fa6000c1dc815d029e1cd43a592a7042216d42cf809d0aee3fc42e6409d80da000400383b2801700340008fdf00160024051809f0142195c3bb90a10ea20a9c1d0821d029d026600086bf0da638bc3039535034901be00086bf0da601bc319845880df218c036909f0f9a05c4a378d0f10b101b6036880900de00347ea800726ba1f3a036c09900da01bc907800c8133000400687e507da4fd432783f503aa02642ee91ff2da20b2421793eb03ae1e74a2e90d5024a19b4b29809c83af0004702947d0ff90756000800d0fca0fb49fa864f07ea0134717863508b20274bcb8d06839f049ca8998ab29d1072624b86d70c8906f6356836d0712042cae18ec32a2506860aa94348133001c1f3400d81320684000800d037a323c42a41bda44a001c0d081bd0fba488c3f941bda92e00320d2c0070fb1068600093e900021aec35f87f681fb1afc9304099801a525c000800d191e1fbc35f80990c665b9c22c40998da60002038c1430d6a5c9a006c5090fce00346878812801b00043f386bf001a480440b400d801a594c40980070fa61f9ca3787bd001a001c3e986f700da01bc372849921ae1fe2006c001001a0134409400d800200343cf86cd0039003600081bf001a2044b29864d10250036000856f00023f7c3f34001800e000404c81cf034100060388001001a01ae00387b6801b06840388001001a46cc3e1400d80020684038806d00d600343c1821503790036c06800c800301ac03791cb001a00040d280fd2026212207ed1b3034100060d281a1000246cc3c54001834a001c00081c901fa04c20e4c1a1042a01b403581bd822207220d0c0010f360004003879900e21e5c911826f04ea46fc3d4409980020a5c036806b0f3e06843e94071837a069404c807103aa00e40e7c06d00d64c940e741d5a3de20da038c1bd00021e9c00686f3013200043d2806d00e246ac8de87a2837b0264000806d00e206f43da857f0f4906f614b81bd236620720ded1b301320a5c03680710afe203a0d0d1c9101902660d08099052e20748d98851034b487c00641a1813200043da4171800e1f8a04cc00d0d62000414b80990342205c0b8893b093a14943af91f91d3a04142c9801f002a32d497f845882e3026414b81a1102e11a40b841a18f1a003204cc171236605c4000807100d6026449d87a1034246d43d641a1800224ec3d081550f52427c95a845882e30034358829702e2471c4084171801a00040b8893b02aa487c40f88430f4e01b4038806b096a073c219843f0216484401c4171801a0004212879d024a1bcc93c87d100da01ac8e487fd039e042c90b4107800e11b204ec06d00de201490788168133000414b806d00de1e74907879e801b026400087b300da01ac0e7810b242e003204cc0010f6601b4035883d039e042c8f790631065003641991c90571000600080990f96003414b881b00d601bc8e588612ca6215c78f82b88133027414b8a4f0002026441e409d8002201c000830681330034000829700da01c48d580331065003600087f500020ae4000884d001a1f2c000935d100e0a5c5278328801b0004911946f04de46fc42b4001852e487c0d0809d0132003435881a500021b241db91ef007214748c29063290e5fd4093841f02e100060008099013a06840d2806d00e2041c37891bd23e20f120d2c8370fd620fc1db95970f11068604e809903421fac41f9019214e1164653883a83430264000806b00de429c08387c323962122083c06b00de47c43e691cb10c5035e08a8038813b003400096b501321e3404e88510f862124ae887ec813b1e3404e87bf236e1f2204ec78d00e201ac03791cb10c61fcc41183e10d861bb49b292a6813300344088099101e5ad4405878d236e205a04cc81100da01c42bf881c801b0034000807100d601bc1f5853501ae1eec40487e507c23c546b9878d100a0d04798832731ad0036036809d001a1fe486487e6801b001c04e800d0b2602643e8829d0f9d02660068593013a4d7497c87e4801b01bc04c800d020e07d41f58f18820f01bc04c800d020e1fe41f587e507c23c62083c06f001a026421283eb0fce0f8c78c40d781ae01b403783c281af035c04e400d813a035c00681070132075403783eb1cfa01bc78b85b508a9041e04c809d00d601bc06b83eb1aa5035e06b83e107c61fe206bc7e707be1f9204ec80900da01bc0fa83c28133000432082630c860264afa845910a63be204cc64300021904131800d013202743c680d708aa06941d5810708b2194412c41078d8e188206bd3350c86190435880d7261a48ec9e440d7a66a190c358997d0d92629a04ec64128d2027404c86430002003435880d72cde21cc13493352791035e0008455281e01ac06b85b31ac635dc337823081af01ac6b08d750dce08c440e83410f99027604c86430002190400681d5013a51a422a98d90342035c1db81d503ae39340c79685261a422206bc1d503ae) (q (ReplayFast.packedGroup 6 0x1c9c384804f0996134c258943f0866047404f8f45081e1d4a04fc0010186071c01782f7067a027c1c384f3021e0dcc25884350dfd02660f681c7018600ac387874504421c2c3898fc90e4e1c24920802f217e013c04c82f7067a13cca1f809f823604740788386813307b40e380c300561c3c3a282210b6e026401781c703da42fc920802b01861c3c3a2822107f216dc89083f50e120bbc04f8cf901420c8415d8efc81430bbc67c804f018613cc7de86411e420bd41608ed4813f02840f681c7018600ac38787450e161c4c7e484a722421c2439590c1005e42fc386924100e6084404f80a3014a135c269931b1c723c2c75e8f391c2e3cf4080863d2012162461a85550d5e097c921838f07063b741dd825705b9028e1ec804f063e39fa050c00103da071c061802b0e1e1d1411087090e6e00bc85f911d2dae0f742ca8710813f071c015870f0e8a44840618709009e027c19084f30c823cf204fc1c700561c3c3a291210142135c04f8f388143071c015870f0e8a4484384876b013e3ce476e86411fa63cf4301841c813f3f8c76e409d800207b40e3802b005e42fc386804f09b60e5c04f9084813301bc0f681c7248200bc85f809d0131027e19283f8813b0bbc01581c70e1e1d14890833d07ea3cac1fc8cf9064a3dda04cc00100de07b40e380c300561c3c3a291210e1200bc85f83f524820bbc02780730e2213cc26d8f6b1eee33e43208d6a80df07b40e380c300561c3c3a282210b6a3db2036c06d1e5e19c47b8406d8cd619b4794406b936a2fba01bc0370132242a01bc9191176000403589150bda00dc00380eb0f2201b42f1828b0252091c97f93a7301e02541f2406d80da0d847cb974e80db001c2f6803711b201b413796ed1d7101ae00380eb00de2234035809c80df027c01b88d9000e03ac03786ab217a1294305406f806e23641af809f0df2001c0758f472f4a5b0c85e860b05ce3e1cb72406b80d6240c03788e509ea177403788e5272617ec00e8433040612da04fc26f237e09bc01b88d90df2001c4858eb92c5e01cc04f91bd11e1027e01b88d900de2394c488f4680df01ac481803711b21be4003806f04de026475c835f12ba4cb490d91bd11f224641b08879159e23c204cd22500df22ec036c00701d901ae01b88d9033e594c485803711b22394b7382ac806f01b400380eb07ea01ac01b860b00de245404c809f237e09bc1c3836d286a22346d991f71fa1027e04f828a813301bc48a80010c06001c0758919068622ea037c0370c1601b4035800701d601bc7dd8659213e40244468099013b02744854099a56e3fc4a36406f851600dc305800701d601bccba826f013101be036806b00de027e47292b5121501be44688e50bba46fc2fd826f086623fc068803d10f100de00380eb013e42f475c826f006d01ae035836100de0a4403688f910f2065c00390c701d501be035806f05220d8400380eb07ea31246d9888c80df01ac1b0800701d601bc00e88791a2a4f74478406f923201ac1b0806d11f2001c07583df00de37f443c406f80d60d841ef800701d63124037406b80da23e4003806b0146245457380a105ce00f475c891907ea22ec1dc86c307c23054a7a91fd1205028603580a3122a003c145806d02aa06743238171014224620cec8f90d521aac34e91d907aa47f447881951206255c82e41718c9e41ec48c415580d6028c48a881507ea544c1ea81a72236359c60440a380d601b447c8007014623c40aa8171111a023495498e7067651fcb4d4171a49a0f641e983cf032a1aac70a91aa82ab01ac00382d505ce22341a082f9249a09bc75c83d90c02251c22189a8814701ac05193111215028e05180070bda3ae404c80ea814701ac17398e7102a09bc00380eb0a4656e2035c00701d621e405188f100d624540aa828b02e2242c17f936f111a09bc0de899e82e3028c68a88f082ab028c478815529e6242a0aac06b122a001c05188f110f203ac1fa82ff111a06f447e406b814623c435a800701d60fd4035888d1a2a56f4485406b943e47f41ec806a814721e400380eb0146242ca41888d029f4a34512939a8147001c07581170a0101b60368918813f001c26880ea8137042c04d406d800e03ac051890b013e24540a7887905fe2234036860b12762394a2a88f10a3e56e4137827c829f01b430595d507ea027c37e806d0c1606ac051800701d6293ca338eb926aa584a051c06d0c16027c051861500da182c0aa80a3813e2454446834107f202861f088ba813f01b4305800707ea01fc472809f2ca6240c050888d014621e4101806300d6534c0e883d9032a5d7c28f824f0b21028e0d58b4d0bba0b244df819c814301b4305809f00fe055204fc06d0c1601fc472800701d60fd4485809f111a293c43c945511e2147cbd895b8813f242c00380eb013b09d404cd223117501be75c90bc80db001c075806d28d621e2036c3df000e2704075406b91b2018c1fd4047a3ae371a006ca1d125e01d44cd400b88020922004c395028617e40048047027e03ec35a8a210216585416284470d6a1b2c1dc914f19c60a3c74f800b049e5972005c44704de1d042858c8d1d520e34098857101d500261ca81430d6a2b82000c009000201bcb0787cc801300340058001237e09bc037806d27ea193cc35922300d5000603780090002) (ReplayFast.packedGroup 6 0x21cc008836b01be40340a6869d031a0aecafa95270c9e092c6308bc90912319a125c6b10d6a1adc12882cf04963cd45cb97770ac60eb2167c6b30d621ad45d187073319094635986b10c6e18ec58c89dd171e13eca7e418d988a30fc2458bbe80231a7434d8010829b21cc34e869b01ce0534b2a836a82b305640c6820d04121a6c34f855a831b0d2c1f8415982b20d2c01e869d0d361a7c15d82c722765bcc312846332065a3449a81570ab600f423186b30d6a492424890cb0319056601e8c390d661a8435a81592376298412d8ad282b31ac461c86a111fa5efa008c0bb002101e62318624809f1b8cbb59384807b00f434e8079188a0b1c5e49677009e402c78684ed181d013e34e803d02b201e4b3b9a0d188a0aec61286b1051631ac322804f0d620564145803d0d3a402c635860d18b6214cbfd41598cc201e601e86b30d62212a027c4e518b618347e98c24807b013c01e80df0d3a1b8c1a987691c32428c322404f816e00f435986e30d621ad435b8365058e013c622863900f2055c6d28159063207961cc853080f301e435a8c450d661ac45d5870723d901e634d869f0b52156a027c31f007a0b1c161836501721ac4145835b0d661ac460a8003188a181c6238cf9187e08b40278bf7073e30e49b6924b188630149de85b70c5a2e3a027c6b51b4a013a01ec31f0d6207941b2835b007a0ee4194403d8d6a0d9c1a986b106b61acc34e86e30d6e626c1dc8769059e01e474392450a620e6401e98032a320ac4128830683cb0d94193867f063e0d6c1a983290582057419e8c25179231ac19181e518aa120c63341e58d661ad422784b9097e423c62e8bdf03ca1354842433d8d661a7435a8343067a113c25c864486871acc3588481090a2ee45dd8bcb0bde181c5508fdf05150cf634e8bc108f2117462743298d661ad435b82cf188a2efc03c848508f2461ca588f56864f0d9c3588329051600d4c4d864f067a18b4193433d8d661ac458c8aa527e62e9a194d89b0d661ac435a876912c6092c3838d13064f4f845e48c61227a11fc62a4325809244aa18fc2bd05762efc6228485091611e461d8c3f1ffa30f218cc15b2cd6543c05c99de860f383c61c430585c259dc18640478ace165c023430187be165c2bd85fd091e368217ac3df18990bce26c838c81e71b042eb932927ea4a141f0885f07f6435407986550ca6057c0aa42dd8c5204f208cc1190261000665380008573042c03981e2855b1fc422382950506652ccc042a79656178c719429da7ae53d214cd497052f53542f2844922f509661ad830b06220b8412c42918262106c4b84269852a46fa132c1bd1fbd097e1bf98aa84b30204c014247849629ca0dec569037908c6799844f2d320234c6142218d461a9c99682e7293638ccc8140f581ea04c210fcae304ea280a022d4b100890876a0f86d4841f418c475419183222372101c65502a906de0db8ef683db170409841d58bba0b9c913915e82d74fd497c84db07c20dbc1fc83fb2446410406781ed02d506de3978abc833f06dc57e81d515f62c0432881f515fe18c490f819e83eb06dc5338afd03aa2bec31886c50da507560db8afd03aa2bfc31d820e83ab001c0db8afd243e080c57c86370d8e178cc87821d04de07d40ea9589119907d60db8afd0c6e00e40038a0731d226dc27d81f5156a2b4c1f590371eaa3e3c08583b70a163c6c76941f585ce4cb453b8a4f278e49a40fa421daa02281a101ca67000e343c50341b78f1a080ca99878d15fe06dc57d8b010d821b52101c203043a2bfa101c6b123f906de1018aff036e0876b298af90c72083e1f68b008407487c0dbc007001e3eec2f1912515fe080c84f82eb136e06dc57c86b3085e0b242f04203956a281c57f804d15f25d6c98041f595de3ea20ebd21f0071075601c89490b3a67ea037c06f0bf506f62b78038834b1ad412f86271b46151a0cfd29d007106760038cb9145500060008342832f00048aa418b8002425a066c001019905c600096e282d70004391415580024c7a094c001210d013e0278c40823b2b1c092411b9e0a062c01b411989f6581a080c4f929fa46fc327826f0a2903c61598fd304ca4cda076c65101a35d3414540c3957e2c8a052cba70a922e3a051cb5127622a4a04ec0a5013a028a052c0a51712027604e9566814b23ec364904d161a487c5bb821b013a1e349c58b86813b027447d85750ae22e2490f8b76813b0274051d5891711027604e8b7f0ad210545a9409f85063b2204ec5ed013a23ecafe85750ae22d4c5c48b770de6046436490630a3a4614839862b26a61104b32409d800e28e404f83b72032404c5c18b870c52001c51c809f076e406404e8b8316a64acc050c4332309027e04e8b530bda2e2431c804d0c9a5d048e689d0813b027412d8b88813b02740038a38813b2a5494281152b1223ea04cc09905ea0bdc613409998220bcc609402f884e12e40178049035a4ba4037d89f237d013e02c8bea805f12e4b48402b82d6013c0008099013a07b40e380c300561c3c3a282210b6e16c438587131f92129c8909241005e42fc3849085067a0fe4396809f00de3cbc20784df1ef211e47b4409f8b623d147e2840f09be0aec77d84791e11013e015870b0e2607b40e380c30e1e1d141108fc9248200bc85f8099013a16dc2d884a72242))) (q (ReplayFast.packedGroup 6 0x4435986e30d621ad435b82c500d20664188975f029a07345f18be905ee0afc0ac8b1d06fa289a01ec06700d600ac02f80110d661a7435886b50d6e03740c482c50ec21c84034803f062205641de975f013242b4199864103f64d642638769322a59a44da884b007a313a0acc01106221acc37186b1163a2f8c5f48bef019617bc17b89dc80cf01ac0158067042206240c686b50056017c35986b706a205645b2890d149605d608a8174831b47b4035802b00ce06240acc6b30d6a1adc1a888ea824700446258c3507ee302a033c1230b26193c3598067261e18ec31c8bab0cb22e92033c06700b2319a033c06b00561b8c033818717e615a458e86b30d6a18ec31c863316c219645af40678056004437186b50d6e01a4162819900ce05345f480cb17c60afc58e8be50c760c5c03d412382461ad4035802b0d361adc34f81590331053601586b50d6e061c0a1412382461ad401586b30d361a7c0de814d031a314c01f912b0aad063635a81bd0d661adc62f8c0d08fa00e421e8290829b1ad40de806b00561a6c34f9197029a05660c0855a829b1acc35886b50d6e0e645f941238dc6173a06fc6b30d6a5e0205ac02b0d661ad4610406b805631140358c3b007e5e1c61e8475188101ae62284811881013e008989c8057048c015806b01be11dc244804f016a140c62b412380d6053406f402b8d3601ac34f802b01be11dc091855d029b12340c6412380b21ad435895290aa22fc40bd8c3c81bf01ac0918bb501be01645d9817b177d048e0a5812317820af45e4412380d61acc34d86b50d3e01642ae8325176501ae5e3802b00221acc35a806b024630d4629844f2f6a107c2a884a717b6432ca588bfb17e6053460d40b58d661ad422781e480d7316423c8c6680571a6c34f8557016a01ac02786b30d6a00ac281844f059d00ae05a82cf044a056405a806b009e19a400886b30d6a113c25f841f094e432ca5880452f7a0c7c5ed8bf300f600ac18997511815089605a8011186a123461b415998ca02d42468c68829b0bdc1c840b58d361a7c2ad80b5178e037e0088bbd0d621ad435b8059176603e4ab8924517620c445dc82f72bed02d65df817b2f6e2f1a035c04f0022408202dc66d20f9013e0358011059a1acc35a804f016a2f0402d8bc52962107c5e18471179102d602d804f178a11f45e4404f80b602d406f8c51009e318206fc05b016a037c62b847918c1037e35986b500d60044aa2912a816b02d4035825081b71acc35886b52ee62d8a03cc6b30d621adc1258b1880d701ac06d807900b6037c0a6861b18c231ac0ac8c1d056e31120acc66f06361acc35a847f18aa113cbda84a700f62f7a0a6c05b00f24f8206fc0791791036e03c8011186d01e60088079177a016c2458c3280f3016c06d80790cda19c4631861b00b611e462b407981b6016c35986b5009e11e42458c5718a244ac30d844f2f6a012c63184a717b201e460c40db80b61acc35a8bc50ce2013c2388bc11786113cbda912b0c36129c5d8804b17962ee403cc31b00f501ae34e8337310d016e191815900221acc34e86b110960b34035815d00b6129c15e80db097212fc322861b00f20c9c41540db97821234629405b8646056400886b10d660b4c03583b1059a212c34e86a10dc61ad4285844f2e2a016c26f861b0b96143c06d83110c8e191413192d90f8d01ae19186b30d62212c0ac8011059a0abc16986b50d6e44ec06f850b089e016c26f861b0a1e08940868399028601aa06fc15900220c8c35886b3059a212c0a0869b0d6a1a7c0a6861b01be3cccaf8414d86461acc358884b02b2004434e869b0c3e0ca4bbb823b0ad60c445e397b502990ca634e8575178e191425c814c84770c8c0ac80110d661ac4bbb8a270ad6306c5e38c3505ee053425f8bda844b004434e80db044a08ec3234327802211e43088c3105ee305a04cc01101322f545e882f117a50c8e0ac8bc9183a319c0c680110d661ac435a848308ee313c618844f097e129c1888bd705ee18440ae95f6863f1ad40de9536831b1b8c0c6978700920c6602c8b1c84a30044166424b84ea284a0acc15904a20adc34d869d00965e1c312824b0d3a3b443224307a06e2b8a128c25117920b3e0c6814c84a3094415ec48509022f1a128cbc1031a314a125c6b30d6a108425c845682b3092c5df8c3b00963114bc3815884972efc2428c44845f12b45a241e580be037c1eb418d891a2f720a6cc530247121463340df81be3f345e140df88d611e45e0407997be2f5c23c8bb0809f121423e8bc4807b1acc35a8c611792119c62a844f1e66551c01f8e208023004401e86b30d6a037c1b18123009e0aec5df8c4500f243d40c681e508c24c4cb8a822f0fb612140a68d051875079602782bb188a048c5df815988f230f203cc69b321d013e01e869d0d3601e400891050246037c008804f07621f6c49a818c809f056402786b10d6a54a463341598246037c35886b5009e24d4a948c5f09162f1a091c01106c6037c01e869d0d361ac415e82c70c4a3114231910502b21dfc0a6812300d25a920acc6b30d6a1f6c0328935225630fc23e8c3a829b1acc37186b10d6a1adc0a181e481bf0d94008c03d0d36004406f82bb2ce9037e01e80110d661a6c37186b5188a3eecb3a9965057a2efc2428c3b0972113a008c159007a) (q (ReplayFast.packedGroup 6 0x34611393ee816b2a4c003946f146d022632780ec809700f404e80b5002e00545cc995701125f2402584f10152068c26386732146193c32882e901a102d601e85ed013a02d47b088151352544c1ec83d5034e602c32786eb0d862a4a05ac03d011a0b9cc4288150676544c33a88030c9e325202dc09b206d00f602d80fd01e602d45498b85013200f205ac00701b602d402d980d146d03ce06d805b000e404c51b805b01b6404c01e809d15262cf401e809d016a594c02d8b7d152603cc145403d807a036c05a805b301a2c2a06dc12300b602d490f803680b7062401e80db00b605f66878a6880b706240be805b031a24e45568a7c831b02640c4405b816a036cb29805b0313027405a8007007a28243268a312ca628d44f683e127ce493451996a3132505f63268007016a3afc0be8a312ca64fa451a417d81b63454086826f016a594cac8863b11c505663c68a90824703f40be80b5007a00cc07e8123031a2df40ac8189022220c44e7418d82b20624088939f007a03f40918159161608540c4811102fa25d459a903715aa074403a85e5139d062600380fd031105f607e800702fa06260918a3682fb05740ac800712be03f409182d726fe2d420acc0fd12de048e75f940681fb487c05a40df81e605aa05ac0b50f1a00f406f8b03161600f42b78fdf14d1037e00380df16ea04c406d9505237d037e07e896f007a53c482940db807a00ac3268a8c816b00f405a800701b62adc4a58a0906e2048c81b40db81b602d406f809d02b225bc49c95892b2e21ba0acc0db01fb523c04e40df813a08649ca945d14b5036e0038131007a02d40928b0312d651ac04e40b581be036c07e8007026202d4944958911e905368df88f681bf02d407e803d000e053406f8a08829b00f41b780df250a048e946810b20c6067a07ec0b501fa2a2a083c3cf07a60db40ca8347070d03f600389ed007a29a4548821920a6522c1ec89a523760ffc1b6833b0655037e10c92a70139036e01e8007016a037c5488b8501b6047a06fc03d000e037c5048b0b01b629a206fc09d01be0f8407e905316e903f601e800700565174687813081bf2a2c549948b0c9a26940be8a8c81b7343c01540b59272001c492803d129625b404cc001013901e600886e480d7001cb9e8a36807b02d401e884700d602645be863700f22a4c4b78007146e5c5c5ba84fb251219cc19f80370c9e258459a40b5807a211c035809916fa18dc051c007146e63a44e7407980d6211c0038079146d0266423806b01322cd40038a37152625bc68a8b51022e0dbc912838a813301ac4238099139e25bc01e80a316ea13e4910843324f62d4428e90428147211c035896f007a02644e7800705b600dc051927b16a1028e86e918509e234f204cc84700d6001c16d803707621de2035c09d2a0600f6423806b007a2e143268b7a80f3028c4b7403d80d600f432698532dce18cc5bc403d80d600f44238b7d00f2001c42382db321a00da03cc84729dd01ae01e949700b7343c548403d800e211c51a8a370c9a525c518402b8c9a00f4086826f0056001c9118a0c80b317ac00f82eb06fe097c6819432807b1934015894d007a001c506836f00b6016468e8b0e80b301fc5828059002e007c2f58c090c9e5abc58d405b802200ac3268007141a0dbc01e894d157647f4587927f00b207d400f851d1d3a286c5824059a4fe4a1c0fa995f11a500f6326802b1c5a2c5a015c6bf24c200ac326928b007a01642b986bf0cb24ffc9038b9080b31934015810d04de001c9118a4a809f001c525403d8c9a2e82015c6bf0da603f402790d5067600f4a3a82a100b21964911826f0055016632686850dee01646ed897b250a49fc085906316bd01666ed8b8a807b193407e8007009e435419d86691252291494786f728ba00f2027d0d507c2016c326800701fa0f843668b9d0a9a178c1b78289054264a4489403d820e2e32015c10d237e1934366863310962a84a098d1d17150046027806b007a00ac359869d0d361ac4008809910950046035802b0022465c03c86e306310046035803d00561a7434d801100b2026615f8620802300f400886e30d1201e435986b12932212c62d846f18c101e601e802b0d661a7434d86b1009e319c4258621057e3102027c03d009d019e1068cdf30e1016605a803d00221b8c34486b30d621ad4425885318d630dc6308c55098219bc597403d80d600ac371814d030e00f45f98b1d08ea12045f880b517dd00f60a6806b005601e4008806706220afc06a82ef0302057401e869b0d3e01646058c3517f6308c1528c4b203e156a03cc2c50055019e015806b029a061c01e806700221acc35886b5013201e44ee89c9087a036c02c8c6718a6289c06f902081b71b8c5f18bf317de0c7c06f85d280f300f4015806b029a061c04c90af03ba0ec4033801101b62f8c5f48be100f20bc41fb8be724622fb206dc03d005601ac0a68187013242bc0ee83b100ce5ef403c8059002230d409182f1246230a204cc02b00d605340c38181007a019c0f181590132062406d80591835036e015806b029a061c01e81e300ce036c0c081590d621adc13a83b1125e284c5ff923100b2048a0c4c01117c62fa417b80ca82b300ac359869b0d621ad435b869f13ba272458f843d17de00fc895855c829b00f4033806b0056) (ReplayFast.packedGroup 6 0x1742ba820f29ba22d2026c23d191e016c036804d037a02649b5806d04ca0136647806d047a0134120992d013a15a454080a79c5a2d8204ecc8f1fbe03f4553405ba0aa323cae4809d174a18ec02d8246813b02748f6404d991e08f402690552b92027405380fd8d9a4af47ef863b06d1029e5a1954316c90276c9e81bc809b08f4026803d191e043413786cf00ba15a49119185150101360268c8f009600f404e941f23da2a9c4c09289121902761d897ff00da012c11e81bd0d9a323c04c8fdf154e41dc1b44099991e506a036cc8f009600f403695cf152d01b6a478c8f007a573c553405da3da323c9fe404d8096323c0268aa728262e42026c04b191e1aec02695c90439013635d804b191e0fb431d92071719012e0089000807b08f401e8c8f13e21afc52390750aea15bc0759937026100f611e8365007a08f464796e720ce291201ec5750ade03ac94b8130804b00a401e94d70022012c16c804d2f1e1774164917b29d2324c0128213088a457c2c889a10b26193c33d867d040e1be4b29801d0ed25df492b83cd2a1a154c64680dd000e051c0c7952901fe4c3ca91404d80960b64026858d0b1645ec00f910f207d013600f982f0bba0b24010917b009640fc00f82d900ba01346c7876d05a260a4390404d8042007c02585dd05921be49b6824f2da6013202ed60f22f6012c81f801f0bba5e3c32386450b0e168402e824f0796411202ec5dd237e45ec81f83bf0a1601747b1828700d24d14161828b03be054c0368983121e085c5c9406d9d5201b42ba829f10e10176010801f30510136010801f0b222614c34404b8bba0b248df85df093a39cc681833304ba6234a748e5523f206bc0d984ef26b63b2c4ac97fa807b00a4b5185dd009600f4b5591bf33020044365961520c5012e2ee82c9237e177c24e882f29ae5b4cc4681b8807b00442ee82d9244e3eec578915f0b221b2cc53402981fa0264025878d161200a45838631009a233c02e8b030ae213ec04e865118de3f2a014c05d009600a401e901926024adc978841f0022176c16494d7056e66046f195f525de1c5c8898f1c8053012c07e8099007a029c278802922ae2c0c27d878d161100a607e8099160a00a407e8099033e10f44678007316a2822014c0fd013200a458240a781fa026409180a71611048e07e8099160a00a40cf813d0246233c2b58637087a3eb2091c0fd01322c140918b07304e012a09ec0fd01322c14025802902462c1cc13800701fa02640cf88cf0ad600f42278b051412045429d883104de26e453b8230805303f404c804b007a415c01490631412321c4dc41239a32027207ec04b0d9241340254099800e026205ac1df2d160c3204cc0b5013227b205ac0070132029c51a809d016a57444c940b5800e026405a89fb014e28d4177809d0d86329cb6240b5813a0fd405a80fd0d5651cc8e040fd85ce0f3ca1888e106720a4a05ac03d014e0fd404680b50d5603ce54c8e3323820c1433340b5807a02341fa89d70696621204cc04d0131029e3c6804a8133029c04c809d2b2e029c04c821b016a012c97d8158813302d404e804b01322a2c379981101e50266ae7805d013a026454540f3809605645478631027902d604e803d00ba02d400d80991516017405a803d0036027404c8a7d2b1e029a05ac05d139a027405395971349029e07980a7110e09d405a40f3829a09bc05ad2231161029e01e801b013a012c90f88b101330dbc1f080992b2e239c42f904107f20fec97c83170b3216d4b638154813300e4aba88f480bb487c025404dab12012e04e8011007a026400e804d23fa2dc401e80990096017400e804d160a6694546404d8022012c04c91fd009902660258099014e2dec717809900ba02745488b09000e05ac51a40998096614c02580a70c6a2a340038a3100ba026458240a7800e0174053817d1411029e05380b51521036e1418fdd2d0e624c9048733330102d6053804b016a46fc137863b11c6012a05ac00713d9029e04e8007014e343c51a40a787c2583c0038d0f249a264a051c5dd056226fc67b83c11e91017605380a30096323c5bc863300b9029e0258c8f014629e402580a3191e5b9c31d8b7a8147028c02e863b0095028e025803d003a09a46918b731522535c7ef8565099a2d3a02ed8530095016e1d886fb21720644a0185d08097016c051805d16fa2e1431b804b067e2cd2051c04b166a01745be843b04de028c1ad831100e612dc27884f50d161bdc5ba40a3800e28dc0258b3500ba2df44e782751d4d01ae13a8820809700f40258b8500d600745be406b81462b5401e8a93014e2c2c03589cf13c203ca053c011009647945c2406b814601ac56a40a380962e1401e801d16fa65bc05a404b80962df402ed22500b752ac079404b8c6e027401e804b01463d0484a826f09e219cc04482e12676042c0538c85146d012e0258ad500b601ac4e7405b80962b5401e8d0d000e016c51b404b807a012c06d805d011a273c219930901e7001c51b405d81b603cc03c803d0cd2131407e92af02460ba405e81a301a20172091c09d224e273c0448675067633f207ec49b00f219a401e80ad01fa0bac2f5837f299e683207ec0fd0dfa3f9c7a6904881fb411c11b81a725b6078a079c09d09e23fc43398d190c9e469414540db807a3d0405ac0b5139d))))) (q (q (q (ReplayFast.packedGroup 6 0xac590436780562cc21b1c02b14f50d7e01589c286a700ac50e435180562bca1a6c02b16910d1e0158b38868700ac4ad433f805625da19ec02b13110cde015891a866700ac509432d8056280a195c02b13e90ca60158a2a864f00ac538432580562a1a191c02b13910c7e01589e2863300ac4ea4311805626f2183c02b13c90c160158b9685db00ac54e42e180562c9216dc02b175d0b660158b4a85af00ac57642d380562e6a167c02b15650af60158b6e856300ac56442ad805626ca152c02b15d50a860158a64853f00ac56842938056295a148c02b13550a260158aae84d300ac4a9426780562512132c02b1315098e015899a84bb00ac497424f805624f2123c02b12cd09060158b6a8477117c2499692813f54c4014409d811a486c84a937506b6099a04cc51f005100ae04f802b047600ac8df826f01323f6ca95809900560274ca491be813b15a404c8241013a517c54442418056594c11d86bb27d22a1211dcd0f013108c694288b48133001c04c9399000e4dda08fc34121aa27aa04cc099000e540c08f42258bc602b405b82e91b3d051e0518e331a12583468482e7028d073ebf4802882af163c014414f902a60ea068c58b005102d69a18028814b1a342fa4047816a2b8c5d38aa52ee2011c06880a51632164c5fe40a592fe08c4112804701a25c5c58c4047954a02d402380a5005225fc5718231039e503490b4047816a034458c80470cbd02d605a80071492053c01b8aa52aea0dbc9fc8b62829f001c0688b1902ae64f45d397610052055c82a8b630a32292455286c3029d055e014897f046e055c5b1851916c6292438393ae846f0344c9b8b18829f0dbc0148ba70af61ba434c848f0c9e175432240d18462091c4bf822501a2277405a824712fe08dc1fa814f171e10a4097811102ae242a0a7c241174d034611b8ba70476091c4bf83f520a62e3c0a780d0848f2e9c127824180ba090211bc3f506f62b8c4e08ba728d625fa0e7c007044a2922097d4f927a502d60038a49292602d411b40d180662d8a05ac0471632001c5248ba7016a2b8c1bd89c0816b011c58c95d5049d011e5d38aa50096011c59d8ab115c5011e0238b8f04ba2b8c0d58b4d04be073c1198d812f9653a2023c047000e02d2023c23d008e03441198ed3021604ba068cae31492098c81b4047974e02340258b8f035656148c580470466242a05aca491682091c29280b501a22b8a05ac23300962e3c09b8ba306ae0ec420883d9218e02d40ca807313b21642123c0371492006c5b1811501a20c1a0e7cb8f006e091c28f826515c62cec0d58df32a922d340e7426584ba2e3a131c90b022a006c5b1425d974e2a9436183e30b620eec864865f28961bb212dd6892179093e55280070d8608ec5c794f504760fd401492f90a4a164c127858c84a34bdc014424f971e2c645248195049600a40d5982d15c5092e2cb959529e9091e5b180072b1e2922097c307149103460d582e7149e0f4cb048ae922e1011e03c8047011a00a406881ab025e58248c580bd08121254b65404796c61a94023897e82af41540ab823f80b2657a0abcba7154a1b0cbb0823f05161b2c82a897f0a3a2e3c12385e332660dfccaf8b4109ea092c2308dff27da055c81a85af03de127c4ee8d3d2d25091e5d397610516091c1bf995f047f2e3c5a084f520aa16fc97e8429047e2e8a125d95f168241544bf8a5f125634f44ee42478a3a028cc408544847f08f452496ff047e57244bf423f8df22e9c55286c307d20f6411f8b630dda164ca3883b120da5d844a784a123a908fe5d38aa50d860f6429786ed047e5d84383807f136a4e32120cba300022a9211dc3e1154908de4bf810b022e485c5b14231800e2922112cb63022e524a10eca570a5e0454c39937e84273d7c7ac85791ca5083e64d857919a9081e04682e7224e621440a828d0696544c4eb41f5a17a40dc04dc26f01350046008871a83cb004474141bd80225fda0dcc0110a9d06ce0088a1e835f00442a041a9802217820ccc01131a106460088cb4831f00446f1418d802256c20c4c011229d05f6008905e82b30044ba241558022101a0a9c0112b89053600897da828f004421b4141802225ca09ec0112c2904de00891e48247004499f410d8022338a07fc01120e103f6008926a81b7004480340a380221aba04fd7c320c60044051809f0056001c2ee97270d721b5404f809d000e15d407589310aea00ac04f8099026e0cb204fc02b013a027c04e82950055028e01580fd013a001c07f810d29ae1134222970f024e036c29981a9014504368bd802a81ff583c01540fda62200aa053c4470f2a0724156849b2ff502768df802a813300ac8df804d0056594c04c81bd2c85026601591bf009a52bca6b96ab2ca660a436a8007005615d42b780eb1a1e22ca036d653240a52fc27190a52b6501360088283051e0a542ee8fbb1a0e10bc2f0402b809a00ac31c94db04b667c202dd0e305e25862026c2ed005500f600894c3165100ae01e804d00b600ac03695cd0aea5662036c06d0132507cae64099807a013402d9055005501b6008805b007a00ac02691fd0d9a3f7c1f6857520aa050202dcaa700b6523c54b405b809a418c085800713e2016c551805d802247f202dc63b27b10136ae680110ad206f454091fd014d00f6026803d191e) (ReplayFast.packedGroup 6 0x98c1e2829680db048407f806d1e86025a036c00700da0484149828b086605f457380470bae006c140830682fb01b4090809704ca13c421984472c1e0b64910830680db048407f817d012e111c7a1960f012e0074003843306be0c041888263052201b402b928486bf025c00e800706a20d4c1a1836300da4a2401b4301803a0a2c36084f1244209a437c920506ca193c18093810dd50a0613a85f482fb05f40908097088e0d8c090809701fe3d0c00e960f02fa10cc278824f24420a420bec3e107ea048414580ff1ffa025c22284471c0655bc1f894d7056606dc27187010a1a03841689829077104867fe958920c61b2431540ffa43e5c5c14580970c62594c68a834d01fe00be1dc802e81ff594c318844d09e210cc76494d5216a0c7c68f92210679025e145862d008d00be7f980dd0dc200dc0178cc108f23d9426f841f205e418cbe1851d024232bc2a880f9050205f407f98f6805f3fcc06e86e1006e123423a8cbb09be107c81790630a3a0484657855101f200bc0688cbd2cd6025a06ec6e1006e03747f98cc51eea2204090c5c50b92602206ecf6f01ba33142448f7481bb3dbc37080372dd203747ba85cd024211bc2a88f6685f70d4cc74835e846f11ac765846d01a2007cb8841cf92664efc360848f1f760a2a0e5c1c3066651c437d9809006e097419483990ad614e492881cb0a2e12420e1c17104c6070c2a6924d06ea0a4a0e1c29303860dd41fd41c382e2073cb298047038600341a98211087612dc27893bc8387073c0e1854d2902084455483fe838705c41318341046e0974149844901120b5417d81c325f508de0e7817104c611442a6823725f6084411f94fd09e2173211fc2930a9a193c328828b08d6469211bc4510a9a05c41318341052608dc871832c846f11442a6849904ba08540758237047e0ca211bc17104c6073c228854d0932084412e821501d60d048d5848f0b9a13c4a7e86790c9e18dc8ff8236893305c497d826288a334740e7c25d0262114424c938902160a4c0e7859724ee15f4cd18328893b0c84068449984ba04c40b8826329a60d4a228c19508a21256190802889274acc1454491832a00a2240c5770b5d00a62c6802888db1644014446b893a00a2234c4a1005106c60d8802888cf128c01444658b4600a222fc5a5005111762d5802888b716b401441ab835600a222cc52b00510e2e29680288643149401443019c0666aa078c33501e106763c6819c84b31b2c6ff4013800e004a059c17f016506be2909050832f4cf40d7405180a2065a0fccd05089d05c60b8854d0642193c0fc800f2d7d07e6149960f02e2153409b8333065a0e2c0988301005207e41ef80470dda118427f80e9076617d4137825920a60972180c3df29ea1a3c180438b82e201742a6437587c20caa190c1710a9a04dc22e833283f31164149417182e20a4c0fc8375065a117c0fc817106ea0e2a0fcc293064207e449d845a88bf022416a845e87170cb41c5829286430a4c190808905aa0b9c196845f8bb20caa22ec44905250c861908131084a00a414983290a32117422dc32d07175d3c195432180520a4c2cb92ff05160c84327845a86430a4cb66845f065907e6149864f0ca2619414541718526583c02382ef07160a2c31b86c10bae1944c07860f274e4bfc33a832103f211240b8437586a6583c02383750c9e5b32180c3010d820a2a231d397065910c6098843108c3164c2cb81ce886334542a6813109f6011c97f828b0c6e19cc04484310d96147407e85bb0ae260a401b445fb2620caa22ec2e7011211742478581032a0f4c1ec953b0655117668494df0bc60f649d3828a88b71ba422cc6c30655115697c832a88a304c414993c1065511269fa832a886f4c4421ac637008d10b6add8046885309d4aae864f0a0e5d32212d717006510768d2828a88370bd41334415801e5b02207c33704320c42205c2bd064a0f8c14f43d7837a11921d7c37106de0a8214bc263250a0a4213ec35304ea0d7a03fc5d70515003e03f82e7026e003c14b80e883ab518413e400f826e003c1458a7704de0a6442d8046811f016404584bd29d2624c07d808e80ff0b9ca2d807f05ce01741ec81d5001e0a2c02385d704de0ebc1eb85f4875f011c007828b0d82175c13785f50dda1bac1d785930c9e618c8e080290bd2511cc1d4407870e0a4a200c381195501fecb782e700fe50dc023407f80fe00a4173805d026e003c14583d90c5a175c2f685f1087a00e40239577033e414c12343f78a3a4fb2084c10922350fbe16c836332620ac20f9c02303e50fb6c748046825f086409743e787c21b0c994816b06de149c375402b80561dba11bc02b046d011e0158046843b00ac10e4089805602220cec02b0339087e015821e81eb00ac07a40ed805603b2006c02b0019015e0158056823700ac08d429b80560a6a01bc02b006d08b6015822c80c700ac03141cd805607321f2c02b1af10f760158f7a86ef00ac1bb428b80560a2a1a2c02b06890f5e0158db6879700ac79a43c5805638021e1c02b1c150f060158df6877b00ac9d443b380561e4a1d7c02b075d0eb60158dac875700ac4da43a1805662921cec02b31310e66015975e872f00ac6cd4395805635921c8c02b2f7d0e3e015924e871700ac3ef437d80561eba1bdc02b15810dce0158b1286d3)) (q (ReplayFast.packedGroup 6 0xb4c18282ed00721b0c1b785192aea1a642c080370baa123c5db83b104661914325864f05d60f34917818f08220f1414540e5826e069c0ca800700aa035407282db057a146410e8581006e123c5db83b10466446c32582eb079a48bc0c7841105160cec31884fb0cf1039609b819501aa0fcc06a8597032a039419286c30dd215fc3278651091e1072072d56501a9024e00380d505260ca4098809300f21bf406cd565000503560d580e4817b158c1944093800e04c41948293012602be0ca92770355024e00e8047000e0a4c098832901ca165c28c8093076602bcae493730a6d02be00384550665024e00381310526165c19485631d29020e37582da800701540ff825f00f2000c057808301260774be592bb06920acc05e83d107aa05540c480d518ee586c88d823b08863dfc16540d5869243ac06a86a306ca06ec2af40d5a8020d2414580b901aa028c01081270bba5ecc381828681ab446ca7481990846072205ec3490d5a1a9c35583650376155a049c079010602e4204823307a21b4435686a70d560d948458644810702e40578055092e139427392bb081208cc1e886d1074d000e02a81ff01ca06cc0ef97cb000648b4049808301aa62ec213842119a5024e12f82ab01261c741c08176800701540ff81b32f96077c0728003090202ac1f4820b01261c7c4d482592ff5000e0ff81b303ba5f2c0ef825f017a02ac06c80d502ae0624a0081ff1a7e0f1cbe581dd04be06bc07c8c77006e0644145914501e2331c001860702c906be0cc911b2ff6191430c82d082af07fc0d981df03ba5f2c05e80d90156097c1e884110d560e048cc81972ff502f602a81ff017a024c38e917107521aac1c095132ff606bc115814481cb01e4072804b02ae097c0d182130d5a0e2c1e883d529d20cc4cfb42138346097c02a802908da171c23581df2f96024caf2969482af119424a40e580f207fc072846902ae11b4277842a83ff0ba41ea83d30d562fe2072c1a304be03940ef81dd2f965a54a8994e907aa027c07c8c7712aa083401b80d5080632ba072c1b30dfa03940ab8201222d03960d981ff01c6039405583f11afa0f4a0ffc0bd1a9607fca1c80288367089c58841a388b2119c23641498886112cb4a4095808e0a2c04a8f1f045e45e2054c43f0ee5020617182df03560f448c597c9070202a44a0824a80ab015402580810346069c0a492312bb642a42124149a37601541bc817106da0204025805d289e088c8934081882a01540a48055009600cc0d9805500960204046918b000e036c0f0823528161324aaf9870810301540258081047206cc3e388e10d560f1c67f864681030154025805d03be0204470850f0b9906ce0d9805500964bcc05b80b904520824a8c918b2f960954c5d841918ee049c1dc99e10756084a12ac0552f9601740118021032e199cc7841b383661252125c09f0052116420c41b380aa052602598a880ab01540d582e71ea601e41e98469001e2cac37e4055854e01540a482e710060f4c35583d9001e4704182864f0bf9052615392f3008e0154173880307a60224355837907b20d740b885fd074101560d181a704960d5c0d982e714de3824c4295ff00aa60ec719864b06ba4c9c213848104aa10441d383b10291092e186824b25e60e8402343f38b2e4174120424b854e065412596bf0c9e369a125c2a7032a0f6412543dd86420fcc014430d800e05c2153c30d07ba0b9c40183d306da0de41ec82a7080e531c170430d87ba068c17385e303de38cc04099030619105617383d287bb0b9c1ee8415001e46ecb5f83d306da196c32e81a30b06101a1eed2f303660b6416982db07ba170c17384010ce65fb4327833b084b0154c7841b385ce023403c81b325521bf40aa89da87ef165c18243f388b6117405e43dd85b613e416943c586760ebe318867482af06ac0ab41b380f21bc400781b287430b4c1b980df05d90dd62b3937e86cb02e40578e5886bf0c7c418854c86030e34bd78242852f4a141674281887a011a121c3af071106e69428288818f0c1cad082da818b031c0628dce836b5f942fa417b8526045c13241218a9a13dc1a940e786a604441a140e199ea337464f407185260444132406d80e2418a026d7c302f6111c026806d231e5c5422281b501ce0384140995b024266641f941218242090c0738447009a463c0dc4281850614f2121c02f024106e60578242836b01340bd844700da176c28784df266105ee0bd84210972114a0bdc0470c6e013403680070a9a05ecb8a90e122964cf47ee82890372342415282db07c6006c19e81b51bfa11b20dcc04d000e15340bd914b1fba011c1e595b882f70134003854d008e01b4220817b079606e47ee95b88373011c2f390bd073a544cbce417b884a04860268f43024201b40dc804d0a1614747a180470c6e12e41d084f101a205ec73082da82f71474090804d0a260384c368f43008e0e84036857120c63ffc01b817b05020b420dcc6cb0a260384285986d008e0e8427895530ae200dccaf82812aa206e41664121824201b2140c50b055e657a026d7c30099054ea7280e88243138426f83f6809b04840a9806d0d96001c0f2806d009a4c020a9c06d0d9614740a984450bb6542a0a9c51d00da438422981531bf619eca604121824201b20bec3dd060d048625c8fba81ff) (q (ReplayFast.packedGroup 6 0x77c100848080db1b24ac4862b0aa21474a4380070ada01b2072cce50af233b2037c06f2b121a1a037d5890d92176c18a806f20c5036618c883102610356b9e8046818f1764ba782d50111029e0ca81ab307a0cb2052d1bf04de12cc28294648133099c08b829e812b17740a395590bc901fe82c819e803f152c6694003803e01fc02580e50005024e2b18e608007019403f804b075a00542ee80d5003e0554001819523564174247915f23fe0bac1e6864f01260fdc16d40938ce618c4164818f051501fe00a85dd00ca035400f815500fe024c1b483270d8624cc1b98007066655d401b823518ee1a5c1a8843909ee4f3c15c84b68127035400f815500fe019428c809305120f9c36f4093802a177406c8341237e09bc14a828305f20b54200864b192645ea03fc015059e001c687829280cb007400a401f802a4894003801515ce029c00a801f00962b9c00180d50bba069c28e92d52d56084a00fc01f02ae0a4a00fc01515ce0364831810b071a048200ac0d900aa011c063801500ca007c06a8007012646f437e809500fe56f4098407f827256f4adb829306a6165c9558663091e12a47dd807f0be9025609c804704ea09f414981310b2e13d43314093800e035406380d9008e05540788099012a17d413a8092812b1a540cc8094813305540038065002a011c1d9843f02ee0d4204ac29304ea101a00fc055002a001c06380950bc6019406c804701aa007c1b686a72a26089409586fd237a0554049809901e210fc13a80a5126504ae2f18fbb0cb2109c30f401f80ca035400f8191012b0a2c0328047000e035400f809502aa146404c86c1253e03c493b836d053903c6063804701b203c40984099802a011c14981c905c1007e00f802303fd0256063804701b2026404a813081333f74add4095802a035414980ed30c501aeadd854c80cb031c0728015018e01e437e851d00ca19ec0dd4065a3b24ccc6f487471a89009e11e8064802b031c0038015026e039428e802700cb10c41494027885a036200ac00701b2011c00a843b06c651bc1a94015804e031c03294e5002a00dc003805502620d4c2a680990526165c2b8929a80cb005401b80c701b2011c0aa95790125009e023806b01b1005606383f5037e05741d890552b9208cc0728095002a0064013812b00ca046c0fc83ad0a160eac8c98ea51f4e57b466b4095818e415407282330346572406c821d0bd205540018093032a46ac247864b05aa0f340c68094843b031c82a80e50466068cb0d801f03ff17ac10941a38356068c12f97cb2c350486114854c81db0cac1f0833281b718dca8040c781b2011c02a805d0096036c17082db01da0b64003829301e20af421b8429018e0a2a076c0db000e048206dc00701da036c0ff40ed800e011c02e80d9043a03b40aa80f1044e1532076c05d043a011c06c80ed045651bc144422b886e55742148651051503b606c854d086e0b74aae828b1fae193c07685e309e24ccc17594e703510876025804701b20ccca37832683ff01740258055043a036402381ff04ea0f2c114c333044f0d0486a832a83ff012c02e80d903fe15341998223868214fa0ffc04b00ba0364418838702161a54753834d06a205dc0aa95870a8e1aa431b94a30c89048606c8047052609d40ff882081b71aac10e80db079a192a06dc0550096017406a804701b61ab41b68379070204840aa8519044a529408581dd03c208d41149685006e0ee40ad8c7e8243048406c421d80aa012c02e80d501b2011c247821d01b61ab41b68379044604840aa42238a32088c112c35304fa0e1a111c43f294a4a0c25a421d891e03540ca821d2356055210ec00700960654247805d01aa036402385810a2e0482109d4e905d6602c32584e931750486add854d06660484c0940db87a20f54198804b01b63b041f840db80aa036c02585cd04521f1a06dc0db325507fe219843f230a05520e7c0070665036602a829100aa0c1c02a800704c606bc18880d9039e011cb298001063d073e02a800704c606bc06f8310836746fc02341af809603660d7813700aa0c1c06a81b3064606bc06c8318836701540d794e5063206cc1ca9055006e02642b88e61060d02660d580991be606ac0d1825f2a8255220d9c055035e539418f82910632035400183070b2e069c36194f70dd20a2c32785e3044a0d2460481b3185d029ea7980a6839305dc0aa41bba9ce357470287470c26097a0d7c055060e0c4418c80d50b2e4be4148417780aa03c40bb830683331754346893282ab0154191800706520554023827502c905560aa828b000e0ca4980826f02cb488c192415582aa090415e86c102ca012c0cf8ca70649055602a8323000e0ca415e80d500ba007401c80470b2e0554ae0957a82cb00e406a82bd0b2e4bf2072c0e502ca04dc001416580f2024c37e801d008e0e8402a80790dfa007402380e5012605540b28307062205de06f829082cb01e437e801d008e0594a3782ce82cb007402380d52af200dcac1825f039e17a4b0d415580aa035419182bd2af60db4348841707a1039603c809300aa03540ca80e50dfa0074023815502ca0c8c15e957b0b2e41aa0b2c05500f21bf400e804701aa059493b830682cb09d482e859702af488c1674155863200e4078c275087a2082072c1950126015406a813701ca) (ReplayFast.packedGroup 6 0x5c400d8009002a025c28e8543005e00cc009995f04da090a017c03d000e05c40048015008e18dc01f4027801200f400a80470c6e418c085802f047a009c0b8803f826e06e2013c03d005e08f400480150a3a009c2a1804d20c6521c59b80970d96011c31b83b1006e012c1a28571297e0a241e599330bc6627c0c495131d9a0e741f182da805f14740138b370a86418c004803d002a025c36580470c6e0ee4caf995d026a061c15795f5313e0b340a6803f00d60c7a013c009007a0054c9c8096802b028400a8009007a09bc0384015800e00bc025803d016e006c0038171002a009c030803701760e5c0dc40bb89f603d494282ec80c300f400a8027075a018405bc03d004e0054003802f009602dc18f84fb063102de0048007007a009c00a802f00960fb4037c13109f61532017c03d00120054050802f20aa00fc831810b008e17dc2f8822d0d1a4a14037403f807a00fa017c015007a00bc01fc0330dfa46f2017d063007a0ee48c28009002a00dc0138047021600bc06e80d8805f13ec2b883cb1d8d005628e8fe9000e0054017803f007a0024038c5f7008d00be01e8015005e00240748061a0c64614030995e807f00f40048047007e09f421d92b30516015e32c8dfb024100fe0049185088210cc311803d0012011c28e948700ae544c95999090515005600a802f8df2009c2789292802b002401e802f002a00fc01e80090ec500fe01e83b901cd00be01e80c8804f001c01380090a3a00bc03880bb016e4614a438623097200fc27e911b32be192cbfd86cb01f902de05b803d077202ec06980e781ba4612069c6fd00f102ee01e8071016e00bc01380090a061d8c8c284b920c646f433d98810c8902de0178071004e02dc8c284b9009600fe8c2906332be0184caf803d068a4614219906300121474c40864b05d600fa05bc51d0a86012c0138071005e12fc2198009007a4ed402380ff0bed01c60178027007a002400d9055002a034c0389185009612fc25c8ff3126a02dc88c80bb09c609aa05bc037002a078c89b8caf1912062405b80b080e3415401e83b90012005403840d3802a5394064c3b900e30e44c0c402f804e00bc2858071007a00240a98047019210ec17d40c9808e4accb73828a80e300f40048027005e142c0a9804700e20bec21d90630216484c05cc32b05261b0c0374071aade380c1f8803d0012415400a83b907223d52017c027007a4614025807106560a4c361806f20aa00ba038c009230a10cc831810b007a484c023406185ca620418784bd0c95015e01e8009008e4acc683828a807f011c11b85f7045a02dcad6826505ae37f41494027804e002401f91850c461474a43800720aa07cc831815d00ae657cc408f6f030a45fc0c38ed71f863acc7158cef019207a4016847700c23ecc38483bf06ca1cac36582af0276054489a812307d63c049a0839f1cb9015e01383b11edd009e01f8007007a002401b805707ea3dbc02580b901ce009c08682ef29ca05c49da806900f2103407886730cf2090c18d80d3021603d4038811130b616ec267837d0b3604a2086c03d0012011c07fc03701fe09d4098825d0ae25082013c03d001200fc00380571ede02e4073804b008e5394013810d04ea4cb407f40ed86ae0c02073c04b29ca011ca808026817300f400380090036015c7b78ed7002a02dc0c48f8e816f08b4023817d04ea087c1f1829280af00f401b800700120ee402b801520c65f0c09f80f9016d015e01e83b9017100fe0048ed7007e015c83191851f8606b47d98477311633ba02bc03d0012011c28e80371ede0ee411e804b0242008402b80d122fa38ac7e18c2d0ae2058c00d80d880af00f400480e7008d00fe0048057133200fa073c42101ce10ec7d4403f9f663f0c0f584770842114c01f8cee80af001c02b81210032008476b803d0012011c076827d01d243741a3826107dd03b602b8fc320aa04840108ed7007a0024023843b1f52107c7d9847719de468c07693b501d103b682a8fc31f6611dc67791a31b2200f400480470a3a003413a833701da37bc0bc98050925015e09080191dae00f400480471ede0ee411e80e708763ea402b801b002a04dc0f283cb0d964f441454057807a00240238ed701ce10ec7d48f6f077208f45108def024e4a9411680571b2251bc0064127807a00244c3804681cf00f401b8f6f077208f4004804704fa006c0738a211bdd0486004995881db071c0e28eb31cd607ecb8e40639cd63f1c2bc8fbe808332046f5848d1bdd0026004906280270ee40314009807a46fc020803702420074b29917b0012004c031c24900c63a4c748804d090e03b2090cd1522f604840938133237d048601e8041006e46fc28e903d22f611140048121009a04ac05b848708e23d941388de0825703e47f58b328243002406e850b075a3dba020d185088a0102078c28925120cf2076c3b90492018c74740b987d60e447a740b79c363db40b48167197e1d84747406f85260ccc076959f038501b61af8046807b418c03786c92b1218ac8c281ad0a3a521c59b85430d92562431580070db601bc423806d0ab64d3c89b813f016e02ac05c801b1c0a0dac3908ffb007a14f2036cb37243e1474a4385430d92562431586db00de13acb32904b00da006c702981f007a0abc93695f5165a45b49858f9908d6)))) (q (q (ReplayFast.packedGroup 6 0x6ca03ac165002501760098385053e017415e4013839e001c02d81c30b26004a037c28b2d46011c032c563073501760cf805b048e51ac194405b80060e4400e805d00b601941b4832705c21b0c375864f0ca24544c2b828a80cb0e4402e89c100b5017602d801d054a0dec150800105ad016e02d8003000e0cb202dc00702e20ccc195801d0a9a0f6c9268262803b001c02d805d003a0a4c098807500ca0cb4195993125f2029c0374075826205c4149825d001a118a00ec01d217a00741dd839100ea016c02e90c722a240dc1fd83f905e20c1c18c8291326243bc42f401d80b6017400e807d00ca0a7c09298b5011501f603a800d003a023c14f407580b6017400e800f00ea62d403e808b0249023ea21826681170b5c150839125f24fd4942885f02d643541fd8599021e080a03ec05b001e0e446264075801e016c03e829e80b701d4b298047000e0ccc02d837b05c200741c8915105aa06d4b29804704de09d4a2d831080eb0c9c170805b06f60dcc1f19931229201aebb8832100c306542c9802880b7003c006401d803a016c188806b033d016e00e8007066610cc02d806506f6018485e405b800e007419982ef033e09a49ee800d06f50076219800700b6019400e829f065201f403a832280fb0bd415e4075853e03540ce8600803b016c21e801d008d01aeb07828080c309bc13a8601008d016e03e808b00ea10cc04780070122018421e8563008e180413793df001a045c02d4061801a01aa02dc26504ce01841b8805a812309740e182190b26158c2de407580ea022a047c007026200ac81b800d0249022e03e8007057a091c194946b001a0a7a03ec007001e05c403e82bd053e51ac123407d801e001c0b8807d0116026417982668117001c0b89037000e022c0b8407d801e001c0b8807d206e022e17a801a80fb049403ad653050101c615e8325326200e2037c593092901b6106848080d70ab41888319060e103c9ca4061a17a02641c640598542099c9d8829e80af0a241bb9404809b117c014403f864209c201ed6ed001d00d61c79285064d003e012800f00aa0b9cb5f91bb070200d401e80ab029e0d6ccbd403dad7e196c3b4834f00ae621201ac2e7029a0c2a012c2e700aa018447095e500d6009401a828b11fa178cba6866503de1ab41c0837f07922c54325932f1032065c213808b317600a2012c06b00c2579402a803f009a0b9c0238025265a65ec137804300b22054a8994e91006275c47e80fb06720a2c32496d5097a00f4b36817126de0cf414493b1048100f6162954e804b01ac03088e107b2015402682e7000e2b2c0b886ab0c8e193c01286eb007a0af2035c06100aa01341739127310a1014aed949b04120b0c16083930235018602a82e729be5afc1e783d30c7a13a4030801985ce0f3c1bf83812d7e537c27483d300ae01ac0d880190116328200cc091003262ea035c2e7079e0e04b5f94df09d20f4c0f7971d201611accbd405785ce0f3c1c083d300de537a026c2e700ae1aac1c0864b00d60f4c036804d00df02ac03e971d08ce544a036c2e70d56191c7198061a24e621415a900b06b203cc35582e70c9607bc03081b080d70b9c02b86ab0c8e38cc32595e507922c548a280b5009a449cc4282b501e601864cc934a809b01340ea405785ce275c8dd949b015a576c19c997b310a1924026c49b011d00fe14c800702e218540d086a7012900f608b8296804b009419e4033825a040c0ad400d8006003200ac1ab00510036004800d002a00cc025803f2ca600f4023403faca6011c0048291049e520c192403d870a0dbc01e80df060e006c94c403d870a0c441c792988067005409b8009001a0e14019829b049e0bb4193812f052100ce006800906de00cc1e1957b1a1e011a019d2850019009e28c81990d31005600a8289001200341de9284802b003400a802705220c1c0008310804f00341c28009004e006c14b40278012003400a80250066009c00483252906011a013c38505364e7c1938341004d00ce1c2800900020e3c9424027a6020a2c32883ae804b0994127800104d1005600a8025001a0e34137827503650096006800907860024025802b070a0e6414d801b0d86009c37486eb0b2e0f64012402f86ce045c1a14025876213ec33986770676104c0128434804f002432786510516009c0238637008e09d498485f307561a4c8d2848f255611aa013c5e323fe0b2421794d70351006e0bd82bc802b0a44004800d07864a12006c007002a02e4006864f24090036149832b0d861ba437583d9002a02e437c87550b26005414980b9001208440e5813108c20034be796ff0399005600a80b900120ca412e82630526006c098832b0d86009c2b1806f0b75009e10b8037052608442a685b70b2e00bc11f802724420d4a017c6eb0cee0f64c6440278a9a08fc1d98353014a011a00dc04b0171005605c804b026215349c580090179004e22a8292801314747f480070026002401e8015012e011c31b851d3266006c8318b37290e042ca898d0700d9006e003851d0012004c01e8015012e1b2c0d28027008e18dc00d8ec5005e15341a683cb063e0cf44968075009a351c2438d48805f002401e801500ae025a00dc009007a005404b9055062a0482009d325007a001c0b88009008e005431b801302a606e2009c03d000e) (q (ReplayFast.packedGroup 6 0x25601288ca812700944694091804a21aa047c02511ad022e01288d081070094507407f804a284203dc025141901d60128a1480e700944554071804a27a2036c0251105019e01289ba80c7009453540318006015c1db80631b9e37bc02082bf058a37146df831704a601a406580c505ee00c43a697cd179e37c46f386030c62214c89e84af00f500c601882f70e9e1d44382876504f618dc858406380ae0b1c0204047808e012c01c405b876e000a023c06300b600940cf85c10436011a031c00300b6002c02b83b7004a067c2e080012f59016e012819f00ae016cbf38003076e22ba02dc025033e086c02d8d4307c200be0178037806e24da017d017005e16fa02dc02500fd00ee01b886c8017000c3648063000e00ec005805d00b616ec2c985970642156a02dc00300ae159c038400b800600ec0058067000e015c6ee8e2300e2058c7c5403b804a002c033800700c616c402b803b02fe5c2c0fe80eb0da201846ee8ccd02de3e2a01dc03b0016019c003806300b601b402e806100e605742b386d104163f02036c0571bba3a6c7c68f8b02da03ac0c08ccd1f16154423b8f8280b7164c2cb825100c216e201dc003004a018c2d880572f260edc012800700b6019c031808301d5002e001806700c6015c005803b076e59aa01dc003004a015caf280b307d60eec997833506262384104923f00da1b2424a855100ea0edc01d4075804a1f1a036c5b10b2e12047348eb11bda3bfc79181e7038203bc12b873c8017018c003806700ea002c036802507b20fac4f595ad035501b60018057076e00942d880eb01164fc4b3f806d0355022e01280eb2462015c154808b043601a416282c70612263c13c815f1a35022e2b385c080170094033800700c616c402b805b00b2002a03ac059004a001c03a805b00ce018c2d88057001703ac00580838106248410b81131b61020e003806300b603ac2b385b1270e1702036c5b10b2e01b40414089804a2382041c0251bda38a40af81611d6229b4676407580ce018c01283eb2a3207743e382110d5a00542df407380e6000a033c00300ae001c038802500ea042c00380630b62015c0ae940b028615c403e83eb2bca23840d5806b2f9655ccb998067013d01d603180750ae2001c04180611f15020e003807502ba050c031810b00fa55f4a05969503565f2c10885c080fb49444f5805d2b5901d6001800700e7015c038c3b701d50036012800c80df00940719708800b3e2c79f8efd1bd633ac0028e2680d700948c64063800e012c0984061804a279c4fc405d804a067c1f089ea80b700dc4914057af1e000a01ec4ed0ccd00de01e8037150200940018007007a067c3c69589243e00e40cd8a852916268c14782fc807b00f402b88f300b3562400140578006075c012945d033d00f6012819f042a4a9c01e405589f6477a01ec15d0079012e90f8002808f000c3c680032b1223ba01bc00303ae000c01b9589007b001c5168969250a2a2201bc007006a00940cf8219254e00940cf8219150a27ac17f946b07f6268c1ff8a5907b20cec1738106806b1e34001402f86420052015c4610a1500562c985970029009e2cb8320804b211c001401d80061b242c985970ac2214c068401b81ae04c2009c01300360074012848501ca3272012cf9f0af2397a00ec48b08fa083a00dc01b091611f466d401b99da12147d3401381c2398c23f8062801f21fc13a88b4801b074c12440038012003c006800700060cb40098293018e0caa007c30d0007009c00e801b055a003c1ab8025024a004c14f800304ce026416b802b04de4ed403981d10422085c01b83b108220f649d3806e80370094001801b00720cfc9d882ec8037000c0068385002619a4173803500360f9404486c30dd21bac23083d9005e006427c9273310900d600780ed0019009e177800d004d00ae00e829f00064e6c1334027803a000c02c40258096003a00ec371003a0e24001800f009600aa00ec003070a007400d9036803b16c41dd801d081601c4192806b218d0076009800327ba031c12740038006583c0018055003a0a7c16b800f009604940098047004a0ac401385630b76164c0548597091e1272012c00300aa007414f800f06ae486c13780bf2b1a00da00ec00303ea000c0098669001e012cb07804706ae0bbc1fa8637078200941d5844f075a142c33c83b1046609cc75280cf0eb21b742084003801e0074691801d244a42f40098003003a0a7c09282d70ac613ec2dd80930b260c8406885dd08d6489a013c12509f20ac200ec01d004b004c06d8046803b003c025804704ea004c19180650631004e0098137001d004e007800704821534009804b060a0bbc16d828906de1b0c0138321003a0a940d7803d04de015a00ed0c900c25dc2009c0070a9a003415283710026011c1e5838680270034152828905b61b0c1f185d91a22020a007c01d001e1b7c009805b003a003c1de9037004a0a92009c01d00b6003c36f83bd206e0034152400f80260e1402d8035001e0174009805b00ea4e6c132407580b6003c009800107ca0e32007c05d00b6004c137800f001a09bc1c2807527ba510c15684330c02087a03ac26504ce651c19b400f8026016c00780750836099203ac01300ba045c9be84330c020a0202ec07504de0174009805b048e0074012832305fe) (ReplayFast.packedGroup 6 0x3bcaef8109341900ce004803700260c3c043801f0042001c00a801900c202840ae8033028a03e40584033800e005400c8061014200dcb0782ef1bbe36ac6e18dcb043603a418e4031801202840a1809d012e36f46ef8dab1b86372c2f780c727a20c7200cc009006e001c00a815d00320d2c00f801306b2036406b91270082088435686ab070238cc6849571320645744cc81b1009a144408c80308033012c01b932d0022621402182e7000e00cc00c8401307609842108427245a334a00cd88505ce006405d808932f603f48a2403380124cb4c42804305ce0574b5f980b006601ac200814318f100fe004859d016a02da01bc0370012001c00a803f014e264408f8a2c807f00fc0038015008e013c03d89f12ba2265a023c56b073500fe0038015006e00fc02580090262167402a403f8012005401b80a700ea15ac025813109f6002c03e850b0d2e044c01cc38b007e4adc08284b908d900de003804b002a04c452a807f04364a9c0f840158096002400a80a706ea00549428062802b0024028803904364e5401b804b250a0e140ae859d150a298ca75921902ea0c8402f801502e617040a180970296122c4204039806e012c9428a9a806f012c0569285006e02dc0048039070a011c9be958d086645ec4d34047801200e41c2958d07122894023403780a24a1410d9395005f002410d838502ba014c2b38a59006e00bc27884f90b6629d497d92ff13462a0c0018ece80a7002410d95932a9a416497d833b07b2563c52c89a3006e29d490d92a924320202028c009250a012c5448375153d009e00480270a1500ee004803a809354241114045808a194401a81f100b222e40258a9b2b1e00245424045800e01240228651006a01fa024c045000e0164075804b2b2e04c2022c04500a619443278049006a015a024c04500b601241b786c1074a448c151836f244609dc1c4924701ee07dc00480a7022a146c028405b86de4104029836f0ca21b0432780350746015e1ec80672d7e030a029d46f0093343c022805901260024aba80a6808b0f841fc865328ea014c42f836f250a0f841fd81e921b25c040664041a65a5afc8e082e701da1aaca4d40238166015a010c2c700ad007e15d805680270b0402b4011858a015a006c2b700ad0016002810d08fa11fc66840059efa33242458f808007015c02d8009000a5a8c00380c9015602dc05a809700d6011400181d9001a502ccf08011281655f405585e329be04f40ac83830146007c083401180ae001ca0580ab0bc604f4c1d8d6f01f5000e05580b7000a02d40648045012e02e407a8049180e02649d2820103c2021c00880033176027c01494e90d5a20e2001c0ab016e02d407a80b9012e001402080c9008a012460393a501320804b5181e1010e130c008845703d6000c69f864524ba186cb264011815602dc05a8097000a021c00380230042004464b80f10281004606480ab016e02d404b800503d606f421380110026092a024c0572d46001c05580b7016a000c13782c5051a09fc22781eb00920344010842704c1012622780d501790116b5180b5012e023484a962b0842012407980448093001c0248084819302ac05b80b50006039a042c0ab028a178c09e400580120012023c0b50109010605a8111012d001602b80ab016e02d4001800500b6039a002c057015602dc02d8005002302d404b80690ec20372002c057015602dc05a800300b601ac04b80070422033c00280110b3a3f0c675848508f23e947d8841f0206032423d80408023015c02d811d011d001602b8003015602dc05a805b01ea032c002859d0022158c0708889249a022a008c04711e5001602b80ab016e02d40358fc319d63aa424284791f4a3ec42f1841f02064d5c0088004819f02ac05b80b50006043c27d80390262033c2ce80d2819f13ec06780e107fa2222087c0ab016e02d4001810f019e047648b92a71171043e00180ab016e02d40878121199e047454299d3014d048602b80ab016e02d4245847f08e63eb47db841f02060324679411d82ea333c08dc9f300fe0f8452a410f8b3a043c48040d380364dfa019c20900660282067c08b09f6023a062c91700120e6c479409d8286025c05080c5259e033c6d5402781ce0234572969b01390076013801c804b25a40cd83e101a6009419780a6822702b42b185bb0b26165c19094890939044684880c8821f13ec2b188ee80d702ec035406180c259e403a40178046005c4d4410780260c8206ac119217a047205ec0a1020e3e947be80bd0ac60352083c0a1020e04367c584831999041e05e843d0189040e86580490166625c2ed813d11d9009601283548067009401940ff804a081a07ec0251531030e01280c281f7009414240f5804a5a7a079c0251de503c6012820481df009412240ed804a576a074c0250e61039e0128f1a81cb00941da40e3804a31f2070c0251c4903760128f1281b7009472840d9804a275a06bc02514ed0356012818281a700949e140d1804a62f2067c025271d032e012900c81930094a8740c7804a12aa062c02514c102fe01288da817b009456940bb804a579205cc02527e1000e8928002816f412c00140b58de6000a059c6d9000502b6364800281571b1c00140a9804a1e12053c025033d02960128920814300941f54099804a093204bc0250491))) (q (ReplayFast.packedGroup 5 0x14001800701d6003c1b080bf1891003e005800d800a03fc004400b8016000c00380eb001a0d84008800f2b162432007c001001e0122008c88b111e037c43f400d81d642f4007800104b6223a004c04b0012000c00688f3121a24142b180c4801b0024003800301d60014005800d000222bc45a8065116500360df8093012a012c04586370012029c05485630315002e001800701d6245c45c890901be023a002c003000e0014004803b01d6045c0a182310076045ca21804b012e4e6c94285ef00e622cc10c8db4800b000c43b887b0122001c075800110d1000e0038009000a000c005804b003600240028115014e086c0568b6d007e4e2a005c0090016000c0028115014e012c82c801a801700240018005022a029c1f083df150a012c0048115014e00bc00d40038006046c005804b0262000c00985672715002e004804b0262000c009856702ba001401280610216084410d825100ea04c42cb906f00fd000e025800902ba04c42ce80110422000c03580e301ce002c52a807f149a491c9ca801d140207f4368400b801213ec0058f911f1e003403a40118012167409880150022006410d8eb680330024098807f00ea13ec361800b00561bb2008c0090262057400a8011043601fc03a84fb0c6218dc361800b01ca036ca7a850b00721a5a008c0090262057400a80050216007c00c806903b606540088a55145201fc057983d14010046004859d0021007e004859d026205749c58964803300242ce8131002a00149c5810b02ba295436186ed0b26165c190825100520284b358192802b0014025800902ba27cc4fb8071033649344c68009026213ec013800a8027002402e8a2c802304c427d81ec801b19ac8ef40058012005400380372c1e006405080610026012c0068011089e0012008c15d00225e22002c50b000900360048015000e006405080610096007c009803702ba486c03c808d001a008cc0a8003017200cc07183d7036d007e004813102ba050c04b8dab0436085c0524013809600dc1ac8013003e0d2c0108007002a006403080a105de057409880310606010401e80ab0bc61884327802d043601d4a9d8070805b002473b8dab194a34ec7388143005a030493281bf0e921c5403b403d8032001c00a815d007a294404189ff01ca4e5201ec15d002a00dc00380190696007c0098359008204c403080a1007a086c03a86c1008a1baa01ecea11cee181c3048ea3007a3a62020c13100c202e49d2803307ba618c50289f72e9201d2019c00304222944041939513fd00c600a80070262004c00f803706960064030960f05de057401898e7061e021c019800300de) (q (ReplayFast.packedGroup 2 0xc0038005000203ac68788bc800300240028003000e03ac005800110fe22cc926948b07b202fc434801722f604040a488ac8017583c00240098006001c00280eb1a1e01ca002c003000e03ac0058093000a01b413a922300e50016001800b0012001400380eb00e600341b09285013642f2005c00b0012) (ReplayFast.packedGroup 0 0x1a80590096000c0008005000e03ac68788b88003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36986 : (runProg 6 (evenMask 217) (s36986,get4 s36986 0) p36986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h108 h110 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4399,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z5337,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z6246,Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u118 118),Z7193,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨(R u84 Z892 84),(R Z5467 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1832 36),Z6743,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2924,Z7439,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z424 65),Z4886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,(R Z5616 u127 127),Z1103,Z1103⟩,⟨Z2064,Z6888,Z2064,Z2064⟩,⟨Z3319,(R Z7625 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z580,(R Z5046 u127 127),Z580,Z580⟩,⟨(R u121 Z1280 121),Z5830,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7020 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R Z7774 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4535,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z5374,Z780,Z780⟩,⟨(R u65 Z1692 65),Z6418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z7256 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4794,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z917,(R Z5494 u91 91),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6779,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2953 121),(R Z7459 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z469,Z4939,Z469,Z469⟩,⟨(R u7 Z1146 7),Z5650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7678 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z626,(R Z5209 u91 91),Z626,Z626⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5856 u127 127),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u107 Z2428 107),(R Z7051 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z4079,(R Z7804 u108 108),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z803,Z5401,Z803,Z803⟩,⟨Z1743,(R (R Z6554 u28 28) u108 108),Z1743,Z1743⟩,⟨(R u117 Z2761 117),Z7335,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1007 84),Z5519,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6844 u28 28) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7518 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z488,Z4966,Z488,Z488⟩,⟨Z1197,Z5741,Z1197,Z1197⟩,⟨Z2171,Z6940,Z2171,Z2171⟩,⟨Z3470,(R Z7725 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5998,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7097 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4223,(R Z7843 u108 108),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4723,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z847 65),(R Z5426 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z6682 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2858,(R Z7373 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),Z4853,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u117 Z1053 117),Z5572,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2012 71),(R Z6865 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7589 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨Z1224,Z5776,Z1224,Z1224⟩,⟨(R u107 Z2241 107),Z6987,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3545,(R (R Z7746 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5305,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1560,Z6110,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z7146,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4419 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z5344,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,Z6322,Z1642,Z1642⟩,⟨Z2623,(R Z7200 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z291,Z4777,Z291,Z291⟩,⟨Z899,(R (R Z5472 u91 91) u127 127),Z899,Z899⟩,⟨(R u36 Z1836 36),Z6750,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2928 u118 118),(R Z7444 u28 28),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z436,Z4891,Z436,Z436⟩,⟨(R Z1123 u94 94),Z5629,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,⟨Z3351,(R Z7632 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z589,Z5054,Z589,Z589⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5837 u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,Z7024,Z2339,Z2339⟩,⟨Z4019,Z7781,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4561,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,Z5379,Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z6478 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7284,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),(R Z4799 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z942 u20 20),(R Z5500 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z6788,Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z7466 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u71 Z1161 71),Z5710,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6921,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3415,(R Z7692 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z632,(R Z5216 u91 91),Z632,Z632⟩,⟨(R u84 Z1431 84),Z5866,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2434 107),(R Z7072 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z4099,(R Z7810 u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z807,Z5406,Z807,Z807⟩,⟨Z1756,Z6570,Z1756,Z1756⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7341 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4825 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1017 84),Z5540,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6848,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7531,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z492,Z4981,Z492,Z492⟩,⟨(R Z1207 u20 20),Z5750,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6955 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3491,(R Z7733 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5275,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1485,(R Z6022 u116 116),Z1485,Z1485⟩,⟨Z2500,(R Z7108 u28 28),Z2500,Z2500⟩,⟨Z4243,(R (R Z7849 u108 108) u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4736 u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z854 65),(R Z5435 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),(R Z6702 u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2878,Z7389,Z2878,Z2878⟩⟩,⟨⟨Z386,Z4861,Z386,Z386⟩,⟨(R u117 Z1064 117),(R Z5580 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),(R Z6872 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z7593 u28 28) u108 108),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z555,(R Z5020 u127 127),Z555,Z555⟩,⟨Z1228,(R Z5782 u127 127),Z1228,Z1228⟩,⟨(R u36 Z2256 36),(R Z6995 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z5314 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,Z6126,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7158,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z5349,Z758,Z758⟩,⟨(R Z1653 u94 94),Z6354,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,(R Z7211 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z295 u69 69),(R Z4784 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z904 84),(R Z5485 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6759,Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4896,Z452,Z452⟩,⟨(R (R Z1128 u94 94) u118 118),Z5635,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2080,Z6896,Z2080,Z2080⟩,⟨Z3357,(R (R Z7650 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z597 u108 108),Z5198,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1317,(R Z5842 u127 127),Z1317,Z1317⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7029 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z4041,Z7790,Z4041,Z4041⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,Z5391,Z795,Z795⟩,⟨Z1706,Z6506,Z1706,Z1706⟩,⟨(R u36 Z2672 36),Z7295,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4805 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),(R (R Z5507 u91 91) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7480,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z480,(R Z4951 u127 127),Z480,Z480⟩,⟨(R u71 Z1169 71),Z5715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6926,Z2140,Z2140⟩,⟨Z3427,Z7699,Z3427,Z3427⟩⟩,⟨⟨Z641,Z5228,Z641,Z641⟩,⟨(R u84 Z1437 84),Z5954,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2454,Z7077,Z2454,Z2454⟩,⟨Z4114,(R Z7823 u108 108),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R Z5411 u127 127),Z811,Z811⟩,⟨(R Z1760 u100 100),Z6610,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2830,(R Z7353 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4831,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5549,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6854 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7542 u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z518 u43 43),Z4988,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1213 84),Z5766,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2233 107),Z6970,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,(R (R Z7737 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5291 u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6046,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2504 u110 110),(R Z7128 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4744,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z869,(R Z5441 u91 91),Z869,Z869⟩,⟨(R u36 Z1824 36),Z6716,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2897,Z7402,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z395 1),Z4866,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1077,Z5602,Z1077,Z1077⟩,⟨Z2030,(R Z6878 u108 108),Z2030,Z2030⟩,⟨(R u126 Z3301 126),Z7597,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z564,Z5036,Z564,Z564⟩,⟨(R u57 Z1242 57),Z5817,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2260 36),Z7002,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3752,(R Z7762 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z719 7),(R Z5321 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6142,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7166,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z5367,Z774,Z774⟩,⟨(R Z1658 u94 94),Z6382,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2657,(R Z7248 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z4789,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z908,(R Z5489 u91 91),Z908,Z908⟩,⟨Z1902,(R Z6769 u28 28),Z1902,Z1902⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7454,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z461,(R Z4903 u127 127),Z461,Z461⟩,⟨(R u7 Z1137 7),Z5641,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩,⟨⟨Z620,Z5205,Z620,Z620⟩,⟨(R Z1337 u94 94),(R Z5851 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2409,Z7038,Z2409,Z2409⟩,⟨Z4059,Z7798,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4631,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z799,(R Z5396 u127 127),Z799,Z799⟩,⟨(R u36 Z1723 36),(R Z6534 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2680 36),(R Z7303 u108 108),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4810 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z999 84),Z5514,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z6840 u28 28),Z1951,Z1951⟩,⟨Z3018,(R Z7488 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4958 u91 91),Z484,Z484⟩,⟨(R u71 Z1175 71),Z5736,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6931,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R Z7714 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z649 u69 69),Z5239,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1443 u91 91),Z5974,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2472,Z7084,Z2472,Z2472⟩,⟨(R Z4195 u91 91),(R Z7830 u116 116),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z828 1),(R Z5421 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1764 u100 100),(R Z6638 u108 108),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2852 117),Z7362,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4836,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1046 u53 53),Z5567,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),(R Z6859 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3104,(R Z7568 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u107 Z532 107),Z5006,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1220 84),Z5771,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6976,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3517,(R Z7742 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4291⟩⟩,⟨⟨⟨Z269,Z4749,Z269,Z269⟩,⟨(R Z885 u20 20),(R Z5459 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1828 36),Z6731,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7421 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),Z4881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5611,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,⟨(R u126 Z3305 126),Z7615,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z574,(R Z5041 u127 127),Z574,Z574⟩,⟨(R u121 Z1268 121),Z5823,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z7007 u116 116),Z2310,Z2310⟩,⟨Z3823,(R (R Z7768 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),Z5327,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6202,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,Z7176,Z2596,Z2596⟩,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z5338,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z6270,Z1639,Z1639⟩,⟨Z2613,Z7197,Z2613,Z2613⟩⟩,⟨⟨Z288,Z4771,Z288,Z288⟩,⟨(R u84 Z894 84),(R Z5468 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1833 36),(R Z6744 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7440 u108 108),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4887,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,Z5625,Z1105,Z1105⟩,⟨Z2070,Z6889,Z2070,Z2070⟩,⟨Z3322,Z7626,Z3322,Z3322⟩⟩,⟨⟨Z583,Z5048,Z583,Z583⟩,⟨(R Z1282 u91 91),(R Z5831 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2332,Z7021,Z2332,Z2332⟩,⟨Z3983,Z7777,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4543,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z783,Z5375,Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z6434 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z7260,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4796,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z932,(R Z5496 u91 91),Z932,Z932⟩,⟨(R u117 Z1914 117),(R Z6783 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),Z7460,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4942,Z470,Z470⟩,⟨(R u7 Z1148 7),(R Z5651 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6913 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7679,Z3388,Z3388⟩⟩,⟨⟨Z628,(R Z5212 u91 91),Z628,Z628⟩,⟨(R (R Z1363 u28 28) u155 155),Z5860,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2429,Z7059,Z2429,Z2429⟩,⟨Z4083,(R Z7806 u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z804,(R Z5402 u127 127),Z804,Z804⟩,⟨Z1744,(R Z6558 u28 28),Z1744,Z1744⟩,⟨(R u117 Z2764 117),Z7338,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4819,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1008 84),Z5532,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u110 110),(R Z6845 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3031 57),(R Z7520 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z489,Z4972,Z489,Z489⟩,⟨Z1202,(R Z5742 u127 127),Z1202,Z1202⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6942 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3471,(R (R Z7728 u108 108) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6002,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2488,Z7098,Z2488,Z2488⟩,⟨Z4227,(R (R Z7844 u108 108) u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4727 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z849 65),(R Z5428 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6686,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2863 117),(R Z7375 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4856,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,Z5575,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z6867 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R Z7590 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,Z5016,Z550,Z550⟩,⟨(R u84 Z1225 84),Z5777,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2253 36),(R Z6988 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3546,(R Z7749 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5310,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1566,Z6114,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7147,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z5345,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R Z6334 u108 108),Z1650,Z1650⟩,⟨Z2626,Z7203,Z2626,Z2626⟩⟩,⟨⟨Z292,Z4778,Z292,Z292⟩,⟨(R u84 Z901 84),(R Z5481 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1837 36),Z6753,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7445 u28 28),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z440,Z4892,Z440,Z440⟩,⟨(R (R Z1124 u94 94) u118 118),Z5630,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2077 u100 100),Z6893,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3352,(R Z7639 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z593,(R Z5056 u127 127),Z593,Z593⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5838,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7025 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z4023,(R Z7787 u108 108),Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4562,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,Z5380,Z790,Z790⟩,⟨(R u65 Z1701 65),(R Z6486 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z7285 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4800 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z943,(R Z5501 u91 91),Z943,Z943⟩,⟨Z1928,(R Z6789 u108 108),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z7469,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,Z4947,Z477,Z477⟩,⟨(R u71 Z1163 71),Z5711,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R (R Z7693 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z635,(R Z5220 u91 91),Z635,Z635⟩,⟨Z1432,(R Z5867 u127 127),Z1432,Z1432⟩,⟨(R u107 Z2438 107),Z7073,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z4103,Z7811,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,(R Z5407 u127 127),Z808,Z808⟩,⟨Z1757,(R Z6586 u108 108),Z1757,Z1757⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7348,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5541 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6849,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7534,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,Z4983,Z493,Z493⟩,⟨(R u84 Z1209 84),(R Z5752 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2226 107),(R Z6957 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3495,(R Z7734 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5276 u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z6026,Z1487,Z1487⟩,⟨(R (R Z2501 u108 108) u110 110),Z7109,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z4247,(R (R Z7851 u108 108) u116 116),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4738,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z5436 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1821 36),(R Z6710 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2884,(R Z7390 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨(R u117 Z1067 117),Z5584,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),(R Z6874 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7594 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z557,Z5029,Z557,Z557⟩,⟨Z1232,Z5786,Z1232,Z1232⟩,⟨(R u36 Z2257 36),(R (R Z6997 u28 28) u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3642,(R (R Z7755 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z713 7),(R Z5317 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6130 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7163 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4447,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,Z5350,Z768,Z768⟩,⟨(R Z1654 u94 94),Z6358,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2652,(R Z7217 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z296 u69 69),Z4785,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z905 84),(R Z5486 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1898,(R Z6760 u108 108),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4897 u127 127),Z453,Z453⟩,⟨Z1129,Z5636,Z1129,Z1129⟩,⟨(R Z2081 u100 100),(R Z6897 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3373,Z7652,Z3373,Z3373⟩⟩,⟨⟨(R Z598 u108 108),Z5200,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1322,Z5844,Z1322,Z1322⟩,⟨Z2401,Z7030,Z2401,Z2401⟩,⟨Z4042,(R Z7791 u108 108),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4583,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z796,Z5392,Z796,Z796⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,⟨(R u36 Z2674 36),Z7298,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4806 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z969 u91 91),(R (R Z5508 u91 91) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6814 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7481 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z481,(R Z4952 u91 91),Z481,Z481⟩,⟨(R u71 Z1171 71),(R Z5716 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z6927,Z2145,Z2145⟩,⟨Z3428,(R Z7703 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z644,Z5233,Z644,Z644⟩,⟨(R u84 Z1438 84),Z5958,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,(R Z7078 u108 108),Z2459,Z2459⟩,⟨Z4115,(R Z7825 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z5415,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z6614 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2842,(R Z7354 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4832,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5550 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7553 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z519 u43 43),Z4989,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1215 84),(R Z5767 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2234 107),Z6973,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3503,(R Z7738 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z679,Z5292,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z6054,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7129 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z4263⟩⟩,⟨⟨⟨Z247,Z4745,Z247,Z247⟩,⟨Z873,(R (R Z5442 u91 91) u127 127),Z873,Z873⟩,⟨(R u36 Z1825 36),Z6719,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7407 u108 108),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4867 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1079,Z5606,Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R (R Z6879 u108 108) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3302 126),Z7598,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5037,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u57 Z1244 57),Z5820,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z7003,Z2261,Z2261⟩,⟨Z3756,(R (R Z7763 u28 28) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),(R Z5324 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6154 u108 108),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7168 u108 108) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z5370,Z777,Z777⟩,⟨Z1659,(R Z6386 u108 108),Z1659,Z1659⟩,⟨Z2658,(R Z7252 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z4791,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z909,(R Z5491 u91 91),Z909,Z909⟩,⟨(R u117 Z1903 117),Z6771,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2949 121),Z7456,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,Z4935,Z462,Z462⟩,⟨(R u7 Z1139 7),(R Z5642 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6903,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,(R Z7658 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R Z1339 u94 94),(R Z5852 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2411,(R Z7043 u28 28),Z2411,Z2411⟩,⟨(R Z4063 u91 91),(R Z7799 u108 108),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z800,Z5397,Z800,Z800⟩,⟨(R u36 Z1724 36),(R Z6538 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2683 36),(R Z7322 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4811 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1001 84),Z5515,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,(R Z6841 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z485,(R Z4960 u91 91),Z485,Z485⟩,⟨Z1182,(R Z5737 u127 127),Z1182,Z1182⟩,⟨(R (R Z2160 u58 58) u170 170),Z6937,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3445,(R Z7716 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u69 69),Z5244,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7085 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4199,Z7831,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4699,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),(R Z5423 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z6646 u116 116),Z1765,Z1765⟩,⟨(R u117 Z2854 117),Z7365,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4837 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1047 u53 53),Z5569,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1997 7),Z6860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7578 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z540 u91 91),Z5010,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1221 84),Z5772,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6978 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3519,(R Z7743 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z699 u94 94),Z5300,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1554,(R Z6086 u108 108),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z7137,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4295⟩⟩,⟨⟨⟨Z270,(R Z4750 u127 127),Z270,Z270⟩,⟨(R Z887 u20 20),(R Z5462 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1829 36),Z6732,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2912,Z7422,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z418 65),(R Z4882 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5612,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2047 36),Z6885,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3306 126),Z7617,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z575,Z5042,Z575,Z575⟩,⟨(R u121 Z1270 121),Z5825,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7010,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3825,Z7769,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z733 71),Z5332,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6218 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7179,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4411,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z5339 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z6310 u28 28),Z1640,Z1640⟩,⟨Z2619,(R Z7198 u108 108),Z2619,Z2619⟩⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨Z895,(R Z5470 u91 91),Z895,Z895⟩,⟨(R u36 Z1834 36),(R Z6746 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7442 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4888 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,Z5626,Z1108,Z1108⟩,⟨Z2071,Z6890,Z2071,Z2071⟩,⟨Z3323,(R Z7630 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z584,Z5049,Z584,Z584⟩,⟨Z1288,Z5835,Z1288,Z1288⟩,⟨Z2334,Z7022,Z2334,Z2334⟩,⟨Z3997,(R Z7778 u108 108),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4547,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z785,Z5376,Z785,Z785⟩,⟨(R u65 Z1695 65),(R Z6442 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z7261 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4797,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z938 u20 20),(R Z5497 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u69 69),Z6784,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2956 121),Z7463,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4944,Z472,Z472⟩,⟨(R u7 Z1149 7),(R Z5652 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6919,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3412,(R Z7680 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z5214 u91 91),Z629,Z629⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5861 u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2431,Z7060,Z2431,Z2431⟩,⟨Z4091,(R Z7808 u108 108),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,Z5403,Z805,Z805⟩,⟨Z1746,(R (R Z6562 u28 28) u116 116),Z1746,Z1746⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7339 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4820,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1010 84),Z5535,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3033 57),(R Z7522 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,Z4977,Z490,Z490⟩,⟨(R Z1203 u20 20),Z5744,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6951,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3472,(R Z7729 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z657,Z5270,Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6010,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2489,Z7102,Z2489,Z2489⟩,⟨Z4231,(R Z7845 u108 108),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4731 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z851 65),(R Z5429 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z6690 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2864 117),Z7383,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4857,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u117 Z1056 117),(R Z5576 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R Z7591 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z551,Z5018,Z551,Z551⟩,⟨(R u84 Z1226 84),(R Z5778 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,(R Z6990 u116 116),Z2254,Z2254⟩,⟨Z3547,(R (R Z7750 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z705,(R Z5312 u127 127),Z705,Z705⟩,⟨Z1571,Z6118,Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R Z7150 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4431,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z5346,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,Z6338,Z1651,Z1651⟩,⟨Z2632,Z7204,Z2632,Z2632⟩⟩,⟨⟨Z293,Z4782,Z293,Z293⟩,⟨(R u84 Z902 84),(R Z5482 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1838 36),(R Z6754 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u57 Z2939 57),(R Z7446 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,(R Z4893 u127 127),Z446,Z446⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5631 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),Z6894,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,(R Z7641 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z594 u108 108),(R Z5193 u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5840,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7026,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z4031,Z7788,Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z791,(R Z5381 u127 127),Z791,Z791⟩,⟨(R u65 Z1703 65),Z6498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2669 36),(R (R Z7288 u108 108) u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4802 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z944 84),(R (R Z5502 u91 91) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,(R Z6791 u116 116),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7470 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,Z4949,Z478,Z478⟩,⟨(R u71 Z1165 71),Z5712,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6924,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R (R Z7695 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z637,(R (R Z5221 u91 91) u127 127),Z637,Z637⟩,⟨(R u84 Z1434 84),(R Z5868 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2440 107),Z7074,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z4111,(R (R Z7813 u108 108) u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨Z87,Z4667,Z87,Z87⟩,⟨Z809,Z5409,Z809,Z809⟩,⟨Z1758,(R Z6594 u116 116),Z1758,Z1758⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7349 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4828,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5544,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7535 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z514,Z4985,Z514,Z514⟩,⟨Z1210,Z5762,Z1210,Z1210⟩,⟨(R u107 Z2230 107),(R Z6961 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,(R Z7735 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5285,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z6038,Z1490,Z1490⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7118 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R Z4251 u127 127),(R Z7852 u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4741,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,(R Z5437 u91 91),Z859,Z859⟩,⟨(R u36 Z1822 36),Z6713,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2885,Z7391,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),(R Z5586 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z6875,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7595 u28 28) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z559,Z5033,Z559,Z559⟩,⟨Z1235,(R Z5787 u127 127),Z1235,Z1235⟩,⟨Z2258,(R (R Z6999 u28 28) u116 116),Z2258,Z2258⟩,⟨Z3644,(R (R Z7759 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),(R Z5319 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6134,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,Z7164,Z2560,Z2560⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R Z5351 u127 127),Z770,Z770⟩,⟨(R Z1655 u94 94),(R Z6362 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2655,Z7227,Z2655,Z2655⟩⟩,⟨⟨(R Z297 u69 69),Z4786,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z906 84),(R (R Z5487 u91 91) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R Z6762 u116 116),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7452 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,Z4901,Z456,Z456⟩,⟨(R u7 Z1132 7),(R Z5637 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z6898,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨Z599,Z5201,Z599,Z599⟩,⟨Z1328,Z5845,Z1328,Z1328⟩,⟨Z2403,(R Z7033 u108 108),Z2403,Z2403⟩,⟨Z4043,(R (R Z7792 u108 108) u116 116),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4587 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z797,Z5394,Z797,Z797⟩,⟨Z1717,(R Z6518 u108 108),Z1717,Z1717⟩,⟨Z2677,Z7299,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z4807 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z997 84),Z5511,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6835 u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7482,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z482,(R Z4953 u91 91),Z482,Z482⟩,⟨(R u71 Z1172 71),Z5730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z6929,Z2151,Z2151⟩,⟨Z3430,(R Z7708 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z646 u69 69),(R Z5234 u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1439,Z5962,Z1439,Z1439⟩,⟨Z2461,(R Z7080 u116 116),Z2461,Z2461⟩,⟨(R Z4119 u127 127),(R Z7827 u108 108),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4683,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R Z5416 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R Z6622 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2843,(R (R Z7358 u28 28) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4833,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6857,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7557 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4990 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1217,Z5768,Z1217,Z1217⟩,⟨(R u107 Z2235 107),Z6974,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3505,(R (R Z7739 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z680,Z5296,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z6058,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,(R Z7132 u28 28),Z2507,Z2507⟩,Z4285⟩⟩,⟨⟨⟨Z267,Z4746,Z267,Z267⟩,⟨Z882,(R Z5454 u91 91),Z882,Z882⟩,⟨(R u36 Z1826 36),Z6725,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7413 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R Z5607 u127 127),Z1082,Z1082⟩,⟨(R u36 Z2041 36),(R Z6881 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3303 126),(R Z7603 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5039,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u57 Z1245 57),Z5821,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z2262 36),Z7004,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3757,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z722 7),(R Z5325 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z6162 u116 116),Z1606,Z1606⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7172 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4467 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,Z5371,Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z6394 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R (R Z7253 u28 28) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z307 7),Z4792,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z910,(R Z5492 u91 91),Z910,Z910⟩,⟨(R u117 Z1905 117),Z6774,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2951 121),(R Z7457 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z466,(R Z4936 u127 127),Z466,Z466⟩,⟨(R u7 Z1141 7),Z5645,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6905,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3384,(R Z7671 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z624,(R Z5207 u127 127),Z624,Z624⟩,⟨(R Z1340 u94 94),Z5854,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2415,Z7048,Z2415,Z2415⟩,⟨Z4067,(R Z7801 u116 116),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4643,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z801,Z5398,Z801,Z801⟩,⟨(R u36 Z1726 36),(R Z6542 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u117 Z2757 117),Z7332,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4812 u91 91) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1002 84),Z5516,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R Z6842 u28 28),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7508 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,(R Z4964 u91 91),Z486,Z486⟩,⟨Z1184,Z5738,Z1184,Z1184⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6938,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R Z7719 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u69 69),Z5245,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1461,Z5986,Z1461,Z1461⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7086,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4203,(R Z7833 u108 108),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4703,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),(R Z5424 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z6666 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2855 117),(R Z7368 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4849,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1049 u53 53),Z5570,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),(R Z6861 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u108 108),(R Z7584 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z546,(R Z5011 u127 127),Z546,Z546⟩,⟨Z1222,(R Z5773 u127 127),Z1222,Z1222⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6980 u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3521,(R (R Z7744 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5301,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1555,Z6090,Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7140,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4303⟩⟩,⟨⟨⟨Z285,Z4768,Z285,Z285⟩,⟨Z889,(R Z5465 u91 91),Z889,Z889⟩,⟨(R u36 Z1830 36),Z6733,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2913,Z7425,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z421 65),Z4883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5614,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2058,Z6886,Z2058,Z2058⟩,⟨(R Z3315 u127 127),(R Z7623 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z577,Z5044,Z577,Z577⟩,⟨(R u121 Z1271 121),Z5826,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7012 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3854,Z7771,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z736 71),Z5333,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6226 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7188,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z5342,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z6318,Z1641,Z1641⟩,⟨Z2620,Z7199,Z2620,Z2620⟩⟩,⟨⟨Z290,Z4776,Z290,Z290⟩,⟨Z897,(R Z5471 u91 91),Z897,Z897⟩,⟨(R u36 Z1835 36),Z6749,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7443,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4889,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,Z5627,Z1114,Z1114⟩,⟨Z2072,(R Z6891 u28 28),Z2072,Z2072⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨Z586,(R Z5050 u127 127),Z586,Z586⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5836 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R Z7023 u108 108),Z2336,Z2336⟩,⟨Z3999,(R Z7780 u116 116),Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z35,(R Z4551 u127 127),Z35,Z35⟩,⟨Z787,Z5377,Z787,Z787⟩,⟨(R u65 Z1698 65),Z6450,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z7283 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4798 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z940 u20 20),(R (R Z5498 u91 91) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7464 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4945,Z473,Z473⟩,⟨(R u71 Z1158 71),Z5709,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6920,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3413,(R Z7687 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z631,(R Z5215 u91 91),Z631,Z631⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5862 u127 127),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u107 Z2432 107),Z7061,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z4095,Z7809,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4655,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,Z5405,Z806,Z806⟩,⟨Z1755,(R Z6566 u28 28),Z1755,Z1755⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7340,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1013 84),Z5539,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6847 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z7527 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,(R Z4978 u127 127),Z491,Z491⟩,⟨(R Z1205 u20 20),Z5745,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),Z6954,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,(R Z7732 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨Z1484,(R Z6014 u108 108),Z1484,Z1484⟩,⟨Z2490,Z7107,Z2490,Z2490⟩,⟨Z4235,(R Z7846 u116 116),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4735,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z853 65),(R Z5433 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),(R (R Z6694 u108 108) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2876 u127 127),(R Z7388 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4860,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u117 Z1058 117),Z5579,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2018 71),(R Z6870 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z7592 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z553,Z5019,Z553,Z553⟩,⟨(R u84 Z1227 84),Z5781,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2255,(R Z6992 u28 28),Z2255,Z2255⟩,⟨Z3550,(R (R Z7752 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z5313 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z6122,Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z7153,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,Z5347,Z754,Z754⟩,⟨Z1652,(R Z6342 u116 116),Z1652,Z1652⟩,⟨(R Z2635 u179 179),(R Z7205 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4783 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z903 84),(R Z5483 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7448 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,Z4895,Z450,Z450⟩,⟨(R (R Z1127 u94 94) u118 118),Z5632,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),Z6895,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3355,(R (R Z7648 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z595 u108 108),Z5195,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1316,Z5841,Z1316,Z1316⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7027 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z4039,(R Z7789 u116 116),Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4571,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z794,Z5390,Z794,Z794⟩,⟨(R u65 Z1704 65),Z6502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7292 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),(R Z4803 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z947 84),(R Z5506 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,(R Z6802 u108 108),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7479 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z479,Z4950,Z479,Z479⟩,⟨(R u71 Z1167 71),Z5714,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,⟨Z3425,(R Z7696 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z638,Z5222,Z638,Z638⟩,⟨(R u84 Z1435 84),(R Z5872 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2451 u127 127),Z7075,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4113,(R Z7815 u116 116),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,Z5410,Z810,Z810⟩,⟨(R Z1759 u100 100),Z6602,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z7350,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5545,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6852 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3079,(R Z7537 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z515 u43 43),Z4986,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1212,Z5765,Z1212,Z1212⟩,⟨(R u107 Z2232 107),Z6965,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3500,(R Z7736 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5290,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6042,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7123,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4743,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,(R Z5438 u91 91),Z864,Z864⟩,⟨(R u36 Z1823 36),Z6715,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2888,Z7396,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),Z4865,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5598,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z6876 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7596 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z561,Z5034,Z561,Z561⟩,⟨(R u57 Z1239 57),(R Z5788 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),Z7001,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3663,(R (R Z7761 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z5320 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z6138,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,(R Z7165 u116 116),Z2576,Z2576⟩,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z5366,Z771,Z771⟩,⟨(R Z1656 u94 94),Z6374,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2656,(R Z7244 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R Z298 u69 69),Z4788,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z907,(R Z5488 u91 91),Z907,Z907⟩,⟨(R u117 Z1900 117),Z6764,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2947 57),Z7453,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R Z4902 u127 127),Z459,Z459⟩,⟨(R u7 Z1135 7),Z5640,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,⟨Z3376,(R Z7656 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R Z1336 u94 94),Z5850,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2404,(R Z7036 u116 116),Z2404,Z2404⟩,⟨Z4055,(R Z7796 u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4623,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z798,Z5395,Z798,Z798⟩,⟨Z1718,(R Z6526 u116 116),Z1718,Z1718⟩,⟨(R u36 Z2678 36),Z7300,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4808 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z998 84),Z5513,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7484 u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z483,(R Z4956 u91 91),Z483,Z483⟩,⟨(R u71 Z1174 71),Z5732,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6930 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z7710 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z647 u69 69),Z5237,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1440 84),Z5970,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2463,Z7083,Z2463,Z2463⟩,⟨Z4191,(R (R Z7828 u108 108) u116 116),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4687,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R Z5417 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6634,Z1763,Z1763⟩,⟨(R Z2848 u53 53),(R (R Z7360 u28 28) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),Z4835,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1024,Z5566,Z1024,Z1024⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7559 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z526 107),Z5002,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1219 84),Z5769,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6975,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3506,(R Z7741 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z683,(R Z5297 u127 127),Z683,Z683⟩,⟨(R Z1499 u125 125),Z6074,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4287⟩⟩,⟨⟨⟨Z268,Z4748,Z268,Z268⟩,⟨Z884,(R Z5458 u91 91),Z884,Z884⟩,⟨(R u36 Z1827 36),(R Z6727 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7414,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z402 1),Z4877,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,⟨(R u36 Z2042 36),(R Z6883 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3304 126),Z7604,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z573,Z5040,Z573,Z573⟩,⟨(R u57 Z1248 57),(R Z5822 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z7005 u108 108),Z2295,Z2295⟩,⟨Z3821,(R (R Z7765 u28 28) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5326 u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z6194 u28 28),Z1614,Z1614⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7173,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,(R Z5372 u127 127),Z779,Z779⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4793,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z915,(R (R Z5493 u91 91) u127 127),Z915,Z915⟩,⟨(R u117 Z1909 117),(R Z6777 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2952 121),Z7458,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z467,(R Z4937 u91 91),Z467,Z467⟩,⟨(R u7 Z1143 7),(R Z5646 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R Z7674 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z5208 u91 91),Z625,Z625⟩,⟨Z1358,Z5855,Z1358,Z1358⟩,⟨(R Z2423 u43 43),(R Z7049 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z4071,Z7803,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4647 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z802,Z5400,Z802,Z802⟩,⟨Z1729,(R Z6550 u28 28),Z1729,Z1729⟩,⟨(R u117 Z2758 117),Z7334,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z334,Z4813,Z334,Z334⟩,⟨(R u84 Z1004 84),Z5518,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,(R Z6843 u28 28),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z7510 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z487,(R (R Z4965 u91 91) u127 127),Z487,Z487⟩,⟨Z1196,Z5740,Z1196,Z1196⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6939,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z7723 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z5246 u127 127),Z652,Z652⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5990 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7090,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4211,(R Z7835 u116 116),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z141,(R Z4707 u127 127),Z141,Z141⟩,⟨(R u65 Z845 65),(R Z5425 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),(R Z6674 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2857,Z7372,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),Z4852,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,(R Z5571 u127 127),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7588 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z547,Z5013,Z547,Z547⟩,⟨Z1223,Z5774,Z1223,Z1223⟩,⟨(R (R u107 Z2240 107) u108 108),Z6986,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3522,(R Z7745 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5302 u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1557,(R Z6094 u116 116),Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z7143 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4305⟩⟩,⟨⟨⟨Z286,(R Z4769 u91 91),Z286,Z286⟩,⟨(R u84 Z891 84),(R Z5466 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1831 36),(R Z6738 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2914,(R Z7430 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5615,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2059,Z6887,Z2059,Z2059⟩,⟨Z3317,Z7624,Z3317,Z3317⟩⟩,⟨⟨Z578,Z5045,Z578,Z578⟩,⟨(R u121 Z1279 121),(R Z5827 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7016,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3866,(R Z7772 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z739 71),Z5335,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6234,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2611 u118 118),(R Z7192 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4391⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36986 ok36986)
