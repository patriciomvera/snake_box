import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13298 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 12027736546106405347394) (lf 1148553160883421374) (lf 136354877866086)) (node (lf 117108525670533) (lf 14027448523) (lf 136355146301546) (lf 7010510435711887654948)) (node (lf 1368103) (lf 120410617757850) (lf 116560312827956) (lf 8781650082664010203198)) (node (lf 11879686289) (lf 131407411962059) (lf 8634112164368642523208) (lf 11879686289))) (node (node (lf 11074183301) (lf 57730333745223) (lf 3244331) (lf 9372063007504822370404)) (node (lf 981886983818403986) (lf 1080978823360118984) (lf 128653330300956) (lf 7305766428382346068006)) (node (lf 96218878664867) (lf 15772475619) (lf 8634103146174271488052) (lf 999917871512141912)) (node (lf 3557179428) (lf 132507192058063) (lf 136353133035596) (lf 3557179428))) (node (node (lf 918820095555379332) (lf 118761216090310) (lf 102266124582956) (lf 74773770567688)) (node (lf 6375596055) (lf 14698569875) (lf 8412670155297269645356) (lf 972881985465417790)) (node (lf 26391299309604) (lf 1876132) (lf 128655343566906) (lf 26391299309604)) (node (lf 32438948806682) (lf 16175194289) (lf 139652204838996) (lf 32438948806682))) (node (node (lf 11879587985) (lf 1053962173263995074) (lf 139651399532616) (lf 999900281742016524)) (node (lf 29140078338083) (lf 66526426865737) (lf 8855473077860397006892) (lf 999903577189679166)) (node (lf 12819243183) (lf 66527500755045) (lf 8486457146985404858440) (lf 12819243183)) (node (lf 507952) (lf 17114783975) (lf 128657491050586) (lf 507952)))) (node (node (node (lf 1335443) (lf 113263121064130) (lf 17047683312) (lf 139653681234026)) (node (lf 954848892909928580) (lf 13893198023) (lf 9150395794262824747036) (lf 855785095276511268)) (node (lf 11879637157) (lf 139652943790286) (lf 8855392017465150701620) (lf 108858631045188)) (node (lf 1080961229026328720) (lf 130857656139946) (lf 8855491107652069310536) (lf 1080961229026328720))) (node (node (lf 1155085) (lf 57729796874309) (lf 3293511) (lf 9372063008604333998182)) (node (lf 18143888236557) (lf 1080978823225868432) (lf 9150611967044938924060) (lf 792726999885283370)) (node (lf 129205167038635) (lf 15772442787) (lf 9150639001836842729524) (lf 129205167038635)) (node (lf 99517816152213) (lf 8855513644349823500462) (lf 8855473095452583051340) (lf 99517816152213))) (node (node (lf 1433745) (lf 1663051) (lf 139649520484396) (lf 7969930263337716285448)) (node (lf 1319068) (lf 48384216547348) (lf 9150539918246993887276) (lf 118759604551748)) (node (lf 97318390292621) (lf 61029808136231) (lf 9150611983537613340730) (lf 97318390292621)) (node (lf 104466155389082) (lf 811091) (lf 9371972926716181774420) (lf 104466155389082))) (node (node (lf 10403094675) (lf 44535388872717) (lf 131955623329876) (lf 7010456383720266088468)) (node (lf 10773132750418740527108) (lf 16644776148) (lf 9372062976718496792620) (lf 7969885257028256448574)) (node (lf 16040452267) (lf 66527500755017) (lf 119860189937736) (lf 16040452267)) (node (lf 13624729795) (lf 991336) (lf 8486529214475047567450) (lf 13624729795)))) (node (node (node (lf 1409392645) (lf 1646665) (lf 3178765) (lf 8634112179761805312100)) (node (lf 50031738724379) (lf 16040845519) (lf 9150503880653881835548) (lf 8191210142822503530532)) (node (lf 101166882275492) (lf 7181475939) (lf 9150566944242804670516) (lf 7969930297422576746566)) (node (lf 483379) (lf 69826572574827) (lf 116561923440716) (lf 483379))) (node (node (lf 95118293082253) (lf 57729259970569) (lf 3252619) (lf 891813890416492552)) (node (lf 86322065875085) (lf 5704933395) (lf 7822230229749414133804) (lf 855777394668585002)) (node (lf 1053937981860438178) (lf 57181383442500) (lf 7822338323837052616762) (lf 1053937981860438178)) (node (lf 101167217803412) (lf 62129856913489) (lf 9372062994310682837068) (lf 101167217803412))) (node (node (lf 2214731789) (lf 120410282221763) (lf 126456320278586) (lf 7010456379322219577356)) (node (lf 11208532131) (lf 118761551708308) (lf 126455380754476) (lf 108864000032838)) (node (lf 95119165653132) (lf 135805189808295) (lf 9150639005135377612858) (lf 95119165653132)) (node (lf 516155) (lf 2023651) (lf 9371981933915436531796) (lf 516155))) (node (node (lf 1220629) (lf 114912724082829) (lf 1917034) (lf 122058139484182)) (node (lf 12148121765) (lf 51683154083866) (lf 8412616116499787612212) (lf 909831585313407038)) (node (lf 8781505959783715651750) (lf 66528037642313) (lf 128656283091016) (lf 8781505959783715651750)) (node (lf 15235375299) (lf 136905708208312) (lf 9150639022727563657306) (lf 15235375299)))) (node (node (node (lf 10000343173) (lf 40136939708425) (lf 3178789) (lf 8855491123045232099428)) (node (lf 120409073885339) (lf 132505178579145) (lf 8634031075386093895708) (lf 972878685722574886)) (node (lf 101166882259080) (lf 15504023779) (lf 131953475846196) (lf 8191327260602071187536)) (node (lf 12550824099) (lf 69826438324327) (lf 9371900864724097204300) (lf 12550824099))) (node (node (lf 112710479093893) (lf 57730333745161) (lf 125354795368476) (lf 8191210127429340741640)) (node (lf 87971467526284) (lf 14698586323) (lf 109962706092076) (lf 8191291214212866113584)) (node (lf 26941055131685) (lf 1876194) (lf 8855392020763685584954) (lf 26941055131685)) (node (lf 16644513972) (lf 62129789796400) (lf 126458065109076) (lf 16644513972))) (node (node (lf 11879456909) (lf 129206509461699) (lf 139650460008506) (lf 765688909446594572)) (node (lf 11476983971) (lf 1777753) (lf 139649520484396) (lf 122058139566174)) (node (lf 7449468971) (lf 1108012517094375590) (lf 112163608428616) (lf 7449468971)) (node (lf 17047216314) (lf 1859763) (lf 9372026969911710318676) (lf 17047216314))) (node (node (lf 99516339626131) (lf 13960323212) (lf 128658162139236) (lf 999900282681540634)) (node (lf 15369412773) (lf 120410684874907) (lf 112162266251316) (lf 8191327250706466537534)) (node (lf 11216124826914795126800) (lf 60480320978986) (lf 8486529204579442917448) (lf 11216124826914795126800)) (node (lf 55531042054213) (lf 8523595838) (lf 136354743648356) (lf 55531042054213))))) (node (node (node (node (lf 1204357) (lf 113812943986883) (lf 2089209) (lf 139653412798566)) (node (lf 117110136348821) (lf 14027448519) (lf 139653681234026) (lf 765702103586127908)) (node (lf 1324114368627269666) (lf 1826911) (lf 8412670159695316156468) (lf 1071961172301643838)) (node (lf 16174686381) (lf 131407411765419) (lf 8855473093253559795784) (lf 16174686381))) (node (node (lf 13490004101) (lf 48933166964745) (lf 3178801) (lf 9150639029324633423974)) (node (lf 119859250946194) (lf 941365585509941392) (lf 131951865233436) (lf 7969849215037097885734)) (node (lf 102816082665643) (lf 15504007363) (lf 9150611980239078457396) (lf 102816082665643)) (node (lf 3557179412) (lf 132507192058031) (lf 139651667968076) (lf 3557179412))) (node (node (lf 918828891648401540) (lf 114362699792520) (lf 116559775957036) (lf 7674737322161552801800)) (node (lf 1318945) (lf 48933972369429) (lf 8486457131592242069548) (lf 999903583229689918)) (node (lf 26391299309580) (lf 61029942616135) (lf 131953878499386) (lf 26391299309580)) (node (lf 102816351084699) (lf 132507191877809) (lf 8486529211176512684116) (lf 102816351084699))) (node (node (lf 14027071633) (lf 1053962173398212802) (lf 116561923440716) (lf 855760899578249228)) (node (lf 29140078338053) (lf 136903762026697) (lf 9150620983040286703660) (lf 104460584517694)) (node (lf 16040468655) (lf 57731273498697) (lf 8634031099575349706824) (lf 16040468655)) (node (lf 507936) (lf 139654621749478) (lf 131956025983066) (lf 507936)))) (node (node (node (lf 1597587) (lf 126457260597442) (lf 3162371) (lf 136355548954736)) (node (lf 954862087049461892) (lf 14966972619) (lf 102265050841116) (lf 855774093717782564)) (node (lf 11208532105) (lf 17047478478) (lf 9150539922645040398388) (lf 972891874627551300)) (node (lf 1466419) (lf 129207784521898) (lf 9371999941716876279880) (lf 1466419))) (node (node (lf 42333143932933) (lf 44535120437257) (lf 3318163) (lf 9150666053121420951658)) (node (lf 15944730714125) (lf 1728595) (lf 9150620974244193681436) (lf 855777392252665898)) (node (lf 129205167055019) (lf 1876069) (lf 9150666023434607001652) (lf 129205167055019)) (node (lf 101167217918116) (lf 9372026984762365821102) (lf 9150621000632472748108) (lf 101167217918116))) (node (node (lf 1695889) (lf 58829979623499) (lf 1474612) (lf 936823496263729160)) (node (lf 1319056) (lf 46734747664404) (lf 9371900847131911159852) (lf 12348883012)) (node (lf 95119232770189) (lf 131407143526599) (lf 9371972912422530613306) (lf 95119232770189)) (node (lf 102816283967642) (lf 811059) (lf 8634112170965712289876) (lf 102816283967642))) (node (node (lf 12013707411) (lf 43985633099844) (lf 1785946) (lf 7010483405318030360596)) (node (lf 11611185315) (lf 16644776136) (lf 102266661453876) (lf 8191246185913173721150)) (node (lf 12819226791) (lf 66528037642341) (lf 8412697192288196706376) (lf 12819226791)) (node (lf 14161600707) (lf 991320) (lf 8855464095949909688410) (lf 14161600707)))) (node (node (node (lf 2483134469) (lf 44535120453701) (lf 3162383) (lf 8855473108646722584676)) (node (lf 10404224882845128286226) (lf 1712209) (lf 116558702215196) (lf 855774096133701668)) (node (lf 96768164659336) (lf 7181492323) (lf 125356405981236) (lf 936857581124190278)) (node (lf 12550840499) (lf 62129856929839) (lf 8412670172889455689804) (lf 12550840499))) (node (node (lf 112710479126669) (lf 57730333810761) (lf 3187075) (lf 936849886690279432)) (node (lf 87971467575444) (lf 745555) (lf 98967589650476) (lf 8781505956480817807402)) (node (lf 1053944578930204834) (lf 57181383442468) (lf 116560715481146) (lf 1053944578930204834)) (node (lf 4228177943) (lf 62129856913457) (lf 119860995244116) (lf 4228177943))) (node (node (lf 5435957261) (lf 129206375243971) (lf 128655343566906) (lf 7010483400919983849484)) (node (lf 11476967587) (lf 14295908500) (lf 128654404042796) (lf 1071965575314260038)) (node (lf 96768634421388) (lf 1108016365720846534) (lf 9150666026733141884986) (lf 96768634421388)) (node (lf 8523341883) (lf 2023635) (lf 8855491114249139077204) (lf 8523341883))) (node (node (lf 46732801122323) (lf 13960323274) (lf 1966192) (lf 104460584468502)) (node (lf 11611185285) (lf 51683154018330) (lf 8633977045384704884788) (lf 7969930293024530235454)) (node (lf 1450033) (lf 13282160193960349040712) (lf 131954818023496) (lf 1450033)) (node (lf 1017928978064261315) (lf 69826438225983) (lf 9372063002007264231514) (lf 1017928978064261315)))) (node (node (node (lf 11074084997) (lf 48933703852103) (lf 3227941) (lf 9150639028225121796196)) (node (lf 120409073868947) (lf 114912724066449) (lf 9371900838335818137628) (lf 999900283486847014)) (node (lf 1400875) (lf 15772459235) (lf 136351522422836) (lf 972891875701358672)) (node (lf 12550824083) (lf 132507192090855) (lf 125358016593996) (lf 12550824083))) (node (node (lf 112711552835717) (lf 119311039013063) (lf 128653330300956) (lf 891787497708224520)) (node (lf 4228128799) (lf 14295916739) (lf 112161729380396) (lf 999895881279586352)) (node (lf 26941055131661) (lf 15369781412) (lf 9150539925943575281722) (lf 26941055131661)) (node (lf 1531963) (lf 62129789599792) (lf 128657088397396) (lf 1531963))) (node (node (lf 14026940557) (lf 129207314768067) (lf 1638472) (lf 7010555458514021908492)) (node (lf 12013887651) (lf 5973385289) (lf 8486529189186280128556) (lf 891817184522174526)) (node (lf 7449468967) (lf 1108016365720617126) (lf 8633995070778330677320) (lf 7449468967)) (node (lf 17047216302) (lf 1728691) (lf 9372062998708729348180) (lf 17047216302))) (node (node (lf 117108525670547) (lf 7449731147) (lf 131956697071716) (lf 972878685319921696)) (node (lf 125905692565637) (lf 122060489244874) (lf 8412634130898297126964) (lf 972881980096708670)) (node (lf 11879702701) (lf 60480320782378) (lf 8855464086054305038408) (lf 11879702701)) (node (lf 55531042086981) (lf 17114783967) (lf 139653278580836) (lf 55531042086981))))) (node (node (node (node (lf 1335429) (lf 127007083520195) (lf 2089201) (lf 131957099724906)) (node (lf 117110136283269) (lf 14966989007) (lf 9150359765465805717532) (lf 7010555471708161441828)) (node (lf 15503581351) (lf 8523604059) (lf 8486457135990288580660) (lf 936857579513495620)) (node (lf 132503030833297) (lf 129207851638955) (lf 9150620998433449492552) (lf 132503030833297))) (node (node (lf 13490069641) (lf 57729259986953) (lf 3350935) (lf 9150666050922397696102)) (node (lf 1286173) (lf 1080978823360118928) (lf 139648446742556) (lf 8191210143922015158310)) (node (lf 129204361732267) (lf 15504007331) (lf 9150620987438333214772) (lf 129204361732267)) (node (lf 29140413874196) (lf 9372026984762366017742) (lf 8634103159368411021388) (lf 29140413874196))) (node (node (lf 918828892453707908) (lf 118760746303624) (lf 1409068) (lf 7969885227341442498568)) (node (lf 2214846493) (lf 48933972254741) (lf 8634031084182186917932) (lf 104465953521726)) (node (lf 24741830492172) (lf 61029942616103) (lf 8486529196882861523002) (lf 24741830492172)) (node (lf 104466155454634) (lf 16174948529) (lf 8634103163766457532500) (lf 104466155454634))) (node (node (lf 14027202705) (lf 1679437) (lf 1671244) (lf 8191210129628363997196)) (node (lf 55528894341157) (lf 136354006204616) (lf 9150638997438796218412) (lf 1071961172301348926)) (node (lf 11745452199) (lf 66528037642343) (lf 8855392028460266979400) (lf 11745452199)) (node (lf 393248) (lf 2039929) (lf 136354072559706) (lf 393248)))) (node (node (node (lf 1597603) (lf 126457663258823) (lf 3260675) (lf 139654083887216)) (node (lf 954862087519248516) (lf 16040714443) (lf 9371783744745506291740) (lf 7305766427282834440228)) (node (lf 11879637129) (lf 1859683) (lf 9371900851529957670964) (lf 114356189265988)) (node (lf 434227) (lf 1957999) (lf 9150666034429723279432) (lf 434227))) (node (node (lf 42334217805837) (lf 57730333745221) (lf 3342697) (lf 9372063010803357253738)) (node (lf 18143888187405) (lf 696403) (lf 9150638988642703196188) (lf 7969849217236121141290)) (node (lf 129205167022243) (lf 57731139264549) (lf 9372062981116543303732) (lf 129205167022243)) (node (lf 101167217918100) (lf 9372026984762097385646) (lf 9371981929517390020684) (lf 101167217918100))) (node (node (lf 1695919) (lf 113813212455107) (lf 109963645616186) (lf 972852293282758664)) (node (lf 2617548835) (lf 48384216432660) (lf 9150566939844758159404) (lf 936857586492899398)) (node (lf 96768634470564) (lf 135805726941383) (lf 9150620990736868098106) (lf 96768634470564)) (node (lf 855786745484361882) (lf 679987) (lf 8855473099850629562452) (lf 855786745484361882))) (node (node (lf 14161191059) (lf 43985633099788) (lf 1867876) (lf 101166075904022)) (node (lf 12148056227) (lf 136354006204616) (lf 7822320306140008218676) (lf 891817186803892286)) (node (lf 16040452263) (lf 62129454227529) (lf 125357748158536) (lf 16040452263)) (node (lf 15235342531) (lf 8121024600) (lf 9371972930014716657754) (lf 15235342531)))) (node (node (node (lf 4630618117) (lf 48933166964805) (lf 3293455) (lf 9150621013826612281444)) (node (lf 102814874558611) (lf 62127843418185) (lf 8412670146501176623132) (lf 8781505953182282924068)) (node (lf 101166211170440) (lf 7181459523) (lf 126455917625396) (lf 8191327255104513048646)) (node (lf 12148170915) (lf 69826572574823) (lf 8634031101774372962380) (lf 12148170915))) (node (node (lf 112711552868493) (lf 48933703852041) (lf 109961632350236) (lf 972878683709308936)) (node (lf 87971467575436) (lf 6107586627) (lf 8633886968994110799916) (lf 855785096081817648)) (node (lf 1053944579064422562) (lf 55531914428452) (lf 8412670162993851039802) (lf 1053944579064422562)) (node (lf 4161159206) (lf 62129856716849) (lf 8412697198885266473044) (lf 4161159206))) (node (node (lf 9731940489) (lf 129207314784459) (lf 131953878499386) (lf 7010501415318493364236)) (node (lf 12013838499) (lf 14497259668) (lf 131952938975276) (lf 114361558171728)) (node (lf 3288719403) (lf 1108016365720846502) (lf 9372062984415078187066) (lf 3288719403)) (node (lf 1040447) (lf 2023603) (lf 9150639019429028773972) (lf 1040447))) (node (node (lf 46732801187861) (lf 114362968260748) (lf 2031736) (lf 7010483408616565243930)) (node (lf 15369347237) (lf 50033282596890) (lf 9150485879449511854132) (lf 8191291221909447508030)) (node (lf 7583703085) (lf 61030076604459) (lf 136352864600136) (lf 7583703085)) (node (lf 46734412161093) (lf 8523726942) (lf 128658162139236) (lf 46734412161093)))) (node (node (node (lf 10000375941) (lf 57729796874311) (lf 3309863) (lf 9150666049822886068324)) (node (lf 102265051635858) (lf 132505178579089) (lf 125354795368476) (lf 1071957877524906022)) (node (lf 58827831877675) (lf 15369789635) (lf 139650057355316) (lf 999913473465630800)) (node (lf 1482805) (lf 132507192090831) (lf 126457528238156) (lf 1482805))) (node (node (lf 112711552966797) (lf 119310502125705) (lf 131951865233436) (lf 936823494653018120)) (node (lf 6375612447) (lf 14295916691) (lf 9150503889449974857772) (lf 8781650074967428808752)) (node (lf 24741897609229) (lf 15369781412) (lf 9371900854828492554298) (lf 24741897609229)) (node (lf 34088820293674) (lf 62129386946608) (lf 131955623329876) (lf 34088820293674))) (node (node (lf 11879456905) (lf 1053955576194228418) (lf 126457259802696) (lf 792710507210866700)) (node (lf 15235113123) (lf 8120901717) (lf 8855464070661142249516) (lf 936853181466968126)) (node (lf 11879702699) (lf 9076870067985174806694) (lf 116561655005256) (lf 11879702699)) (node (lf 139650796044462) (lf 135255098540210) (lf 125358956118106) (lf 139650796044462))) (node (node (lf 117110136283283) (lf 7449731143) (lf 128658296356966) (lf 999900283084193824)) (node (lf 125906229436549) (lf 122060489244826) (lf 8633995059783214399540) (lf 8781623061066245931070)) (node (lf 132503030849709) (lf 58830449360938) (lf 9150611991234194735176) (lf 132503030849709)) (node (lf 97926681115941660810297348) (lf 17114718399) (lf 128658296356966) (lf 97926681115941660810297348))))) (node (node (node (node (lf 1597573) (lf 127007486173379) (lf 2040049) (lf 136355146301546)) (node (lf 810733704834072708) (lf 16040730831) (lf 7822230220953321111580) (lf 792723701350400036)) (node (lf 126455515504802) (lf 17047478490) (lf 8634031088580233429044) (lf 972886377069330500)) (node (lf 16174686353) (lf 130857656139978) (lf 9371981927318366765128) (lf 16174686353))) (node (node (lf 109960827576452) (lf 48933703852101) (lf 3178821) (lf 9372026979807314968678)) (node (lf 18143888236565) (lf 1080978823360086160) (lf 8486529180390187106332) (lf 855775195645329446)) (node (lf 102815948431523) (lf 15772442819) (lf 8855491096656953032756) (lf 102815948431523)) (node (lf 3557064724) (lf 9372026984762366017710) (lf 8634112166567665778764) (lf 3557064724))) (node (node (lf 1216014783430770704) (lf 972891882211819656) (lf 136350985551916) (lf 891787499989942280)) (node (lf 2214830097) (lf 48384216547396) (lf 8855392013067104190508) (lf 1071961177267748926)) (node (lf 26391299260428) (lf 57731273252903) (lf 8855464078357723643962) (lf 26391299260428)) (node (lf 104466155454618) (lf 132507124760752) (lf 9150611997831264501844) (lf 104466155454618))) (node (node (lf 1812111379) (lf 44535388921925) (lf 1736788) (lf 855760901994168332)) (node (lf 55528357404677) (lf 14564360392) (lf 9150666019036560490540) (lf 7674737351848366751806)) (node (lf 12819226795) (lf 62129454243913) (lf 9371900862525073948744) (lf 12819226795)) (node (lf 1597507) (lf 8121024600) (lf 139652607492186) (lf 1597507)))) (node (node (node (lf 106663500726404) (lf 126457663250626) (lf 3318163) (lf 139654620758136)) (node (lf 1269787) (lf 16040714439) (lf 109961632350236) (lf 7969849213937586257956)) (node (lf 11879620745) (lf 6913040483) (lf 119858847760436) (lf 118754235842628)) (node (lf 3959857203) (lf 62129856929895) (lf 9372026963314640552008) (lf 3959857203))) (node (node (lf 9887797112474236461060) (lf 48933166948361) (lf 3285391) (lf 9372063014101892137072)) (node (lf 15944663597068) (lf 6107603027) (lf 9372062967922403770396) (lf 8191210146121038413866)) (node (lf 837765199746654370) (lf 57731139018789) (lf 9371846811632964010042) (lf 837765199746654370)) (node (lf 99517749035156) (lf 1974385) (lf 9150639015030982262860) (lf 99517749035156))) (node (node (lf 13825851536) (lf 120410416455883) (lf 1523770) (lf 7010429357724455305228)) (node (lf 2885984291) (lf 14497259730) (lf 125355869110316) (lf 972886383511928902)) (node (lf 96768634470540) (lf 131407143297191) (lf 9371981919621785370682) (lf 96768634470540)) (node (lf 1564735) (lf 6577340466) (lf 9150621005030519259220) (lf 1564735))) (node (node (lf 12013756563) (lf 42336164282380) (lf 1884262) (lf 118759604551702)) (node (lf 15369281699) (lf 51683154083914) (lf 109963242962996) (lf 7969903271426765963326)) (node (lf 16040583343) (lf 66527500738633) (lf 126457259802696) (lf 16040583343)) (node (lf 14161633475) (lf 16712130777) (lf 9150621008329054142554) (lf 14161633475)))) (node (node (node (lf 9463472261) (lf 57729259987013) (lf 3277083) (lf 9371981942711529554020)) (node (lf 120407060603027) (lf 132505178595533) (lf 8486457122796149047324) (lf 891813892429758502)) (node (lf 101166882275464) (lf 7181459491) (lf 128654940913716) (lf 972886378143219782)) (node (lf 12148170899) (lf 62129856897071) (lf 9150539935839179931724) (lf 12148170899))) (node (node (lf 95118293049477) (lf 57729796874249) (lf 1277980) (lf 7969849198544423469064)) (node (lf 86321998758028) (lf 6107586579) (lf 9371783753541599313964) (lf 972878686393663536)) (node (lf 1417261) (lf 57181383196708) (lf 8486457139288823463994) (lf 1417261)) (node (lf 16711622837) (lf 62129454063665) (lf 125358553464916) (lf 16711622837))) (node (node (lf 10805715085) (lf 120410416439491) (lf 136351925076026) (lf 738667311682322444)) (node (lf 15235063971) (lf 6375923735) (lf 136350985551916) (lf 118759604682840)) (node (lf 3288719399) (lf 1071983720075411622) (lf 8043699260418551283784) (lf 3288719399)) (node (lf 8523341883) (lf 1859795) (lf 9371999948313946046548) (lf 8523341883))) (node (node (lf 46732801122309) (lf 13758972044) (lf 2080894) (lf 972878684917268506)) (node (lf 12148056197) (lf 122610245001371) (lf 7822338320538517733428) (lf 936853183077679166)) (node (lf 7583703057) (lf 60480320979018) (lf 139651399532616) (lf 7583703057)) (node (lf 55530505183301) (lf 8523726910) (lf 131956697071716) (lf 55530505183301)))) (node (node (node (lf 11074117765) (lf 44535120453641) (lf 3326247) (lf 9372026978707803340900)) (node (lf 119857237680274) (lf 132505178546321) (lf 126454307012636) (lf 855775193229410342)) (node (lf 10994520702001000833058) (lf 15369789603) (lf 8486529193584326639668) (lf 8781650092559614853200)) (node (lf 29140480991253) (lf 132507192090799) (lf 128656551526476) (lf 29140480991253))) (node (node (lf 774704907479523460) (lf 119311039013001) (lf 139648446742556) (lf 972852292208853000)) (node (lf 6375596059) (lf 14698569923) (lf 116559775957036) (lf 936853188446388286)) (node (lf 26941055082509) (lf 15369781412) (lf 125356808634426) (lf 26941055082509)) (node (lf 34088820293658) (lf 16175194321) (lf 136353669906516) (lf 34088820293658))) (node (node (lf 14026940553) (lf 1053962173398221003) (lf 131954818023496) (lf 972878683977744396)) (node (lf 1351717) (lf 8120901705) (lf 9150611975841031946284) (lf 972881979022803006)) (node (lf 11879702695) (lf 62129454243941) (lf 8412670170690432434248) (lf 11879702695)) (node (lf 4228259873) (lf 16712130791) (lf 126458467762266) (lf 4228259873))) (node (node (lf 99516339626117) (lf 7449862223) (lf 131957099724906) (lf 828753601907441700)) (node (lf 8412526040113556504708) (lf 122060489179290) (lf 9150503893848021368884) (lf 999903577860980798)) (node (lf 16174686383) (lf 495454789460115498) (lf 9371972920119112007752) (lf 16174686383)) (node (lf 6912811079) (lf 17114587327) (lf 131956831289446) (lf 6912811079))))))
set_option maxRecDepth 524288 in
private def p13298 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49c091811b085214cc12782510492059c27587f882cf003c01d8167009d1fae3ad85b68a67100c12882490a6613ac3f7475f80ea1952299c00f01f61fb2214c24f0852013a275c0fb001d122e17e812705820f5c08d851704a209243ad800f0a2603ee07d833e885300d43fd41c1872a0fda0a5c08f023609240a5842903821fcc245875f06fa1fac29941c18492046c275851706fa0f2c0e047f38ebe1502214c24f04a21fcc21482788fe7093c08d82490fe61fdc3dc87fb0ff2059e2dd84a100ea059a3fdc29d04f1059e0b380df034d1fe63ad85f70ede17ea3fbc11b0feb09243f447f38236092420284030fd21fc63f687ef8eb60df42db849d0fd70f2c3f547ed8bea181c32dc65b0c091fae03a81a28f7b0ce4186837c86ff0e64189837e8853049c04d87b9001e019407d8152861303d41a0416581ea0cea06cc0d902ca04d217cc0030139059e0c0815282970be4047824f02360924014814b006a059c3dc87eb067e0f641e8830902d210043de84eb085214723f5c7e90f7b1ef4057848a8fd3144c3ad85168f7b1d7c299448b8ebe122a3dcc123009d194e281875b0a0d14b60b483aa8a5714b4295876f0a51194632986508f2b0a4c3ca4797844a1ee2111c2230f791d2e1b0879682c3014c3a5406182c201823f3c35f0f110d3e0b6834e8fcb064c0e2472d82ca1cb23ebc7d70fc2010a3f1c25f04ba00340f7876d02651f8600280070fbf04c4026825c8fbb0f2417a42ff81320bfa3edc0990fb30bf41ed81ca8faf01240258131001a09723eac31306f91f4e04c87ca8fa30f641ac47cf8326071a1d4c28d02d20e0c1d447c383f61e4a3ddc78906660c442d3437186da0d9c1b886148f2b087c3df45878b02161c1c7858a8b030e541c885808e6f1e5439b44258f2a192c212864c8f2b1f0c3dd45ab8b9e07ec2d5458586be0db41b585848afb15f43ca85788eab01543aa47cd899e07ec25f47cb85720bf21c2c325001d07760e581dc85530364154430981b60f741c2813485ef0a2c17b8308874f0c9c129838681a3034408343a5874a01341d341038692040a163c2af058d00be208802e83cb05d40f247bf8f7e08ac11887128f7308743dc47bf8f7e1c12393c11d0e4d1f261ca87c783aa0fda3e2c221045a18ea3dec7bd0e0e08e438447bd845e1ef2111c219044a088c38747c38446089410f871a8f83191c10a86408c8b191431f82170c991efe11b87088f7b08c438b47bb8f7608d411b87168f771c4411c87128f73085c31e435b86320cea1abc35b07a20d5a3dbc03d04f1055e06681568eef07541fc440f8eee06aa0abc157081d056e066810382b6040a3dac01700aa009a3d9c1f107b91ec6010833e87030a341c081f104b91ebe17182ce8f5b0f2c0d247ab86220cc23d4c1f706de0cc23d3c25504ed1e9618c83388f47065c03e81ae8f430e3c18983768f3f00f40a7478d81e206c2342c19103ae1e7233ac173028d19ae0eb878c8cd303e419d465b86d60fa232ac18d0345194e09e81390cb5194632a813b0d0902b61888332815702dc03881a2814f02b4053866b0156194a056c0ad0ce9193e15782c8815b19a40568650814f029c054864e8f3b04740de40db81b603741ee479b83320f7406e81ca8f330194152406180c2013a00dc01b004d1e5e1b7836b0b051e561b2836906c215ea3c9c31106691e460ba81e08f1f0084045434f869e041a0b3c167009d047e067813d023d1e3608e83910d651e2e18783ce8f130c3c1994787836e06b23c2c0f103551e0e034809c8f030e441fb477f82ce076a3bec2b9059d1dee01e81528ef3052c1a0405b80b6010a3bbc3d9067d1dd601e8099016d1dce1eb8338825304a40e5477185ba0b223b7c39106f51db604c82fc8ed70204169476985720bea0c2c17d03091d9e16c83ea828705d40a140af80ea02ba3b2c2dd07d51d8e07c81aa86370c6c19d476186d60f9a3afc18f03811d7606981308eb70c441be4759855e0bd213dc27b008d1d5e19083868eab005c020474980de064c04e40d587ba0354007831d01fd0ca61948748869b0a14185434b86960d341ee475382c206223a8c1ed03d60f723a7c2af05dd02361e1818880d70224046806b03551d361ce804e8e9709a40174735831e06f20dfc191037d10ce0b7804e87fb05bc1fe81da884306340d0441b81d2106c210443180c60a8a216c29504d5107615781f5058d080620e8200884b08d439a441b8862106a023c433008d102e219840a881b10942164001881a0002205c40b000108260f482088e930c9c0074747853209ca209c15d009d06160c2804e808f104c023440f881e040a215c36107d110a60c881d7037d108e02a842882f3108c0bc4429802e00fa20ec41d085610a2217c281009d105e2178416882b0c441bb440f883a011c20784148847011c211843308251d1614982728e8705cc0f04741838e07240cc81308553059409842a18542012c154473f83aa06d239ec1c70396034c39dc16702611ce614481e904c51cde39b8649043a191239bc7350c96088432147358466086c32340d7832606aa06ac0d501ae0f72104c28904111cce1ef83f08e6303e41a0472f84960bba396c0d9025d1cae12582f48e530aec15e800e877b05d41de4727832207440de472581b20594083414182ea0502391c2950b41) (q (ReplayFast.packedGroup 6 0xb742fc416787d617e2069c407049200ec08d86530752052c0b382810f72017c14f82e501a60b840c7836f044613ec0fa863e831f0ea416e83e682cf092408d84f1071a0dec28b414b83d20a2412e40f58502052a01bc09905fa1f6416081ef024e0974025800f006e129a079c0f5029903ae0e4808f05e5037600280dd0392025c1fe840503b605f41e340dd8076027c005873704c5025e13883c5029d00ee002824f0fb2026c1288185029a053c01d80eb001d024614082cf05760ae41314035800a00d40e184a3000a00d40e181a50a46028c048803d094d024600281d302ba0a6c01a81c30852148c06e850901b21ce408d824902ce13ac04b85cd01e61d6c1be8507062602420aec15d05d60a6a0b3c16706ae1d6c2c4416785b2059c03082ab07a60d740c741d3800a070c08d82490806101c3fc811b0806074a0d2c0490096069206ec0dd03e2003a0aec0350386142414c815c85370a6c0e1811b049210043fc81d383a6145a200c29b006a070c28480d90e72046c12482cf07a60f5c200835d039e149c07d873501e5149e2938516853700d40e18509059e0aec131829702b9070e01a80870852049c01e848b0f6e0a0413181f10e52048c29581c305360baa0e1c7af07de0a9c1ee8063038602d2295c40709e70a641754087806a021c09384290e520184005826305021de413c408788e2049c01a811b0492021c27982d907d614a61be83110bf1021e0438127006a10a43948123080601840cd81db038d13ce214848b8e520b3a214c00700760be6131828104f1059e245852a82bb09e40a483c682970a342784121800e00ec131829704f1021e093803501161ca401a808b010d025e2fa8607085617f2045c003013d00d615c8251049e0bf401a803d012e1dac045800e81a710a427940ab85b20b3a045c0d30242054c02780650f6d00d615c82fd006a0be4043c06100d20b4a01ac24f04a200d2030c08705a500d604d812705721ee4007803504f20b4c032814a800b01840b3803d0156148c05180b70f1e022c0a9800502ba04d2291c009001604d41f0c04d04c5063e2a085f50bfa063c3c543a98a4614a2055c16700c21f741d485eb0bda00f408d82490bd202ac2da43a98eca17a42f585ed007a046c12483a90ba202ae1be83cb0a0e023c05543a98e72046c1248403075217c43d0837d061a0f2c188861507c213ac2008101039e06d22f8c75b0c3917ae2f4865b0bd50a6e14d804e8bd717b42f585e10b760abc12482ef0c1117ae01e8249080617c42ea818d0bd6068a3eec06102ce046c12485e90fba1fd43b285b70fef046c3ad47f584921d6c3f9c4070bf116d63ad85b48fbb1f742dd47f1811e1d623eec7650edf101c30345238eb6148a1d4c03d051a0ea413183e10016001c0f781f10ede070c1ee476f811602da2f6c5e90fed17ae3ac8071011e02da2f4c7b708270a0420944a7819602d2048c091094d17463ad85eb0ede17b22e6c75b0bd60dec1be838f061a13ac2f44509851a05a40d245078fba0df2275c3e106b9128e1848135009a104e131837f83e20ce2184c0dd09d5069609a800d04c5059e209806106121fc40b3811b049206941bf84a30a0e1e942e845078a0e1e942e544a38baa1dbc2ed437f823609242e985d906fe1e942e641a58946104c03083090fe2059c3b281a48a0f0d941f444af85c215c20d2c11b0492141c284876f06fa12bc18683cb00ea0692284c75f0959141e124862b0c5e0dfc3d286248947018420983090fe2059c08d82490a0e104c18480610fe2092408d81670eca14aa0b3c1670e72046c12484a30b7a0dec1be838d071e0c343f985b88947059c39c811b04921424251837b06fa0e341c7830d0fe6127a284c2490236059c284807506fa0c341e581a5834a149606f833c8a13059c39c811b049214943b2850906f60df41c6838f061a1fcc282452586fa0dec1868313071a14943f9c3e106a5059e2dd84a102ce145a3f8c3090826046c12487f10fe9196e32d85f48613104c03083090fe51fee18c87748fe7100c08d82490ff216ec3f6c6090bc21fae15782ef860a0bba3f4c30f06be0cc23b8c7710ba51dd61ef83528ee30e542e5458387220e642c144138e6e104a3b0c3050eed1cde146829709e3060c1e344258e6e1092214c75b09e1104e030826303e20ce40308407023609243f484290eb6104c2db44298b7612840b3c5e102ce181a209c5dd093a17e40b3c2af085103ee3ad851280c3018407d40f38eb60dec2a3838f0a890186128803d00c203cc05b82fd0582059c0a980d30042003a0b3c15d026a001404540f3849e094404b803d01e6054c0c0841281e7034c079800e80c300f412782510132049c3ba80b505fa01b41ed81c7001e01840a5c02102a503ee0a5816701f517463b7837b0a670e3c2e845078a0e14343b7850881f70bf41eb82c104a2046c12485bb01f61faa0b3c14b0a66059a2c4c5890ede0dfc30945898eb6187c30b838f06f514ce17e82c107ae094408d82490a6603ec3f745338492094417e83d70582046c07d87e882cf052c17e81670a2e14cc2c440fb81f613ac00745898236074a2c0c5810b11074e293854103a61822299c5170556100c25084290c0d149e39a854089d7034c19d448b8a4e1d84290416785fa0b041eb8167091510a603a877082cf) (ReplayFast.packedGroup 6 0x52c20282490a26075421584150eb614541c6811b020200ec07a4005800a00ac2dd417383aa0782015c407005505661848130820306d4080835680571014015413782b20782015c02b0f4a04dc002824902e504de00285c0805b076c0e2402b800a00ac16282c30b7e04dc14c802d07d104de124873906ee04da1e6c04d049a003c0ed819b03890dde20a838d07d60fa416c802d078e0d5c0868246858b00142db42c38e72092412f8261009a0a340f885b70b7e04dc0ed835307aa067e3fb81c4826f10ac2dc4005880a001206ec1db038a0f541a9404183f607e42ad4005800a00ac12487ec800b101c015800500821ce41bf8263051a098414b813701ba09243f580c30bbd03761bf826304c20a5c026824901ba17cc3ac808f0799037639c83eb05b20b84120857680830014015804106fe0982020c0dd005617a2002c005005609241f38041055e1d941bb85f88083010426680af0bf101062ee831100820fac16183cf058a067c3c943e78a1e0abc289837786220df41e7811b03160dda1e6c1db0e8103d60c581c4800b00ac00280f504bd001606e80050797060c3cf43af8c1e030c30043a9813e072a1bdc3f303c10dde3f881ca86b70f541ec835285e71d6c08d826d813e09b214dc0c30a2909b60ed81c88057101401540d5871a0f1a063c339063216e204dc1a10796062c1be837702360e3401bc1c5078e073c3a1402b8056119a016c5b706de1572015c407006e00ac063825d0136035401684a504da0fac170848e84db092425680c30f4a12aa12ec09905fa0f5c1ed873d067d069619c83410132059e1ec873c81ab0a6419c83d904f20ce41a083d707a2007c06a40c78eca1dbc3b2802d006e09243f98167018d05e605784d6818f05e405780c682f3101c24441678fee1f6a069c059078d01060d381a3079a0b2c19783e8805b1d7c20387650a3500ae20280410fb600ac016849b090e12640a582490186125c069849506fe0974140828d026d034e12484990186125c0a58178805b00ac0a580370492034c2628595005a059c1bf825d0502101c2ea826f07d6063c1f4822d0ac5059e01b802b01a613142ca802d029609242e2826f04da07dc149856302ce063e1f582d90481034e015814b0492034c1bf825d05020a3409b85c102e7030c2dc40d3805600dc0694165803e0112069c2490296034c0b98249031e06940728415071a0a6c016826d02ca051a14dc4070b2d069620385c6831f101c2644173880e142a069c0d302e6063c0d2802d04de09b4149829b01ca10540a3838d02b10a6e1f583e905b208b4120855e834b02bc2c9418f818613042618179882a0e341ab8101031a1cfa0b9c5990996172401680e5082a09b40a3838d02cb0a4c0acc173078d034e25884f70a1a140c0168311082a0e341cc850504da1ea414984ed00eb0f1c1ab810d048500ae02087db005601d42038765095901d602087db0056052c03a837f04ba0a04146813704921294061849e80eb00dc02087db00561d94063824901a601d420384a881a7101c24840c7880e1212057c0e5084101d60fd875b04de04f43e1402b808200dc015807509a61f642cf808f005a02ba062c1ef0f6501d612484b5018e0312015c041029600dc01580d306fe01d412e415589d2030c271407585020a3409b807502aa00b4057808f0fb1055612485a30186167209bc35b023f0d5c08483c680eb092426c80c300ea069c26880fb81be0d6a069c02b008200dc06987d9011e02bc0168075034e03942cd40d3897601d40d187cd053500ae01b802b0966031e12484f9005a09b4149833906820e0406f8675078d030e189839906ed00ae12480fb0376144c27c81fb082a056413787c3005a00ac067841b023d010601b80c7008204dc06985bb023609243ad87d7092a1f8c04c80b5009a030c0f181cf0e81034e09b8037018e010408d816501a60aa408d814b049205520b2c249006e046c0638041026e194a069c4c50b2a034c2e241558eb61f541bd85c3071a0d5a09bc037018e01043eb82a90236052c1248407026e1d940aa84ad0b5e186c04c80b703f60bf403882ab059505563ad837d06f612a41868313071a026430a835d028b0f4c17e4137806e1d9420380c70082046c0a58249026e051427285af01a6186a0a2c11b0fe904de1d480c50eb60dec1be818f071a0c343ba40d381ca00b40a240c78012002c3ef40c5896a148427e81fb005a09ba020c7e106fe0c240074037880e00da01dc04103b500de20281650b7600ec01b8165092600ec0b280d30a0200dc1d7824901e603140c581a101be05340b981e103aa1702062c137038a073c0f081e30b821fbc2db83f9018a031c0aa841504fe05e20bec1730299059606980f302c90106024804d02fa09740a78007008103ce0c180f282cb034c01d8037049205942fa84a10b3e069428b429b879a0b2a0b2c7650bf216840fd826f0f26037c014815081a7034c203816502361e942dd82490faa16e20b2c1650eca181a138c1cf03c1074e08c875502a50596069811b04920df4186816481370b0404d82fc831f14843ea851e81a7046c12480d30b6e1d6c2dd4167880e1752069c40701a6046c01d80370492059c3ad818f05ba12b42d781a580ea07ec15682ca831f1d6c0c7807507d616bc0fd82cc831f0fac256416782ce))) (q (ReplayFast.packedGroup 6 0x44157818d0842149418683ce802301ec2df4001800201ec3b285b2800302440088765000100d618282f0800301ec10880a5065606ec25f85bb0b22092c0c681a30342038c070800107920ad415b837d081604f421381fd04dd000639783cf0e5602fc18a806700010046048801100f6035401a84ff09ea142c20e8510806b004403d80d507d5004604881bb014a004401a80730b4215d430381f5080a021a039c3eb05c212bc2ac85690972092c0c682af0eb2068c0d0872f079e019c03b80e1017e0c54000403580f600d2008c07b006a02940dd80970b4215d407585e50c0e02cc0c681f50e5e0f3c125826f01ba02fc18b8315002201cc000c093082e000204bc09707d60b8425785590ad2092c0c680c3034203ec2b740358b2216fc2ae85b30b76092c1f583e9045a00d2059c5a101d61794395860680af02cc05b8057008503be157872a812f15dc2f3809705c20b1a04bc5a303ea15da01cc0070072025a001c2f7000503ae2f282af0b7d037616585be81ab146c27782e10a01024601d809904ba03541ff81c707b60f640cd8301012200e43d880b681ab00ec12e830b050a093c139409581aa0b7404a40d58b7e0b7c2ae409585b615d201dc03b063a0ce201dc097007200ec04a40d38672031e18f831d0129026e1ac8353020a0eaa040c50f09f21cac28b407b86720f5c18f831d05a601ec040800e812b026c007809501e502ae16f845a810f021c2f2409b8332066c007409785f209da048c09904a20fec3cd800e81170c04145830a810f182c2d08575049610b203ac33d01be1cf40c581a080c30ce402cc167068100fe3b085e0806b08cc135400388e200d400182490b7a1e840634035800611c412487d300561e8439c8409005a180c18c83df0ff60d64146816d075500b60ea87808057178c3b0860c801305d41dd400581be051a001c0030ede00140158086800b000c002802b005a101c0558008805b101c15d8263052e181c39c83eb05be063c2b8402b880e000c00280d50c0d00261f586068007101c20280090a3600ac004800304c207c40f78007001a097c14682810e720014124802d007e122c169833900b2046c01a875b06fa0c4c30a4059830601340ed814f0162072201fc02b0006097c130800b009a0024124826d023614a4015800304be0984005804d03e207bc0028249067e037c16980710f5a03aa016c02b00060024130800d06fe097c026813103e20a341408739049200b42fc403580ea0baa016c0dd02aa039404d40038012146c2028003005a1edc00284f3012100b60018005001200ac124802d07b60aec131804d006a076c0cf403587b60aac00480350f4a17e201ac02b0012092401a80970396023c17a803e805b00b40bc85f8805b104c0698199005900fe2f780c30be500d631080c30c2900b604b82d304f202c40e54003800a00ac00182490eb6046c01a82bb057a00b41314037803a016401f40038056001400181c3006e00d616980710ca9000e004802b000617e2004c02b0012021a016c04d04d90026202802b00c200240068263009a00b409383cb04d900b60158061001a098c14b8005006a022c07a8249033214740068263051a013439c827901de0f4c1eb802d053503be0cc824905a602c407740f58076144a016c35d055200b2045c02b00c20034131804d001200d4124800305e6144a030c0050056022c0908061007a122c295827880c30014015808b02421ca40e183cd04c6002c030408b800a00ac04580d301fe03d43b3848a81ff0a0414c829d078a098c00380ff0372009c08c40f5807209e2079c1cb0e76071a069c41306fe025c13c826300720f32045c005006a00ac12480030a2610543ad838d0236034c1ed82bb036a1ca4131808b009a0772069c00501a61d9c0484035805600d4043c26103de03d40024035806a00140158249082a1d6c1c6811b01ea0f6c15d81c504c6073c14b8136806f0f6c15e83a8806b10140158087000a00d401b81c3079500de015800501e600dc12485dd02ba03d201bc413012e0dfc13180f5051a0f6c01b40f38bf61dcc07a4035893a000c01a80f2812f0dfc1f08158810f00ac12480a5010e0c4404b825f04c20134005840501d503be3fb81ca81d709b408d837c812f0014043802b080a0c44124837d082a046c1c680eb012e13c2075c0eb0201034e13c82d3003a034c01f40eb849210541c6831106fa046c052873907d60b6404880ef026e073c1f980ea836b0f6c15e809f0399040612484d907d6039416c8091013503be1f4836f020215a2043c02b0e72021c12f8261080a0294026800b04da0a040da811b04921ef2043c0a50e7200140778087012e03cc0dac3e907d60b640c282410ad90616119822d04421c120aec2ab05dd03be20280ee82030a6413c8423048503be052846d0007104c1bf827904c601340258159007e000c136402b820200ac12487a5080a0eba01dc31f01de0cea015c0050056040428d803b02b905f610483568077135c07282b90075057608085f88077069c03882d280570404015824f000a057404b8249007617e2080c00501ab0ae407a403b830a035420a402b880a00ac01d82490c1e17e43ad842103aa046c06f817d03c100ee01580050572195401d83ea81eb02ac1f5403b80e20b64168402b8a3600143e984050a3a) (q (ReplayFast.packedGroup 6 0x60c3928112833306643cb863b0452190a06ec0dd0c66089436641058092041401f429f8d0a151a14ec09306a90a6e0258188852f012402682a4849703f4125426584ca17720b0c2b902c10216042807d001d0a2e07b873d01d609b6034808883fb15d40fe83ea83af075c1fc8303037e023c3e5424f83a2093a06dc0db026505a62028168816f028c05b4083810603aa0b4c403025b09b42b6812d02d109b60fe83ed0ae9080608a811100ba009a0d7c163040100be017856a825b0dac2b9403d807a0542095c2ad0f1504a60fd87e880af0a44185401f8132007c3b6807f02590156136812b001d007e0d781930132015400f812900ad034e03f80d285130ab416441cb81f20c6a081c1030cdd02460c980908343020c16983db035904b61ed826d025a072a0b4c57506da182a093c1a10c96049c3894155870e0e2c0b4815483431e540d08646850b1c0c37883750d61067e10b819e84f71c3c38b82130e3509d638a8719043a1c82138c67d0cc202a433c426f840a0d6a136c2c1057e003a135c1d503a21232132c3050bf5098e07581d884c318a4317835f0c410976174824084ab019415341fd815615d20f2c1fd03c9093e0ea852e84970a1c153403b80761b5a110c6bf0d6a0ed436341b583aa06d210fc3d907aa0f6c06d80d902b20d52037c06f0141068610e81a082fb09440be41c380ca070a046c065011904c6146813081a3034408b420f86da0ef2100c16d022d05ae0b58725038907f60fe8625073218aa0fec391072a188a0f2c6290c5e0e3c31641c3850e070a0f0c25502c20b04044801d0f4d07761c5838702d20eb2001c00308cd05ae0b58106804319fc34481b30cd9007e010801f016d039e073860e807707741b8803b06de0da4309403b86e2187419583710075077e006812f026605a41d3413b873e1d3209cc13b0cba195c09c8658827f04fc38e83b30d7104fe1d883b50d75021e043847481670754059413b82761aa409e8686827704fc09d8682811b058c04641dd8afa1d2c2c2858c839b0e941d6828d071506be0c981ae83930e0c0ac41c782be041a0e1c3c3054d06ee0c8879c82f3060c0bc41b983a2153a0dac1d10a95069e0ea81d1096d0346068811881cb075407241a58b56185207fc05f01fd068e0e8853c8343087c1098640833f08a4388419b80e2015a0ccc2250f7d063e1ea87d08227044c3da815282fb002c15f809d813a0c020bcc0f1029905d6057847682cf075c1fb41618f060c0202ac25505fd005e00b805481e70c84079415d80d201b417e415b87361d5a0acc1690269055606d812e829f053c1a3868d065e1b6a0a7c681065e1a7a0a3c28903d2083a0a1c34502b6107c2068372828309541804137836e03e4207412b84b60bea091c12b02460002098c3830a59040e34c81b30d81033613e80cd0205049e10c870c824300f413b4103869208040814101830603c408c40ff8032009a07ec04900960eaa07dc2230c89015602a804281eb0aec16940f387360e22077c72d02f902d605180b4802b00540b040eb832606b2073c3050bc9038607084e881cb07442aa40e384a209ca070c62d023a155206ec21d046e18c206ac38b073e04ba069c079001d031e0ca8197001d02fe2a883990a9902ee36086b703be19ea059c1d108b102be182846a812f0f6c167407b8092076a01fc1170036044201dc3630c4900be0fd81f90aad00461af838f00750006008800108d900462228011005e00fc03d83ea81270c8c1c24011802205e401740918132071a043c2dd08cd00be017803f08960b64040c08305a900be1f5802e80f70b6407281a700e20b52030c72905a5016607680f7001d00ee05683b9027200ea028c187053e0f1a01fc4670eca00be0088474805707ec0fc85588023004400084070bee17d42018029805a17ea008c01109a600a40578516805300440148403007e1822008c0110806101c028807b005a02bc28e401183260164030802f0806101c015802d00221702017c407080600bc028c4d9005a1352017c0610806101c04387e50236099418880a501020df401d802b03ca0e4c0a081430176039c028827b005d021e20381cf01031e44015407b815e146203bc1b707e10186201807707b6018203bc09901161db2030c09900090166041878680770c441bc402983260264014403983f61eaa014c73d036e035a001c2db08b5000601480610002100c04c825d000a0f6c045400180060f94000401189b218240ba8039011e09c43e740038006004428780590bc9004601d800100f6000c02c8501055e004202cc19300b101d6145825e80b306dc3b140358502097a000c0010053064c069807f01fa06ba001c19d000500160e5877f038d000e03084030006016403a40038132023c03d8003000a00a401c803508d500e62d180ef0bcd00a62d9859105661caa002c5bb0bc200d4304400380c2101c001802900ee00b404c8039011e13642f38175018e1d64124800506ea14940a040778132023c2f1860d006b0abc01a4029880e026401c808f0bc2134c3048605055e031c0ba82f505e209241bd800587760a4c13a833b00520012001c061080e01ec25f85bb0b7a1704001817507221d141dd407380960c2a033c39107e901860d280018002146c000807b0eca1402008c081011e0182000c0010bca) (ReplayFast.packedGroup 6 0x794363400f801e1e141ea8193006e027c1738037801e1e343c28195010a03c40c9806903b2116c01b80dd03d20584183817501661bd4370822b0c7100de3c280f107b601a408083d900d60462007c00f006e01b40c9828a80db00dc007806d00f9027e1f8809e80fb01f4203809f812a076436081d508ed01f60ec80af016601f439983a500061bf423b8471072211ca03ec44708ae06ec240406d85ce00de0578037080e11d2030c05f003100de00780370326035c07581c501da01f4042804d013e1df403080c507de1022030c30b0ed100de01b80ed01ee1ca4167806d0032034c01b80ed01ee0b6c007805f02161ca407c806101fa012c06f81a9014202a4039820d011607640778291049d028600581d9018a0a740b0830b014203be36282370d850286050824e80db00dc03680db81da03dc245406d806e03b407b82db01ea01b41f7805481530f7c175406d806e06a407c80ed01ee116c16d872901be076403680a10ea2031406e8161069a05d431c86e104321baa050c1b5037202ac3c4406d85ba0f7202ac0af08e900de0d5800f006e00641a083db07aa036c07e805480bb194435740558f6a1d240ec805d00be0f6c039808b00aa088416986c280ab032413582ff05a609c201bc1ab032a1e8c02c81b108b6015401b811880ab06c40d5811907b60f6403580dd00aa0834026829a80d70a8416a823104a901560ec80dd03d2081c0b08277061602cc0ba8294801f003c3c280f10f1a064c034810100aa01ac003801d02a2054c092818105ce01b40fe873302cd01b605981d900da082c06e800306120784150406d8e66070c04a82230c6d01a600c87b500ba054a007c1f701ee003c02281ad00aa0224036806902820b9c00281d90006083a022c193018e077c153400f8152101c054805503ee03e407b80ed054203bc3998045018e003c10581ad00d2001400181d9014203fe12786c081431ccc07c8425003201cc13a827b07e2051411b4045808a002c04481ad01d60f6c14180a081df015417340ab83720d8c0da40a983ee03dc02280ed00aa0324176809501560824063800f035a01a4077865f0cf619dc054848e81df025417680c9000a0764077820b025a03fc16540ef81e6056c1cd80ee8413002c193808901d6098c06a825b041d04b6104810f017502ae0fb80f9025a03240fb805505420bb41048019021e01ec05542b381d6098c0598304852306e40da83630581035606a838680ab07dc07680f705b60acc0c9800b064e0c5412d805506160a441c343158016027a14ac2950de902ae05582eb01750ace07a82b3062702cc188c17505c30fe423b420f81660c2204fc09f0009028605981d90192028422280a7086a10f421c8295041d07de170831b0362035c0ec82e7000602cc36f846d061207840fb845a86130c1c0ba86f8860b0a840fe82ed012a0a5437942ff836a093c0d3836d02710b860d581b101ae065404282b303b202cc18381750d850ace12d8160854f0f6411c80c682fb05f400740ad815a0cdc3dd878903f6172a14fc2b306ca0dac30b4237846e0b4a141c25b0139093631685b10bb61f0c310423984a60e2a112c5b70bba09943a74129844a17042d181290c0508960e085df0b7208943a7408b81160bf2119c3d3040a045c0f98241004a08ca08bc11706a2091211bc23506be099211ac2250c0508ce12982a4846309340f941cd825e07320a3c14704b20a941204035828e00d2013c20505fd006e273862b0aa61a1431740198036009c00c81b0805700ac2ae422d845a1372117c53f0bea133c33585fa83eb17140fa85a4845b187c14f861884471bcc11586de841308241188239045a08cc31e40fb81f6088c3e282e0841308c4104822f044e192a104c641046a1c32019c2a104120a0c13b8033054d08c611b8231045208ac32642318c9208c438d42c7878a046214ac473052a11920ccc199058d0b6e06382da815702ac23a42ff821a063a17cc3d303e5070e0e1842f0ead0bde17b8345068e1b4a17bc69706861a720b3c45f08ba11841ca816685eb1c8c3054167889a059c23041cd839a0e22179c329071108de387870b046e18fa0d9c6c30ce206cc34d42f180d606c2033c43f00ce10f216ac28304a906662c382d4824f066409342ef86ce0db426d86170d0a1512170c2230f810b7e1ec81f285bb0f64191832505b702140d642cb85961b2216ac5830b1d047608e84c885a7183418285e285a3172c0e085d6859718d410c86ce81bb037416042c78b02162a069c74901a500a6014847a858b130c393853682d305a42b342c382d215fa160c6cb0da2084c36a42bd83e60f4c1ac41f783f207dc231413582a604d40a8403d807a1dec09ac17b02690aee0fc81f70a61068e0ea81a285731354302860d0d0a150a02cc08500b206c2145c28b01ad0abe126809a806b00d412040af87d202bc15c82ae805300a423c42b98f4a02bc1b2846e856f175c29e872709950ad62e985d9098e1a1429c42b38c3e0d8431340af815e11ca157c36b08d90ab614383aa837307540dc42a98a6a171439384c0844b0c142ef40e3853209cc07187390485034e3c181ac80ff01fc07b80ed01a501fe0d581b100fe031a069c0d3018e06b2057c40507ca0fac16c808708ee1ddc3be80ae838b076c0c980d70eba0712089c17901e2)))) (q (q (ReplayFast.packedGroup 6 0x1c00581d9014a0b6411f804701e20bcc3928111029202cc00a82370dea1c0434886a5076201140a14047860e07640528017016e01c405c8015046e1bac37a86e10e0219941a183b104d216a200ac3070e061bb437b86e30cce1bfc339827d00a6005411a82d3018210441cb8046805f0034121806701e2015a001c0050342000c150801d064e00c43ba80050342096c030802f01e201a2017c2a10396002c0ec801700b2018c0178071016d018e031809f0db608a437340638dda028437b406183960684003800b001a049c03380f1005e028c0cd402f805e023a018c259000a00dc01880630481015e193800d052e073201bc1a1004f0b94040401d800a009c02d801d00fe018404683a5040a092c139401d800a01fc002802700b600340f6834f003a01bc203800d02b205e405781eb03b2039402b803680df03540788183022100760138005051e007403783a5075608140b1810480df07b402d828f00de0a3c106806b834200ee1738732803b001401381a103d6016c0ec803b015e0e94072820500ae007201dc1cb004e07b401d8205011100ee0028027034200341a781eb000e0bb404a820100760acc0d4834a80b707a403f4027804e016c035808d877e09ca014c5490c4200a426f406b800a009c02d840900c20e941ef83a504e601fc143832301350186090807f064e077c11c405b804e016c2038005004e02bc0d080e500b6018414c825c80c30764176809503fa1b7c3748213042e0efc37b405b800a01fc1298251074a10241ef806a804f016c203802680af015c17d4027804e001405a808d035606b407680f700f2024c03083d30f0a025c1ac83a503ba01340e640978e5a05b4085838b055a090a049c093012d02d602d8027000a01fc0058007016a1ccc1f8809705f1012e024804b075902d60d082e6812f0ca41d24081854202d202dc05b000a00c40138081012e042c0438731010201fc0ec80c9015e039437486df0df61a8c1a381a481970c9c06a40c986460af204bc1ab011b0f6c1ec806183e601fa02dc0050062023402d83bf048d016e040809500b603ec0308096811b00c4064808d04810326002803101020254150809700b50236143806280bf06bc1d6829b01a100c600281a105d1009e01380f1000a01fc00681c9051a05440a6803102f6013a013c00500fe0684146838103b2009c0d580f9018a032402f84070e660eb414b816d0482000c081405f81be0e341f180b500be02341cd8233054103261f782e881730a240d140b58482025c0fe405f815e093407283f6804f0a34013805f04820efc031c2a5004a091202fc005004e0684146800300b6025c151805f01f5016e0ec80fe804f009c146830a804f001403f81a1000e0a34013805b011a0b9c174823f080e046415281a900c602e2013c00500fe0684005828d07020b9c17484070262090c0128017004e0e9412d805d819602d2013c00500fe090c00b83d503b2063c04d80270216096c059817500ba1112063c1d90272069c33986ed05ae1bfa04ec5d90a66175a04bc09d030a025c386821b0e1102a62bc857b0f920b0a04ec09d04f500be19382c9059a193c15581f304b600ba053c39b0746071204ec19f0e1608743834097844e0854389408f8ac215943e4816880cb01940c4408983d2080c0ee408583d20d6a037c20503b900761728095060e039c37c4013815e03940ec819d03561a2c0c5832d002604f4067801d01d210641e782b1081501b616885d2807302bc0f280e507ee18b42ed800f007216c2035c3230e720aba033c119038e045202cc06b049d0116183832f046e1b8201bc0e7060e1abc1fc80e08047152430d8191004500a6342861a804715243ce84de803b01b42644011815e0e9401b400f853e0982002c059001e03dc002801d001e03dc0788023035a101c02280f901e203b40cb83d907aa0f6c0ec80b301ee0324189817d013a031c0b2814b04ae026c0148067011e06fc22a845308820044228406785fa029c1818067087501161ec83d507b6076405980c902aa031c022825b02ca01bc053843680e7113c03984450d0a11f43e4847e80e7112439384828047003c07b8059011202cc188815d06060b8200ec00f01ee0164002807300b202cc0ec8084801f016400781b10356035c178818b003a008c0a8811b016606f4227407380b20ba2011c3d90cd2035c0ec83d5004601dc05980870d1e1b7c37d832f08d9008e0118119022a057c06b83d90cd207641ed82e9080e06243a48073011602cc0ba846d0dc21a4419786fe810b021c360405980b2036c00782e305b20fac23a40598356025c0d5819507b2035c0d8800f05c619a402c8409030605e408881d3010a0364129874680b3003c02c823f058e046403280a880b3035c0d8800f05c606ac0ca83d907b60164211823d01a609e406e872d021a0f1c1c6816d020e03cc1d080af010a07cc124825f0bf2105431681d70aa103760d580d7031e04441e081d9015e039436282f70c01034e00782e3081101660d8800f0356065402c8049010a090c08a8205020d016600781ab032a1e8c0548243022a04640bf8107040a0162054c1150232057c0c440a184261b8a04fc21d042e1b72002c19301d609b4002407d8dde1ab41ba86fc80db17543ce853a80d706d40dc80ab061e0cc40e882ba806f) (q (ReplayFast.packedGroup 5 0x1dd402d803304e5000e006801d03b20014001805b03da005c01083870166003c07880230021003e006800303da19a4002801d00b60e1c0ec8133009e000c0f68669001a005c0108005003a016c1c380b3034202bc01580150046037c007802d03f60ae41af85a70f0216b2016c06d056a00b415b4023804606aa015c0af0342016c0ec86e30de21c0c0f2802b00ee0f540d580df015900ae11e823b00ce1bdc06f82670f75008e1ea8067047a01da010c017000607b433480050342016c006801d0042016401180f10061008e0ec813300460664372802b0151008e0118035045a0d9c1778610806b0db41b185fe80471b8c381828503ea01043b8809c8043000c0f6800500b600741c34017800600140d081d9040a0a84057801b03fa0254172801680370814035401781ca0bd4379400f866a1e4c18785fc800700140d0800f0006007400b81ab01f2009c00d8021004601da010c005001e005c0d580210f0a007401380370216000c0d080f9035a01c406f800d0266076416c80b9006a07cc1868047009f08bc1164047866607643638047068a0d0c350404785120b14036403784860a5c03280d0806b0aac16485b905521f9c15a402786460be41a94021801e000c00e80050342005c0d580f90042006c17383f100470f4c1e881f280430c8c3ba8026803702bc0f280e5001a076400b86e50f0a0694099801b0d660704070401787b60b7a007c0050006003400e81d903e207bc00781370eea008c01b80250042005c078878d016600d409a80b101150116372832f0d2900e638186ed0d260334353403580ea03ba010c0350482095c1524017803a07c40078775004600dc09b8003001a04cc0058025000a06840ec82d9047e011c12b80170216043c0b8804e802f07640078137001a000c0998005034200740f8877500460b640058037047e011c1f780c5031600e412b8017036201c402280210dca1b6c33186dd0dc61aac34583b1068604f4270404585120aa2010c017001a04cc0ec80210616031c197868880430434362832f004100e60da81a3025606e201bc24305021e6414b80d0804700740f8800f0eea04dc00281a10006008a018c06900cd008e150824903b2008c03181b5034606e405581f903fe1c22011c24f03b2066404780a9082a1b940fd855a801f00140d081f10492000c057801d03b2039401b8669005e079401186e50e0603c40d2800f0d2a030c197861a805f06840f8835704de0d4c0d582e90216042408b4023815e005607280390045000e00e8327070e0c9c00e80310eea000c0178025028e001400e832700621dd4001802f04b60c1c10881cb0342) (ReplayFast.packedGroup 4 0x140c9878500021024053839f027600940c380d0800f001400181930f0a020c00384070076012c00c805e801705bc0ed4007800600140c98785000210241ce80a7000e01ec21940078006035c076819302d60014041809505da040a001c00500fe007400280030022002c00380f1030605e406c8110800f000c3988407000a00740018011001602bc0d0802903b2003c0068133002a014410881e7000e004c14c80e3078e09cc087810d03d200e4022814f0046005a009c1d90052010c01380170042008c187802b03f60cc435583350cc6037c009402b897a1c9c2d740278d660fdc0704015815e0684102802f010e0ba4013400f800602bc20380e480170144003800b001a0e9c193838705e6096c007878501e2060c092826f020e0442008c003003a001400880150f0a05e410f8112802b0014001801d00220052013c07d090100560068133015e07640d08731080e07f40728029012a0b9436f80150d5900461938011070e1e1404281128047138c31186850c5100862ea85cf0732176a00ac1f90029005e05f85548023001c005800d074e032c179825b025e0124007c04300b9000e00e8003074e00140068011001e01ca00ac5d5023a14ea008c0f10079003e00e80050646003c10280270eea00ba007c01d0006001405784750646))) (q (q (ReplayFast.packedGroup 3 0x1ccc2044009800600140c98785000201fc003832701ae03e404182e90016003c004830b003e0e9c004830b00f60a943a981cf0026092400880150db2183409f86bd076e1c7a00ac2d302520892009c327070d00461fc82d3038208d2007c00301ae03b40c9800500fe1e140008327000e020c174800b02d60244006c30702ea06ca005c01b0ee9002602681da800f003420380050006064c06b80f901da037c003816b00160244183800b03660b4c11a87e704c9001e003800d071a0014001807f03261e14000832701d601c406b808307be081439983dd06b20b64155810b04860a4c16484690012110a006c0070006) (ReplayFast.packedGroup 2 0x600280030326020c06b80eb00fe1e1407b807900020c9c00383a700120bcc1c3812304b20314005840707c5002e0f48775023e0d5c1748087005e10c408481db01750026002800300fe064c3c28001000e0e9c06b80ed0012002c0b5800d00f61d4c01f8147002500360068099057e096c180400b8012)) (q (ReplayFast.packedGroup 1 0x4002844a8007000c23b4007880e0152002c7c903aa05cc0f18177031a1f1c3bb84210e7e09fc05e815680030004001c40300a9000600081b700a9) (ReplayFast.packedGroup 0 0x1800708e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13298 : (runProg 5 (evenMask 217) (s13298,get4 s13298 0) p13298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h84 h91 h96 h98 h107 h112 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4021 u12 12) u48 48) u76 76) u112 112)
  have u67 := (R (R (R (R Z4022 u12 12) u48 48) u76 76) u112 112)
  have u5 := (R (R (R (R Z4023 u12 12) u48 48) u76 76) u112 112)
  have u69 := (R (R (R (R Z4024 u12 12) u48 48) u76 76) u112 112)
  have u27 := (R (R (R (R (R Z4806 u12 12) u48 48) u76 76) u91 91) u112 112)
  have u32 := (R (R (R (R (R Z4831 u12 12) u48 48) u76 76) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z4869 u12 12) u48 48) u76 76) u107 107) u112 112)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s13298 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1788 u3 3),(R Z3263 u125 125),(R (R Z5845 u48 48) u112 112)⟩,⟨Z484,(R u71 Z2007 71),(R (R Z4899 u12 12) u76 76),Z7492⟩,⟨Z917,(R (R Z2346 u110 110) u125 125),(R (R Z5375 u48 48) u112 112),Z7795⟩,⟨(R u84 Z1220 84),Z2757,Z5698,(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1826,Z3521,Z5862⟩,⟨(R Z650 u69 69),(R Z2077 u112 112),(R (R Z5038 u48 48) u112 112),Z7598⟩,⟨Z1050,(R u121 Z2544 121),Z5404,(R Z7849 u116 116)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2857,(R (R Z5736 u48 48) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1865 u98 98) u116 116),(R (R Z4770 u12 12) u76 76),(R (R Z6861 u98 98) u116 116)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),Z5271,(R Z7737 u28 28)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R Z5568 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R u128 Z2913 128),(R (R Z5773 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1922 u69 69),(R (R Z4848 u12 12) u76 76),(R Z6998 u28 28)⟩,⟨Z869,Z2256,Z5304,(R Z7773 u98 98)⟩,⟨(R u71 Z1163 71),Z2668,Z5667,(R u71 Z1163 71)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z3055 121),(R (R Z5819 u48 48) u112 112),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1813 u67 67) u107 107),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R (R Z5849 u48 48) u112 112)⟩,⟨(R Z488 u76 76),(R u71 Z2016 71),Z4950,(R Z7522 u28 28)⟩,⟨(R u84 Z997 84),(R (R Z2451 u79 79) u112 112),Z5379,(R (R Z7801 u98 98) u116 116)⟩,⟨(R Z1232 u96 96),(R (R Z2767 u118 118) u125 125),Z5702,(R Z1232 u96 96)⟩⟩,⟨⟨Z247,Z1830,Z3649,Z5868⟩,⟨Z654,(R Z2082 u112 112),Z5045,(R Z7641 u116 116)⟩,⟨Z1058,(R u121 Z2551 121),Z5413,Z1058⟩,⟨Z1322,Z2874,Z5744,Z1322⟩⟩,⟨⟨(R u71 Z321 71),Z1871,(R (R Z4783 u12 12) u76 76),Z6874⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R Z2159 u46 46) u58 58) u170 170),Z5275,(R (R Z7744 u28 28) u98 98)⟩,⟨Z1105,Z2632,Z5575,Z1105⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 Z2945 57),Z5778,(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z1937,(R (R Z4865 u12 12) u76 76),Z7059⟩,⟨(R Z885 u20 20),(R (R (R Z2291 u76 76) u107 107) u112 112),Z5312,Z7778⟩,⟨(R u71 Z1171 71),Z2674,(R (R Z5680 u48 48) u112 112),(R u71 Z1171 71)⟩,⟨(R u65 Z1698 65),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5823,(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1818,Z3372,Z5853⟩,⟨Z609,(R u71 Z2023 71),Z5010,Z7536⟩,⟨(R (R u84 Z1018 84) u116 116),(R u57 Z2512 57),Z5395,Z7823⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2827,(R (R Z5710 u48 48) u112 112),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z287,Z1834,Z3854,(R Z6841 u28 28)⟩,⟨Z683,(R u57 Z2093 57),Z5198,(R Z7658 u116 116)⟩,⟨(R Z1072 u69 69),(R (R (R Z2581 u54 54) u58 58) u178 178),Z5532,(R Z1072 u69 69)⟩,⟨(R (R Z1340 u94 94) u122 122),Z2884,Z5752,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z1902,(R (R Z4821 u12 12) u76 76),Z6923⟩,⟨(R u65 Z840 65),(R (R Z2185 u110 110) u122 122),(R (R Z5293 u48 48) u112 112),(R (R Z7752 u28 28) u116 116)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2659,Z5582,(R (R Z1127 u94 94) u118 118)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u121 Z2955 121),Z5782,(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨Z440,Z1954,(R (R (R (R Z4885 u12 12) u48 48) u76 76) u112 112),(R (R Z7254 u28 28) u75 75)⟩,⟨(R u84 Z901 84),(R (R (R Z2318 u46 46) u61 61) u173 173),Z5357,(R Z7785 u116 116)⟩,⟨Z1177,Z2683,(R (R Z5689 u48 48) u112 112),Z1177⟩,⟨(R u65 Z1704 65),(R (R Z3121 u116 116) u122 122),Z5833,(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1822,Z3488,Z5857⟩,⟨Z635,Z2068,Z5017,(R Z7593 u28 28)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u121 Z2535 121),(R (R Z5400 u48 48) u112 112),Z7843⟩,⟨(R u121 Z1279 121),Z2836,Z5716,(R u121 Z1279 121)⟩⟩,⟨⟨Z291,Z1838,(R (R Z4745 u12 12) u76 76),Z6853⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2115 121),(R (R Z5251 u48 48) u112 112),Z7724⟩,⟨Z1077,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z5548,Z1077⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5769 u48 48) u112 112),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u71 Z363 71),Z1909,(R (R Z4825 u12 12) u76 76),(R Z6980 u116 116)⟩,⟨(R u65 Z849 65),Z2242,(R (R Z5297 u48 48) u112 112),(R (R Z7766 u28 28) u116 116)⟩,⟨(R u7 Z1145 7),(R Z2663 u116 116),(R (R Z5656 u48 48) u112 112),(R u7 Z1145 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R u121 Z2962 121),Z5787,(R (R (R Z1602 u79 79) u91 91) u96 96)⟩⟩,⟨⟨Z472,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z4890 u12 12) u76 76),(R Z7359 u28 28)⟩,⟨(R u84 Z905 84),Z2339,(R (R Z5366 u48 48) u112 112),Z7791⟩,⟨(R Z1205 u20 20),(R (R (R Z2741 u54 54) u61 61) u181 181),Z5693,(R Z1205 u20 20)⟩,⟨Z1726,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z5841 u48 48) u112 112),Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1792,(R u128 (R u126 Z3291 126) 128),(R (R Z5846 u48 48) u112 112)⟩,⟨Z485,(R u71 Z2010 71),(R (R Z4900 u12 12) u76 76),(R Z7510 u116 116)⟩,⟨(R (R Z940 u3 3) u20 20),Z2401,Z5376,(R Z7796 u116 116)⟩,⟨(R u84 Z1221 84),Z2761,Z5699,(R u84 Z1221 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1827,Z3545,Z5864⟩,⟨(R (R Z651 u69 69) u79 79),(R Z2078 u112 112),(R (R Z5039 u48 48) u112 112),Z7601⟩,⟨Z1051,(R u121 Z2547 121),Z5406,Z1051⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2858,(R (R Z5737 u48 48) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1867 u98 98) u116 116),(R (R Z4774 u12 12) u76 76),Z6864⟩,⟨Z758,Z2140,Z5272,(R Z7738 u28 28)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2619,(R (R Z5569 u48 48) u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1490,Z2914,Z5774,Z1490⟩⟩,⟨⟨(R u71 Z369 71),(R Z1923 u69 69),(R (R Z4849 u12 12) u76 76),(R Z7001 u98 98)⟩,⟨Z881,Z2282,Z5305,(R (R Z7774 u98 98) u116 116)⟩,⟨(R u71 Z1165 71),Z2669,Z5668,(R u71 Z1165 71)⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z3069 u91 91) u107 107),(R (R Z5820 u48 48) u112 112),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1815 u67 67) u107 107),Z3317,(R (R Z5850 u48 48) u112 112)⟩,⟨(R Z490 u76 76),(R u71 Z2018 71),(R (R Z4972 u48 48) u112 112),(R Z7531 u98 98)⟩,⟨(R u84 Z999 84),(R (R (R Z2452 u79 79) u107 107) u112 112),Z5380,(R Z7808 u98 98)⟩,⟨Z1235,(R (R Z2770 u118 118) u125 125),Z5704,Z1235⟩⟩,⟨⟨Z265,Z1831,Z3756,Z5869⟩,⟨Z657,Z2083,Z5049,(R Z7652 u98 98)⟩,⟨Z1064,Z2560,Z5415,Z1064⟩,⟨(R (R Z1336 u94 94) u122 122),Z2875,Z5745,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z1879,(R (R (R (R Z4792 u12 12) u48 48) u76 76) u112 112),(R Z6876 u116 116)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R Z2161 u46 46) u58 58) u170 170),Z5276,(R (R (R Z7746 u28 28) u98 98) u116 116)⟩,⟨Z1108,Z2651,Z5576,Z1108⟩,⟨(R (R Z1498 u94 94) u125 125),(R u57 Z2946 57),Z5779,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R (R Z4876 u12 12) u48 48) u76 76) u112 112),Z7073⟩,⟨(R u84 Z891 84),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5333 u48 48) u112 112),Z7779⟩,⟨(R u71 Z1172 71),Z2677,Z5681,(R u71 Z1172 71)⟩,⟨(R u65 Z1700 65),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z5825,(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1819,Z3382,Z5854⟩,⟨(R Z620 u5 5),Z2030,(R (R Z5014 u48 48) u112 112),(R Z7537 u116 116)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u57 Z2518 57),(R (R Z5397 u48 48) u112 112),(R Z7825 u116 116)⟩,⟨(R u121 Z1268 121),Z2829,Z5711,(R u121 Z1268 121)⟩⟩,⟨⟨Z288,Z1835,Z3866,(R Z6843 u28 28)⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 (R u43 Z2095 43) 57),(R (R Z5201 u48 48) u112 112),Z7659⟩,⟨(R Z1074 u69 69),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5544 u48 48) u112 112),(R Z1074 u69 69)⟩,⟨(R u27 Z1358 27),Z2885,(R (R Z5761 u48 48) u112 112),(R u27 Z1358 27)⟩⟩,⟨⟨(R u7 Z338 7),Z1903,(R (R Z4822 u12 12) u76 76),Z6937⟩,⟨(R u65 Z843 65),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z5294 u48 48) u112 112),(R Z7753 u28 28)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z2660 u116 116),Z5584,(R (R Z1128 u94 94) u118 118)⟩,⟨(R u32 Z1557 32),(R u121 Z2956 121),Z5783,(R u32 Z1557 32)⟩⟩,⟨⟨Z450,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R (R Z4886 u12 12) u48 48) u76 76) u112 112),(R (R Z7263 u75 75) u116 116)⟩,⟨(R u84 Z902 84),(R (R (R Z2319 u46 46) u61 61) u173 173),Z5359,Z7787⟩,⟨Z1182,(R Z2689 u20 20),(R (R Z5690 u48 48) u112 112),Z1182⟩,⟨(R Z1706 u98 98),Z3231,Z5837,(R Z1706 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1823,Z3491,Z5858⟩,⟨Z644,Z2069,Z5020,(R Z7594 u28 28)⟩,⟨Z1023,(R u121 Z2538 121),(R (R Z5401 u48 48) u112 112),(R Z7844 u116 116)⟩,⟨(R u121 Z1280 121),Z2852,(R (R Z5732 u48 48) u112 112),(R u121 Z1280 121)⟩⟩,⟨⟨Z292,Z1849,(R (R Z4747 u12 12) u76 76),(R Z6856 u98 98)⟩,⟨(R u7 Z713 7),(R u121 Z2117 121),(R (R Z5261 u48 48) u112 112),(R Z7730 u116 116)⟩,⟨Z1079,(R (R (R Z2608 u116 116) u118 118) u122 122),Z5549,Z1079⟩,⟨Z1447,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5770 u48 48) u112 112),Z1447⟩⟩,⟨⟨(R u71 Z364 71),Z1914,(R (R (R (R Z4842 u12 12) u48 48) u76 76) u112 112),Z6983⟩,⟨(R u65 Z854 65),(R u43 Z2244 43),Z5298,(R Z7769 u98 98)⟩,⟨(R u7 Z1148 7),(R Z2664 u116 116),Z5659,(R u7 Z1148 7)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R u121 Z2963 121),Z5788,(R (R (R Z1604 u79 79) u91 91) u96 96)⟩⟩,⟨⟨Z473,(R u7 Z1993 7),(R (R Z4891 u12 12) u76 76),(R Z7449 u28 28)⟩,⟨Z909,(R (R Z2342 u110 110) u125 125),Z5367,(R Z7792 u116 116)⟩,⟨(R u84 Z1209 84),(R (R (R Z2743 u54 54) u61 61) u181 181),Z5695,(R u84 Z1209 84)⟩,⟨Z1729,(R u128 Z3243 128),(R (R Z5842 u48 48) u112 112),Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1794,(R u128 (R u126 Z3292 126) 128),(R (R Z5847 u48 48) u112 112)⟩,⟨Z486,(R u71 Z2012 71),Z4935,Z7513⟩,⟨(R u84 Z950 84),(R u43 Z2413 43),Z5377,(R Z7798 u98 98)⟩,⟨Z1224,Z2764,Z5700,Z1224⟩⟩,⟨⟨(R u84 Z186 84),Z1828,Z3613,Z5866⟩,⟨Z652,(R Z2080 u112 112),(R (R Z5041 u48 48) u112 112),Z7602⟩,⟨Z1053,(R u121 Z2548 121),Z5410,Z1053⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2872,Z5739,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1868 u98 98) u116 116),(R (R (R (R Z4777 u12 12) u48 48) u76 76) u112 112),Z6865⟩,⟨(R u32 Z761 32),Z2151,Z5273,(R (R Z7739 u28 28) u116 116)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2620,Z5572,(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u128 Z2924 128),Z5775,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z1924,(R (R (R (R Z4852 u12 12) u48 48) u76 76) u112 112),Z7006⟩,⟨Z882,(R (R Z2289 u107 107) u112 112),Z5308,(R Z7775 u98 98)⟩,⟨(R u71 Z1167 71),Z2671,Z5669,(R u71 Z1167 71)⟩,⟨(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z3071,(R (R Z5821 u48 48) u112 112),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1816 u67 67) u107 107),Z3323,(R (R Z5851 u48 48) u112 112)⟩,⟨(R Z492 u76 76),(R u71 Z2019 71),Z4978,Z7532⟩,⟨(R u84 Z1002 84),Z2507,Z5381,(R (R Z7810 u98 98) u116 116)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2825,Z5705,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z267,Z1832,Z3800,Z5871⟩,⟨Z663,(R u57 (R u43 Z2086 43) 57),Z5052,Z7656⟩,⟨Z1067,Z2564,Z5417,Z1067⟩,⟨(R (R Z1337 u94 94) u122 122),Z2876,Z5746,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z1898,(R (R Z4814 u12 12) u76 76),(R Z6879 u116 116)⟩,⟨(R u1 Z814 1),(R (R (R Z2162 u46 46) u58 58) u170 170),Z5290,(R Z7749 u28 28)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2656,Z5579,(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1499 u125 125),(R u57 Z2947 57),Z5780,(R Z1499 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R (R Z4883 u12 12) u48 48) u76 76) u112 112),(R (R Z7205 u28 28) u75 75)⟩,⟨(R u84 Z892 84),(R (R Z2294 u76 76) u112 112),Z5353,(R Z7780 u116 116)⟩,⟨(R u71 Z1174 71),Z2678,(R (R Z5687 u48 48) u112 112),(R u71 Z1174 71)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5827,(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1820,Z3388,Z5855⟩,⟨Z631,Z2042,Z5015,Z7538⟩,⟨(R (R u84 Z1020 84) u116 116),(R u57 Z2524 57),(R (R Z5398 u48 48) u112 112),Z7827⟩,⟨(R u121 Z1270 121),Z2830,Z5713,(R u121 Z1270 121)⟩⟩,⟨⟨Z289,Z1836,(R (R Z4739 u12 12) u76 76),(R Z6844 u28 28)⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2100 57),Z5204,(R Z7688 u28 28)⟩,⟨(R Z1075 u69 69),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5545,(R Z1075 u69 69)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2888,Z5762,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z361 71),Z1905,(R (R Z4823 u12 12) u76 76),Z6950⟩,⟨(R u65 Z845 65),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z5295 u48 48) u112 112),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u7 Z1132 7),(R Z2661 u116 116),Z5586,(R u7 Z1132 7)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R u121 Z2957 121),Z5784,(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨Z459,(R (R Z1974 u110 110) u118 118),(R (R (R (R Z4887 u12 12) u48 48) u76 76) u112 112),Z7298⟩,⟨(R u84 Z903 84),(R (R (R Z2320 u46 46) u61 61) u173 173),Z5361,Z7788⟩,⟨(R u32 Z1197 32),Z2735,(R (R Z5691 u48 48) u112 112),(R u32 Z1197 32)⟩,⟨Z1723,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R Z5839 u48 48) u112 112),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1824,Z3505,Z5860⟩,⟨(R (R Z646 u69 69) u79 79),Z2072,(R (R Z5036 u48 48) u112 112),(R Z7596 u28 28)⟩,⟨Z1032,(R u121 Z2541 121),(R (R Z5402 u48 48) u112 112),(R Z7846 u116 116)⟩,⟨Z1288,Z2854,(R (R Z5733 u48 48) u112 112),Z1288⟩⟩,⟨⟨Z293,Z1853,(R (R Z4748 u12 12) u76 76),(R Z6858 u98 98)⟩,⟨(R u7 Z714 7),(R u121 Z2119 121),Z5266,Z7731⟩,⟨Z1082,(R (R (R Z2610 u98 98) u116 116) u122 122),Z5550,Z1082⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5771 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1920 u69 69),(R (R Z4844 u12 12) u76 76),(R Z6990 u116 116)⟩,⟨(R u65 Z856 65),(R u43 Z2245 43),Z5300,(R Z7771 u98 98)⟩,⟨(R u71 Z1158 71),Z2665,(R (R Z5665 u48 48) u112 112),(R u71 Z1158 71)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5817 u48 48) u112 112),(R (R Z1605 u79 79) u91 91)⟩⟩,⟨⟨Z476,(R u7 Z1996 7),(R (R Z4894 u12 12) u76 76),(R Z7450 u28 28)⟩,⟨Z910,(R (R Z2344 u110 110) u125 125),Z5369,Z7793⟩,⟨Z1212,(R (R (R Z2744 u54 54) u61 61) u181 181),Z5696,Z1212⟩,⟨Z1736,(R u128 Z3246 128),(R (R Z5843 u48 48) u112 112),Z1736⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1803,(R u128 (R u126 Z3301 126) 128),(R (R Z5848 u48 48) u112 112)⟩,⟨(R Z487 u76 76),(R u71 Z2013 71),Z4942,(R Z7520 u116 116)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R (R Z2450 u79 79) u107 107) u112 112),Z5378,(R Z7799 u98 98)⟩,⟨(R u84 Z1227 84),(R (R Z2766 u118 118) u125 125),Z5701,(R u84 Z1227 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1829,Z3632,Z5867⟩,⟨Z653,(R Z2081 u112 112),Z5042,(R Z7603 u116 116)⟩,⟨Z1054,(R u121 Z2550 121),Z5412,Z1054⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2873,Z5743,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1869 u116 116),(R (R Z4782 u12 12) u76 76),(R Z6867 u116 116)⟩,⟨(R u32 Z772 32),(R (R (R Z2157 u46 46) u58 58) u170 170),Z5274,(R Z7740 u28 28)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z2623,Z5574,(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z2927 u116 116) u118 118),Z5777,(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z1925,(R (R (R (R Z4861 u12 12) u48 48) u76 76) u112 112),(R Z7007 u116 116)⟩,⟨Z883,(R (R (R Z2290 u76 76) u107 107) u112 112),Z5310,Z7777⟩,⟨(R u71 Z1169 71),Z2672,Z5671,(R u71 Z1169 71)⟩,⟨Z1659,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R Z5822 u48 48) u112 112),Z1659⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1817 u67 67) u107 107),Z3326,(R (R Z5852 u48 48) u112 112)⟩,⟨Z599,(R u71 Z2022 71),(R (R Z4995 u48 48) u112 112),Z7535⟩,⟨(R u84 Z1008 84),(R u57 Z2509 57),(R (R Z5390 u48 48) u112 112),(R (R Z7813 u98 98) u116 116)⟩,⟨(R u57 Z1242 57),Z2826,Z5706,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z269 u5 5),Z1833,Z3823,Z5872⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u57 Z2089 57),Z5056,Z7657⟩,⟨(R Z1070 u69 69),Z2576,Z5531,(R Z1070 u69 69)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2878,Z5748,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1899,(R (R (R (R Z4819 u12 12) u48 48) u76 76) u112 112),Z6892⟩,⟨(R u1 Z817 1),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z5292 u48 48) u112 112),(R Z7750 u28 28)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2658,Z5580,(R (R Z1126 u94 94) u118 118)⟩,⟨Z1553,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5781,Z1553⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R (R Z4884 u12 12) u48 48) u76 76) u112 112),(R (R Z7253 u28 28) u75 75)⟩,⟨(R u84 Z894 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5356 u48 48) u112 112),Z7783⟩,⟨(R u71 Z1175 71),Z2680,(R (R Z5688 u48 48) u112 112),(R u71 Z1175 71)⟩,⟨(R u65 Z1703 65),(R u128 Z3103 128),Z5830,(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1821,Z3446,Z5856⟩,⟨Z632,Z2059,Z5016,(R Z7590 u28 28)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u57 Z2525 57),(R (R Z5399 u48 48) u112 112),(R Z7828 u116 116)⟩,⟨(R u121 Z1271 121),Z2832,Z5715,(R u121 Z1271 121)⟩⟩,⟨⟨Z290,Z1837,(R (R (R (R Z4744 u12 12) u48 48) u76 76) u112 112),Z6852⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2102 57),Z5234,(R Z7693 u28 28)⟩,⟨Z1076,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5546,Z1076⟩,⟨(R u84 Z1435 84),Z2897,(R (R Z5768 u48 48) u112 112),(R u84 Z1435 84)⟩⟩,⟨⟨(R u71 Z362 71),Z1908,(R (R Z4824 u12 12) u76 76),(R Z6957 u116 116)⟩,⟨(R u65 Z847 65),(R u43 Z2207 43),(R (R Z5296 u48 48) u112 112),(R (R Z7764 u28 28) u116 116)⟩,⟨(R u7 Z1135 7),(R Z2662 u116 116),Z5655,(R u7 Z1135 7)⟩,⟨(R u27 Z1566 27),(R u121 Z2961 121),Z5785,(R u27 Z1566 27)⟩⟩,⟨⟨Z460,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R (R Z4888 u12 12) u48 48) u76 76) u112 112),(R Z7358 u28 28)⟩,⟨(R u84 Z904 84),Z2336,Z5363,(R Z7789 u116 116)⟩,⟨(R u32 Z1202 32),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5692 u48 48) u112 112),(R u32 Z1202 32)⟩,⟨Z1724,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z5840 u48 48) u112 112),Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1825,Z3506,Z5861⟩,⟨(R (R Z647 u69 69) u79 79),Z2075,(R (R Z5037 u48 48) u112 112),(R Z7597 u98 98)⟩,⟨(R Z1044 u5 5),(R u121 Z2542 121),Z5403,Z7847⟩,⟨Z1296,Z2855,(R (R Z5734 u48 48) u112 112),Z1296⟩⟩,⟨⟨(R Z294 u69 69),Z1862,(R (R Z4750 u12 12) u76 76),(R Z6859 u98 98)⟩,⟨(R u7 Z720 7),(R u121 Z2126 121),(R (R Z5270 u48 48) u112 112),(R Z7736 u28 28)⟩,⟨Z1088,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z5566 u48 48) u112 112),Z1088⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R u128 Z2912 128),(R (R Z5772 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1921 u69 69),(R (R Z4846 u12 12) u76 76),(R Z6997 u28 28)⟩,⟨Z864,(R u43 Z2250 43),Z5301,(R Z7772 u98 98)⟩,⟨(R u71 Z1161 71),Z2667,Z5666,(R u71 Z1161 71)⟩,⟨(R u32 Z1614 32),(R u121 Z3046 121),(R (R Z5818 u48 48) u112 112),(R u32 Z1614 32)⟩⟩,⟨⟨Z483,(R u7 Z1997 7),(R (R Z4898 u12 12) u76 76),(R Z7491 u28 28)⟩,⟨Z915,(R (R Z2345 u110 110) u125 125),Z5371,(R Z7794 u116 116)⟩,⟨(R u84 Z1215 84),(R (R Z2745 u61 61) u181 181),Z5697,(R u84 Z1215 84)⟩,⟨(R u43 Z1773 43),(R u128 Z3247 128),(R (R Z5844 u48 48) u112 112),(R u43 Z1773 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13298 ok13298)
