import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102266124582956) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 137999849701414) (lf 26940786663433) (lf 26940786663433)) (lf 122610110881991) (lf 3178785)) (node (node (lf 352267) (lf 8043744288718243676218) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 5534689829625983565832) (lf 169328347856916) (lf 169328347856916)) (lf 1004422578034032798) (lf 3211601)) (node (node (lf 3422773267) (lf 15705309290) (lf 3422773267) (lf 3422773267)) (node (lf 1630279) (lf 693631311247785996) (lf 1630279) (lf 1630279)) (lf 1630361895557480490) (lf 94561624227851)) (node (node (lf 18143888236565) (lf 1103489670777962516) (lf 18143888236565) (lf 18143888236565)) (node (lf 1062970472097415308) (lf 7969732114849716273178) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 974903) (lf 85765396955164))) (node (node (node (lf 1597573) (lf 16107536428) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 134703462531114) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1777753) (lf 3391789)) (node (node (lf 112711552868493) (lf 981896874993221704) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015911276699) (lf 7231799291609604079624) (lf 105015911276699) (lf 105015911276699)) (lf 15772475619) (lf 3539291)) (node (node (lf 10182981046450943836164) (lf 1103473177297993736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 48933166964805) (lf 8191102043237306908684) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 112159514787894)) (node (node (lf 10671579287) (lf 1130511268676403222) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 909817289648717860) (lf 16040714439) (lf 16040714439)) (lf 909407) (lf 8633995046589074866204))) (node (node (node (lf 4630585349) (lf 15301640244) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1130511271360757822) (lf 4228243499) (lf 4228243499)) (lf 122610245066907) (lf 3522869)) (node (node (lf 1302673) (lf 1026943874033811532) (lf 1302673) (lf 1302673)) (node (lf 4765294659) (lf 891787497708011528) (lf 4765294659) (lf 4765294659)) (lf 56631493189671) (lf 3506539)) (node (node (lf 963857191810515078) (lf 1130525561388253192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99740291179273090748661770) (lf 738671705165398036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080995317913796782) (lf 981896878281670732)) (node (node (lf 11208532131) (lf 1130525562596212762) (lf 11208532131) (lf 11208532131)) (node (lf 14430150867) (lf 7305793449980110340134) (lf 14430150867) (lf 14430150867)) (lf 3178761) (lf 123156845396008))) (node (node (node (lf 73735) (lf 123159664312374) (lf 73735) (lf 73735)) (node (lf 1369121227842846736) (lf 1130522267014070342) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 14832738461) (lf 3178821)) (node (node (lf 3288473613) (lf 15034138710) (lf 3288473613) (lf 3288473613)) (node (lf 46734143692867) (lf 666609712812425228) (lf 46734143692867) (lf 46734143692867)) (lf 131407143297191) (lf 3359103)) (node (node (lf 10404368996933625331722) (lf 1130512367516958732) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5167996997) (lf 7305703368091958116372) (lf 5167996997) (lf 5167996997)) (lf 2007219) (lf 1835143)) (node (node (lf 125355399856260) (lf 134701180600356) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510599237781) (lf 8191246189211708604484) (lf 121510599237781) (lf 121510599237781)) (lf 3195157) (lf 14362001448)))) (node (node (node (node (lf 548871) (lf 116559775957036) (lf 548871) (lf 548871)) (node (lf 58827831894059) (lf 1103489671985922086) (lf 58827831894059) (lf 58827831894059)) (lf 119311441649815) (lf 3195173)) (node (node (lf 1663115) (lf 8486484160886587736122) (lf 1663115) (lf 1663115)) (node (lf 34638307680295) (lf 6124985639985762959368) (lf 34638307680295) (lf 34638307680295)) (lf 15101313244) (lf 3375445)) (node (node (lf 12013707411) (lf 16107995236) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 738667307118886924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1126030764565946594) (lf 123156845395979)) (node (node (lf 1279039888305635348) (lf 1103500665894404116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 778319) (lf 7305793443383040573466) (lf 778319) (lf 778319)) (lf 16577781975) (lf 8043555121041219354652))) (node (node (node (lf 1597575) (lf 116553870278708) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 138003608223786) (lf 130304007577741) (lf 130304007577741)) (lf 15101272279) (lf 3522861)) (node (node (lf 112711552966797) (lf 123159664312392) (lf 112711552966797) (lf 112711552966797)) (node (lf 1126004372998078618) (lf 693629112224530440) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 195719848542276) (lf 3514795)) (node (node (lf 14295474325) (lf 1103478674856214536) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964745) (lf 7305703363693911605260) (lf 48933166964745) (lf 48933166964745)) (lf 7449960551) (lf 918836587893719098)) (node (node (lf 14966579351) (lf 1130525562327777302) (lf 14966579351) (lf 14966579351)) (node (lf 1513252360850833424) (lf 7969849213937586257956) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 1720439936224313406) (lf 119857237147676))) (node (node (node (lf 4630683653) (lf 102259413696566) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 1130522266477199422) (lf 7449600047) (lf 7449600047)) (lf 9224371956933029609626) (lf 3359035)) (node (node (lf 1433739) (lf 126457528238156) (lf 1433739) (lf 1433739)) (node (lf 13356277955) (lf 7231979435594699227144) (lf 13356277955) (lf 13356277955)) (lf 16040911075) (lf 3482023)) (node (node (lf 14563860617) (lf 1130485979237498892) (lf 14563860617) (lf 14563860617)) (node (lf 120410416455883) (lf 999880487445200916) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782) (lf 13691347020)) (node (node (lf 15235080355) (lf 137999849668640) (lf 15235080355) (lf 15235080355)) (node (lf 14698602707) (lf 8781541983078813581350) (lf 14698602707) (lf 14698602707)) (lf 3293449) (lf 125351036878888))) (node (node (node (lf 1122439) (lf 128657893703734) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 1130534361642156102) (lf 11879686289) (lf 11879686289)) (lf 6376054863) (lf 3260743)) (node (node (lf 139273) (lf 16107880534) (lf 139273) (lf 139273)) (node (lf 55531042086981) (lf 6493920523659648335884) (lf 55531042086981) (lf 55531042086981)) (lf 16108011748) (lf 123155772399644)) (node (node (lf 102815008792731) (lf 1130534357749841932) (lf 102815008792731) (lf 102815008792731)) (node (lf 121509793849541) (lf 7969885233938512265236) (lf 121509793849541) (lf 121509793849541)) (lf 2023603) (lf 131956696973323)) (node (node (lf 30239321546787) (lf 1103486373316771876) (lf 30239321546787) (lf 30239321546787)) (lf 9003002018649834406036) (lf 3227927) (lf 125359358771240)))) (node (node (node (node (lf 286739) (lf 8486484153190006341676) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1130514568285077542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122609976533143) (lf 3309863)) (node (node (lf 42334217805837) (lf 15033909306) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 7305577260705321746440) (lf 65424633159703) (lf 65424633159703)) (lf 7181475939) (lf 3539285)) (node (node (lf 14161207443) (lf 1103463281693196296) (lf 14161207443) (lf 14161207443)) (node (lf 127008023044291) (lf 6125057699778824273932) (lf 127008023044291) (lf 127008023044291)) (lf 16175177963) (lf 11543863340)) (node (node (lf 121506572230805) (lf 137998775877654) (lf 121506572230805) (lf 121506572230805)) (node (lf 7449731147) (lf 111055640805408) (lf 7449731147) (lf 7449731147)) (lf 2056379) (lf 1026906483658752028))) (node (node (node (lf 1335443) (lf 1026937269984591924) (lf 1335443) (lf 1335443)) (node (lf 129753983254668) (lf 1130511270421233712) (lf 129753983254668) (lf 129753983254668)) (lf 52232909840411) (lf 3260721)) (node (node (lf 7527046286980976582794) (lf 1053967664244621384) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228341807) (lf 891787497707929608) (lf 4228341807) (lf 4228341807)) (lf 195719848296484) (lf 3506533)) (node (node (lf 1237015) (lf 1130511267736879112) (lf 1237015) (lf 1237015)) (node (lf 5973286921) (lf 8191264172823892541452) (lf 5973286921) (lf 5973286921)) (lf 7449927759) (lf 1053944576715079738)) (node (node (lf 158331889221648) (lf 1130494776270176282) (lf 158331889221648) (lf 158331889221648)) (node (lf 184723054329872) (lf 8781532974780047196196) (lf 184723054329872) (lf 184723054329872)) (lf 3219847) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 1053944574500094006) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1130512371275055172) (lf 12819226791) (lf 12819226791)) (lf 14832853205) (lf 3506491)) (node (node (lf 1695879) (lf 119860995244116) (lf 1695879) (lf 1695879)) (node (lf 13624729795) (lf 8191237149027105013768) (lf 13624729795) (lf 13624729795)) (lf 16040911047) (lf 3473779)) (node (node (lf 1777801) (lf 1130493675819008012) (lf 1777801) (lf 1777801)) (node (lf 129207314784459) (lf 7231862348601457147924) (lf 129207314784459) (lf 129207314784459)) (lf 811091) (lf 1035947770123173978)) (node (node (lf 55528894308389) (lf 134703328296992) (lf 55528894308389) (lf 55528894308389)) (node (lf 1744981) (lf 909835981346619434) (lf 1744981) (lf 1744981)) (lf 3244301) (lf 981886979388424232))) (node (node (node (lf 1122313) (lf 15435874358) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1130525566756962392) (lf 1466419) (lf 1466419)) (lf 123710025195679) (lf 3260747)) (node (node (lf 9731940489) (lf 8634112174264247173210) (lf 9731940489) (lf 9731940489)) (node (lf 125908377247941) (lf 7453151215494289850380) (lf 125908377247941) (lf 125908377247941)) (lf 1966310) (lf 94560953106439)) (node (node (lf 120409073901723) (lf 1103472078591655956) (lf 120409073901723) (lf 120409073901723)) (node (lf 130305886871693) (lf 7305703369191469744150) (lf 130305886871693) (lf 130305886871693)) (lf 1859795) (lf 15435874311)) (node (node (lf 88859811084653856798556166) (lf 1103490771363348516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1761367) (lf 3162395) (lf 15435874344)))) (node (node (node (node (lf 1106053) (lf 15033794604) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 138000520839210) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061571222) (lf 3244331)) (node (node (lf 86321394720901) (lf 126456320278586) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638576050203) (lf 675614713043927048) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3359067)) (node (node (lf 1220629) (lf 1130488177992351752) (lf 1220629) (lf 1220629)) (node (lf 1035945575395639430) (lf 8191093036038052151308) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177957) (lf 425995)) (node (node (lf 120956816408724) (lf 137998775959574) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 909835981346619424) (lf 13893198023) (lf 13893198023)) (lf 2007261) (lf 7527109337371195686940))) (node (node (node (lf 1089541) (lf 1026940568519524404) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 1103500667773452336) (lf 3288719399) (lf 3288719399)) (lf 1558295504352788506) (lf 3391797)) (node (node (lf 647215) (lf 1966152) (lf 647215) (lf 647215)) (node (lf 105015844126878) (lf 7231871349203642138632) (lf 105015844126878) (lf 105015844126878)) (lf 15906676933) (lf 3457383)) (node (node (lf 1252047979033059334) (lf 1130514566271811592) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 58829174300739) (lf 7010456383720266088468) (lf 58829174300739) (lf 58829174300739)) (lf 132507192090799) (lf 15032975371)) (node (node (lf 2617548835) (lf 1130511268944838682) (lf 2617548835) (lf 2617548835)) (node (lf 5704933443) (lf 8781541981979301953572) (lf 5704933443) (lf 5704933443)) (lf 3285391) (lf 837764092583575592))) (node (node (node (lf 11074183301) (lf 123158993141814) (lf 11074183301) (lf 11074183301)) (node (lf 26941055115281) (lf 1130534361507938372) (lf 26941055115281) (lf 26941055115281)) (lf 15101305037) (lf 3309887)) (node (node (lf 7600842271574581133446) (lf 128657088397396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15235375299) (lf 8191246156226359771144) (lf 15235375299) (lf 15235375299)) (lf 15503777959) (lf 3449251)) (node (node (lf 50029725442067) (lf 1130500272888872972) (lf 50029725442067) (lf 50029725442067)) (node (lf 8634058124478226456714) (lf 7231871355800711905300) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023669) (lf 125359358771211)) (node (node (lf 125905692565637) (lf 138003608223776) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531270608053633044) (lf 7453376415266868084784) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303) (lf 589864))) (node (node (node (lf 9740205152083120300038) (lf 123157785149498) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550824099) (lf 5682227753418909384712) (lf 12550824099) (lf 12550824099)) (lf 1008928926708973774) (lf 3457357)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 5682272791614206427148) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 58830516477995) (lf 125351036780555)) (node (node (lf 8043618172539944263818) (lf 137998641741844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 990904631520952460) (lf 855768595756744730) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007269) (lf 15704342539)) (node (node (lf 126455045701766) (lf 1103503965503078436) (lf 126455045701766) (lf 126455045701766)) (lf 52232641372183) (lf 3375389) (lf 954857684640104492))))) (node (node (node (node (node (lf 155653) (lf 11543314476) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 1103478676869480486) (lf 26940786647049) (lf 26940786647049)) (lf 135804653084887) (lf 3211553)) (node (node (lf 614411) (lf 1008923976758116410) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 5682263782215928414216) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025212121) (lf 3244369)) (node (node (lf 5570256915) (lf 1966304) (lf 5570256915) (lf 5570256915)) (node (lf 47834058006599) (lf 7010456379322219577356) (lf 47834058006599) (lf 47834058006599)) (lf 13355938164155175485482) (lf 918828887084204043)) (node (node (lf 18143888236557) (lf 1103490770289606676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695823) (lf 792718200034115610) (lf 1695823) (lf 1695823)) (lf 7986798679) (lf 1026906483658653724))) (node (node (node (lf 1138823) (lf 125351036895284) (lf 1138823) (lf 1138823)) (node (lf 1351104630041640972) (lf 138001997414442) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 48934106603593) (lf 3440941)) (node (node (lf 95118293049477) (lf 123158993141832) (lf 95118293049477) (lf 95118293049477)) (node (lf 137451705688242) (lf 7305586267904576503816) (lf 137451705688242) (lf 137451705688242)) (lf 15772442819) (lf 3162463)) (node (node (lf 10182981059645083369476) (lf 1130494775062216712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 40136939708425) (lf 8781397853597086302220) (lf 40136939708425) (lf 40136939708425)) (lf 15906480301) (lf 119856096297014)) (node (node (lf 12819095707) (lf 1103490770423824406) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 972867685371428900) (lf 16040845519) (lf 16040845519)) (lf 909375) (lf 112160655638556))) (node (node (node (lf 1409392645) (lf 15435874356) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1103490773108179006) (lf 7449468971) (lf 7449468971)) (lf 122610245001371) (lf 3359031)) (node (node (lf 1433745) (lf 15034056780) (lf 1433745) (lf 1433745)) (node (lf 5033730115) (lf 909801896485928968) (lf 5033730115) (lf 5033730115)) (lf 61029808136231) (lf 3539307)) (node (node (lf 10134659209) (lf 1130534357481406472) (lf 10134659209) (lf 10134659209)) (node (lf 99740291233317385855918090) (lf 747678904554356756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8855513644349823500462) (lf 1026932871938015243)) (node (node (lf 12013838499) (lf 1130534358689366042) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 7453376409769309945894) (lf 14698586323) (lf 14698586323)) (lf 3211529) (lf 1035922479140667432))) (node (node (node (lf 188423) (lf 14362001462) (lf 188423) (lf 188423)) (node (lf 11879702701) (lf 1103503967784779846) (lf 11879702701) (lf 11879702701)) (lf 8265136760400524181660) (lf 3162439)) (node (node (lf 139277) (lf 125358687682646) (lf 139277) (lf 139277)) (node (lf 46734412161093) (lf 6051198665889813790732) (lf 46734412161093) (lf 46734412161093)) (lf 135805189808295) (lf 3383707)) (node (node (lf 10404369013426366930954) (lf 1130514566540247052) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5167996941) (lf 7305766418486741418004) (lf 5167996941) (lf 5167996941)) (lf 2056439) (lf 1835019)) (node (node (lf 1026915284114751620) (lf 137999715483684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307415701) (lf 8781541999571487998020) (lf 119311307415701) (lf 119311307415701)) (lf 3227925) (lf 1053962166686400552)))) (node (node (node (node (lf 155659) (lf 8043744281021662281772) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1130511269750145062) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122609976631495) (lf 3162407)) (node (node (lf 1155085) (lf 8634058113476532584506) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 6493920521460625080328) (lf 30239992635415) (lf 30239992635415)) (lf 15101313240) (lf 3424597)) (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768226848774) (lf 747674506507845644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1126030764565946570) (lf 1053936877918584843)) (node (node (lf 1279038238836817932) (lf 1130525562193559572) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 909391) (lf 891802890870751264) (lf 909391) (lf 909391)) (lf 16577773782) (lf 8412490002516081475612))) (node (node (node (lf 1204363) (lf 589876) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 138004682096682) (lf 130303739076749) (lf 130303739076749)) (lf 15101272277) (lf 3178801)) (node (node (lf 6346382602072256233604) (lf 14362001480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564735) (lf 7231817306008113594376) (lf 1564735) (lf 1564735)) (lf 195719848542244) (lf 3375461)) (node (node (lf 14295408773) (lf 1130500272620437512) (lf 14295408773) (lf 14295408773)) (node (lf 5973286981) (lf 7305793435686459179020) (lf 5973286981) (lf 5973286981)) (lf 61030076833871) (lf 981886982677020730)) (node (node (lf 14966841503) (lf 1130534358420930582) (lf 14966841503) (lf 14966841503)) (node (lf 1513252360850833424) (lf 7305793448880598712356) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 3162371) (lf 15033663516))) (node (node (node (lf 9463472261) (lf 918836583665713206) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 1130525565012131902) (lf 11879702695) (lf 11879702695)) (lf 9224362949183415074970) (lf 3391803)) (node (node (lf 1695883) (lf 128656551526476) (lf 1695883) (lf 1695883)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 15504007367) (lf 3359091)) (node (node (lf 1777815) (lf 1130488178260787212) (lf 1777815) (lf 1777815)) (node (lf 129206509478091) (lf 1071938082556870676) (lf 129206509478091) (lf 129206509478091)) (lf 16175194289) (lf 14227767307)) (node (node (lf 1351717) (lf 16844668960) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 891809487940616234) (lf 14430134467) (lf 14430134467)) (lf 3326217) (lf 426024))) (node (node (node (lf 1237127) (lf 1835062) (lf 1237127) (lf 1237127)) (node (lf 16174686381) (lf 1130522267282505802) (lf 16174686381) (lf 16174686381)) (lf 1576312102422495310) (lf 3293511)) (node (node (lf 3288604689) (lf 1053965472737607770) (lf 3288604689) (lf 3288604689)) (node (lf 97926090784102505085681668) (lf 7010429357724455305228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16108011748) (lf 10470088732)) (node (node (lf 120407194837147) (lf 1130485979774369812) (lf 120407194837147) (lf 120407194837147)) (node (lf 130305886871749) (lf 6051225692985136201750) (lf 130305886871749) (lf 130305886871749)) (lf 2056419) (lf 15301640199)) (node (node (lf 30239724216359) (lf 1130507971080994852) (lf 30239724216359) (lf 30239724216359)) (lf 9002984002601856041108) (lf 3277079) (lf 1835048)))) (node (node (node (node (lf 548883) (lf 8634058105779951190060) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 1103503965637296166) (lf 1417261) (lf 1417261)) (lf 135804116066455) (lf 3457321)) (node (node (lf 80999653353768227677749252) (lf 125356808634426) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 7453151213295266594824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7181492323) (lf 3359063)) (node (node (lf 12013756563) (lf 1130484879457419272) (lf 12013756563) (lf 12013756563)) (node (lf 127008023109831) (lf 7231862344203410636812) (lf 127008023109831) (lf 127008023109831)) (lf 15906726117) (lf 125351036878859)) (node (node (lf 121506572230797) (lf 1103472078725873686) (lf 121506572230797) (lf 121506572230797)) (node (lf 6375989319) (lf 891809487940616224) (lf 6375989319) (lf 6375989319)) (lf 2056429) (lf 10469408796))) (node (node (node (lf 1597587) (lf 1053958868151468084) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 1103490772168654896) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1558297154224275530) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 15301640264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1432179320012849198) (lf 738665108498317320) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 15906676963) (lf 3539301)) (node (node (lf 1252030384766599174) (lf 1103490769484300296) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1663051) (lf 7305586274501646270484) (lf 1663051) (lf 1663051)) (lf 13503516619794991923246) (lf 12482723851)) (node (node (lf 19327623184) (lf 137999044395034) (lf 19327623184) (lf 19327623184)) (node (lf 1728595) (lf 7453376408669798318116) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 128653330300956))) (node (node (node (lf 10000375941) (lf 12482723894) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1103500669115629636) (lf 16040452263) (lf 16040452263)) (lf 14832853197) (lf 3522875)) (node (node (lf 1433759) (lf 15034122324) (lf 1433759) (lf 1433759)) (node (lf 14161600707) (lf 8781532959386884407304) (lf 14161600707) (lf 14161600707)) (lf 16040911015) (lf 3506547)) (node (node (lf 118757323341960) (lf 1130494775330652172) (lf 118757323341960) (lf 118757323341960)) (node (lf 129207314768067) (lf 7305649324896429572116) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 1035947770391609434)) (node (node (lf 55528894341157) (lf 134703462531104) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972254741) (lf 1071965570347876394) (lf 48933972254741) (lf 48933972254741)) (lf 3326221) (lf 1053944574500093992))) (node (node (node (lf 9740061023700435124228) (lf 15704342582) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691421747) (lf 1130534363252768862) (lf 3691421747) (lf 3691421747)) (lf 123710025162959) (lf 3342667)) (node (node (lf 11879456909) (lf 1080990369036681306) (lf 11879456909) (lf 11879456909)) (node (lf 125907840311429) (lf 7969660049559096819724) (lf 125907840311429) (lf 125907840311429)) (lf 1966308) (lf 94560953106443)) (node (node (lf 120409073868947) (lf 1130493676355878932) (lf 120409073868947) (lf 120409073868947)) (node (lf 121509793800333) (lf 7305793441184017317910) (lf 121509793800333) (lf 121509793800333)) (lf 1859763) (lf 15435874315)) (node (node (lf 88859811120685952352403462) (lf 1130512369127571492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232775721031) (lf 3195163) (lf 131957099675688)))) (node (node (node (node (lf 1138821) (lf 125355869110316) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 138001460477994) (lf 26941055082509) (lf 26941055082509)) (lf 9076770979996205891734) (lf 3260715)) (node (node (lf 112709673787525) (lf 1080992565912485946) (lf 112709673787525) (lf 112709673787525)) (node (lf 1414164371814629418) (lf 6051207670890045292552) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15772459235) (lf 3440987)) (node (node (lf 46731190509573) (lf 137997836353544) (lf 46731190509573) (lf 46731190509573)) (node (lf 1035945575865442438) (lf 8781388846397831544844) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175177933) (lf 1138740)) (node (node (lf 120956816408716) (lf 1130500273559961622) (lf 120956816408716) (lf 120956816408716)) (node (lf 14966972619) (lf 7305658340891777351716) (lf 14966972619) (lf 14966972619)) (lf 1941725) (lf 102265050841116))) (node (node (node (lf 872488965) (lf 14630469684) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1103503966308384816) (lf 4228259887) (lf 4228259887)) (lf 12765570287405265141786) (lf 3424565)) (node (node (lf 9961593105863934033926) (lf 116561923440716) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1564849) (lf 7305658325498614562824) (lf 1564849) (lf 1564849)) (lf 15369543845) (lf 3359083)) (node (node (lf 10256777044238822162438) (lf 1103500665089097736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 58829979639883) (lf 7305604288900155785236) (lf 58829979639883) (lf 58829979639883)) (lf 132507192058063) (lf 128649974579211)) (node (node (lf 2885984291) (lf 1103490770692259866) (lf 2885984291) (lf 2885984291)) (node (lf 5704933395) (lf 7969903257133114802212) (lf 5704933395) (lf 5704933395)) (lf 3318163) (lf 954857684640038952))) (node (node (node (lf 13221666949) (lf 13690830902) (lf 13221666949) (lf 13221666949)) (node (lf 11215841098488869093392) (lf 1103492972668338246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101304989) (lf 3350935)) (node (node (lf 1187857) (lf 16107864148) (lf 1187857) (lf 1187857)) (node (lf 8338874188302428700867) (lf 8781541966586139164680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 3187075)) (node (node (lf 50031738724379) (lf 1130507969470382092) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634058123378647646346) (lf 7305658332095684329492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056437) (lf 126458870685798)) (node (node (lf 94569074278532) (lf 138004682096672) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522401300) (lf 7305793463174249873470) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260687) (lf 13690830888))) (node (node (node (lf 79174032212100) (lf 12482838586) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550824083) (lf 630578716770140168) (lf 12550824083) (lf 12550824083)) (lf 1008928926708973726) (lf 3490125)) (node (node (lf 1543675923) (lf 16107913306) (lf 1543675923) (lf 1543675923)) (node (lf 1026937276495052932) (lf 7305586270103599759372) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1630363545429098570) (lf 327691)) (node (node (lf 8043618171440365453450) (lf 1103478675661520916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1062962225558880396) (lf 891797393312579610) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007253) (lf 15704612970)) (node (node (lf 126455515504774) (lf 1130525563267301412) (lf 126455515504774) (lf 126455515504774)) (lf 103367511432038939215151174) (lf 3440925) (lf 11543150636))))) (node (node (node (node (node (lf 286725) (lf 1008918478260371500) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 1130500274633703462) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 122610110881943) (lf 3244321)) (node (node (lf 1155211) (lf 117660227125306) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 666607513789169672) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123709958095064) (lf 3260753)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (node (lf 56630687899719) (lf 7305604284502109274124) (lf 56630687899719) (lf 56630687899719)) (lf 131407411962059) (lf 981879282806915079)) (node (node (lf 15944730714125) (lf 1130512368053829652) (lf 15944730714125) (lf 15944730714125)) (node (lf 647243) (lf 882790193923702810) (lf 647243) (lf 647243)) (lf 7986798647) (lf 10469310492))) (node (node (node (lf 1204359) (lf 442420) (lf 1204359) (lf 1204359)) (node (lf 1351106279510409228) (lf 138002265882666) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 123709622509781) (lf 3457325)) (node (node (lf 112710479093893) (lf 13690830920) (lf 112710479093893) (lf 112710479093893)) (node (lf 137451705688218) (lf 7969669054559328321544) (lf 137451705688218) (lf 137451705688218)) (lf 15772442787) (lf 3277151)) (node (node (lf 14295408787) (lf 134699301552136) (lf 14295408787) (lf 14295408787)) (node (lf 5973286983) (lf 891789696731267084) (lf 5973286983) (lf 5973286983)) (lf 8855504637150434525356) (lf 128652189450294)) (node (node (lf 14966579355) (lf 1130512368188047382) (lf 14966579355) (lf 14966579355)) (node (lf 1071978770998051014) (lf 7305703376888051138596) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 778303) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 15704342580) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1130512370872401982) (lf 4228243495) (lf 4228243495)) (lf 9224371956933029675210) (lf 3408183)) (node (node (lf 1695889) (lf 8634103159368411021388) (lf 1695889) (lf 1695889)) (node (lf 5033746499) (lf 7231916385199915925512) (lf 5033746499) (lf 5033746499)) (lf 13208400242012121219142) (lf 3285391)) (node (node (lf 1237141) (lf 1103463281961631756) (lf 1237141) (lf 1237141)) (node (lf 99740291233317385788735498) (lf 855765297221861396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1080995317913600174) (lf 1053954470104891403)) (node (node (lf 15235063971) (lf 134701180551200) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 7969885243834116915238) (lf 14295916739) (lf 14295916739)) (lf 3227913) (lf 1053936877918584872))) (node (node (node (lf 319495) (lf 131956025802806) (lf 319495) (lf 319495)) (node (lf 132503030849709) (lf 1130525565549002822) (lf 132503030849709) (lf 132503030849709)) (lf 1826911) (lf 3211591)) (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (node (lf 55530505183301) (lf 6124985642184786214924) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 15033491467)) (node (node (lf 10404369013426299748362) (lf 1103500665357533196) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5167947789) (lf 7305793440084505690132) (lf 5167947789) (lf 5167947789)) (lf 2023651) (lf 1835147)) (node (node (lf 125355869642884) (lf 1103478676735262756) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510330671253) (lf 8191264204709729747014) (lf 121510330671253) (lf 121510330671253)) (lf 3162391) (lf 131956025802792)))) (node (node (node (node (lf 286731) (lf 1008923975818592300) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1103490771497566246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 118211661586583) (lf 3227943)) (node (node (lf 24740152582149) (lf 1080983769819332666) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638307581975) (lf 7010429355525432049672) (lf 34638307581975) (lf 34638307581975)) (lf 15101296856) (lf 3473749)) (node (node (lf 10403111059) (lf 16108011622) (lf 10403111059) (lf 10403111059)) (node (lf 98531217821735768159698950) (lf 855760899175350284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1126029664987136202) (lf 131952938418187)) (node (node (lf 1279039888305586188) (lf 1130534358286712852) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5302214727) (lf 891803990382395424) (lf 5302214727) (lf 5302214727)) (lf 2056427) (lf 94568469331996))) (node (node (node (lf 1335435) (lf 954875276826345524) (lf 1335435) (lf 1335435)) (node (lf 129754184655012) (lf 1130507971886301232) (lf 129754184655012) (lf 129754184655012)) (lf 123159866687700) (lf 3211569)) (node (node (lf 7526974222789667537028) (lf 14630469704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576148527) (lf 7305604282303086018568) (lf 34638576148527) (lf 34638576148527)) (lf 1603336999258325028) (lf 3424613)) (node (node (lf 117108525670533) (lf 1130507969201946632) (lf 117108525670533) (lf 117108525670533)) (node (lf 4899512329) (lf 8191237151226128269324) (lf 4899512329) (lf 4899512329)) (lf 7449960527) (lf 1035930178205564986)) (node (node (lf 999903581552459926) (lf 137999044313114) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 184723188580368) (lf 7969876235535350530084) (lf 184723188580368) (lf 184723188580368)) (lf 3187075) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 981886979388424246) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 1130534361105285182) (lf 12819243183) (lf 12819243183)) (lf 9224371956382669815962) (lf 3440955)) (node (node (lf 1302663) (lf 16107798604) (lf 1302663) (lf 1302663)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (lf 15504007335) (lf 3391859)) (node (node (lf 1220745) (lf 137998104789004) (lf 1220745) (lf 1220745)) (node (lf 120410282221763) (lf 6125057704176870785044) (lf 120410282221763) (lf 120410282221763)) (lf 16175177905) (lf 123159664713814)) (node (node (lf 29140078370853) (lf 138000520839200) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430134419) (lf 909823886718533674) (lf 14430134419) (lf 14430134419)) (lf 3178765) (lf 128649974431784))) (node (node (node (lf 1368199) (lf 15301640246) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 1130525565817438282) (lf 16174686353) (lf 16174686353)) (lf 123710025195735) (lf 3342663)) (node (node (lf 270353) (lf 15034171482) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 7231790286609372577804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108011748) (lf 10469212171)) (node (node (lf 102814874558611) (lf 1130488178797658132) (lf 102814874558611) (lf 102814874558611)) (node (lf 112713566560397) (lf 891795194289324054) (lf 112713566560397) (lf 112713566560397)) (lf 2056403) (lf 15301640203)) (node (node (lf 56628540153895) (lf 1103489671851704356) (lf 56628540153895) (lf 56628540153895)) (lf 9003002017000365523092) (lf 3293463) (lf 15301640232)))) (node (node (node (node (lf 548899) (lf 119858310889516) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1130525563401519142) (lf 26941055131685) (lf 26941055131685)) (lf 9076798002144061571270) (lf 3162411)) (node (node (lf 81000833945388945089052676) (lf 8634112156672061128762) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 7969660047360073564168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6913024067) (lf 3408215)) (node (node (lf 14161240211) (lf 1103464381204840456) (lf 14161240211) (lf 14161240211)) (node (lf 963883583311200390) (lf 7305649320498383061004) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906726093) (lf 128649974415371)) (node (node (lf 121506572181645) (lf 1130493676490096662) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449731143) (lf 891817184522125344) (lf 7449731143) (lf 7449731143)) (lf 2056413) (lf 918820090991263772))) (node (node (node (lf 1597603) (lf 14227767348) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1130512369932877872) (lf 1433647) (lf 1433647)) (lf 1558297154224275482) (lf 3326257)) (node (node (lf 139275) (lf 15435874376) (lf 139275) (lf 139275)) (node (lf 12819325103) (lf 7231862342004387381256) (lf 12819325103) (lf 12819325103)) (lf 15369789637) (lf 3408231)) (node (node (lf 1252047976952643590) (lf 1130512367248523272) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 58829040083011) (lf 6051225691885624573972) (lf 58829040083011) (lf 58829040083011)) (lf 132507192090855) (lf 12483387450)) (node (node (lf 158331889221648) (lf 1130500273828397082) (lf 158331889221648) (lf 158331889221648)) (node (lf 5839167571) (lf 7969885242734605287460) (lf 5839167571) (lf 5839167571)) (lf 3252619) (lf 16107405340))) (node (node (node (lf 11074117765) (lf 15032975414) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1130525565414785092) (lf 16040583343) (lf 16040583343)) (lf 14832853149) (lf 3244351)) (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (node (lf 15235342531) (lf 7453376393276635529224) (lf 15235342531) (lf 15235342531)) (lf 16577781959) (lf 3539315)) (node (node (lf 1269787) (lf 134699569987596) (lf 1269787) (lf 1269787)) (node (lf 8043708269824413548682) (lf 7969732111551181389844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987) (lf 14630469643)) (node (node (lf 88255274378863047984037892) (lf 138001997414432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1531272257522516036) (lf 999910174259494954) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162383) (lf 12482723880))) (node (node (node (lf 9740205138888510980100) (lf 1966134) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 5460866824533992112136) (lf 3959857203) (lf 3959857203)) (lf 123710025162911) (lf 3375437)) (node (node (lf 11879456905) (lf 126458467762266) (lf 11879456905) (lf 11879456905)) (node (lf 1026937276964839618) (lf 8191020978444014092300) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1925227) (lf 3489988619)) (node (node (lf 6862900449933387776138) (lf 1130494775867523092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 130305886822541) (lf 738675003700281370) (lf 130305886822541) (lf 130305886822541)) (lf 1728691) (lf 15436177510)) (node (node (lf 95668720124038) (lf 1130514568150859812) (lf 95668720124038) (lf 95668720124038)) (lf 52232775720983) (lf 3244315) (lf 15704342568)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (node (lf 11068262641749675245580) (lf 134703328297002) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 9076798002144061472918) (lf 3326251)) (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (node (lf 1414164371814629402) (lf 6124994647185017716744) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15369789635) (lf 3473755)) (node (node (lf 46732801187861) (lf 1103472077786349576) (lf 46732801187861) (lf 46732801187861)) (node (lf 8486466157489704943750) (lf 7231871351402665394188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177901) (lf 102258474139655)) (node (node (lf 990878240020267148) (lf 1130507970141470742) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040714443) (lf 7969741127546529169444) (lf 16040714443) (lf 16040714443)) (lf 137455329968348) (lf 1053928081825792028))) (node (node (node (lf 1409359877) (lf 1835060) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1130525564072607792) (lf 7449485359) (lf 7449485359)) (lf 122610379350171) (lf 3473717)) (node (node (lf 1187979) (lf 117661435084876) (lf 1187979) (lf 1187979)) (node (lf 1556656) (lf 792708304429465608) (lf 1556656) (lf 1556656)) (lf 9003074083391570215076) (lf 3441003)) (node (node (lf 14429642899) (lf 1130522262853320712) (lf 14429642899) (lf 14429642899)) (node (lf 58829979607107) (lf 8191048004439824875540) (lf 58829979607107) (lf 58829979607107)) (lf 132507192058031) (lf 16106717195)) (node (node (lf 2886000675) (lf 1130512368456482842) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 8781623046772594769956) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 963864884028997672))) (node (node (node (lf 13221798021) (lf 14227767350) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 1130514570432561222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832804045) (lf 3547567)) (node (node (lf 1140957193) (lf 8634058128869695373398) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3219847)) (node (node (lf 50031738707987) (lf 1103489670241091596) (lf 50031738707987) (lf 50031738707987)) (node (lf 8634058124478159274122) (lf 882786895388819476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007267) (lf 16107962503)) (node (node (lf 125355869642914) (lf 1103473179177041956) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510599237843) (lf 7453376426261984362564) (lf 121510599237843) (lf 121510599237843)) (lf 3293455) (lf 14227767336))) (node (node (node (lf 106507) (lf 112162668904506) (lf 106507) (lf 106507)) (node (lf 102266595197074) (lf 7231754255613330292744) (lf 102266595197074) (lf 102266595197074)) (lf 1008928926708908190) (lf 3539277)) (node (node (lf 1812111379) (lf 15302656100) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172895966150788) (lf 6051225687487578062860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098538) (lf 1138728)) (node (node (lf 8043618172539877081226) (lf 1130500273425743892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1062970472097464460) (lf 6125057707475405668378) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974951) (lf 1966091)) (node (node (lf 26940786663461) (lf 1103512761596231716) (lf 26940786663461) (lf 26940786663461)) (lf 122610110882003) (lf 3490077) (lf 11543167020))))) (node (node (node (node (node (lf 548869) (lf 112161729380396) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1130507971215212582) (lf 58827831877675) (lf 58827831877675)) (lf 135804250415303) (lf 3277089)) (node (node (lf 1269899) (lf 1008926175781404730) (lf 1269899) (lf 1269899)) (node (lf 169328347742228) (lf 6051198663690790535176) (lf 169328347742228) (lf 169328347742228)) (lf 123709958095064) (lf 3342673)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (node (lf 98530627489893313900199942) (lf 8781343810401557757964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224444023324234498250) (lf 981879286095626284)) (node (node (lf 18143888187405) (lf 1130514567077117972) (lf 18143888187405) (lf 18143888187405)) (node (lf 647239) (lf 891797393312661530) (lf 647239) (lf 647239)) (lf 7986667575) (lf 774704901304713244))) (node (node (node (lf 1335431) (lf 12482723892) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 138003205521450) (lf 97318390243469) (lf 97318390243469)) (lf 14564384981) (lf 3506477)) (node (node (lf 112711552835717) (lf 14227767368) (lf 112711552835717) (lf 112711552835717)) (node (lf 137451504287898) (lf 693629111553441800) (lf 137451504287898) (lf 137451504287898)) (lf 1876069) (lf 3318163)) (node (node (lf 10537312389) (lf 137997836435464) (lf 10537312389) (lf 10537312389)) (node (lf 4899528713) (lf 909804095509184524) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 1138742)) (node (node (lf 12819095703) (lf 1130514567211335702) (lf 12819095703) (lf 12819095703)) (node (lf 5302231113) (lf 7305766427282834440228) (lf 5302231113) (lf 5302231113)) (lf 7449862207) (lf 117658213859356))) (node (node (node (lf 4630618117) (lf 1966132) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1130514569895690302) (lf 7449468967) (lf 7449468967)) (lf 9224371956933029675162) (lf 3424567)) (node (node (lf 1302667) (lf 125358016593996) (lf 1302667) (lf 1302667)) (node (lf 97322144410151951708749891) (lf 7305703361494888349704) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 13208400242012121219110) (lf 3309935)) (node (node (lf 1237129) (lf 1130484879725854732) (lf 1237129) (lf 1237129)) (node (lf 113813212455107) (lf 891794094777696276) (lf 113813212455107) (lf 113813212455107)) (lf 1080995317645164718) (lf 131955086163979)) (node (node (lf 12013854883) (lf 137999715434528) (lf 12013854883) (lf 12013854883)) (node (lf 14295916691) (lf 8191246172719034187814) (lf 14295916691) (lf 14295916691)) (lf 3260681) (lf 11543085096))) (node (node (node (lf 581639) (lf 14630469686) (lf 581639) (lf 581639)) (node (lf 16174686383) (lf 1103512763877933126) (lf 16174686383) (lf 16174686383)) (lf 6376087639) (lf 3227975)) (node (node (lf 3288473609) (lf 128657222615126) (lf 3288473609) (lf 3288473609)) (node (lf 55531042054213) (lf 666609713483513868) (lf 55531042054213) (lf 55531042054213)) (lf 16175128805) (lf 1105931)) (node (node (lf 87421711769747) (lf 1130525561656688652) (lf 87421711769747) (lf 87421711769747)) (node (lf 1495237412451287052) (lf 7453376399873705295892) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023635) (lf 1053967664244621323)) (node (node (lf 1368103) (lf 1130500274499485732) (lf 1368103) (lf 1368103)) (lf 9003002018649834406084) (lf 3211543) (lf 14630469672)))) (node (node (node (node (lf 548875) (lf 117659287601196) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1130512369261789222) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 135804653068487) (lf 3260711)) (node (node (lf 42333143965709) (lf 119859250413626) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161703) (lf 7231790284410349322248) (lf 65425170161703) (lf 65425170161703)) (lf 6913040483) (lf 3490133)) (node (node (lf 12013723795) (lf 16108044394) (lf 12013723795) (lf 12013723795)) (node (lf 118211393151171) (lf 891789696731185164) (lf 118211393151171) (lf 118211393151171)) (lf 1126030764498763978) (lf 11543085067)) (node (node (lf 86322065875085) (lf 1130488178931875862) (lf 86322065875085) (lf 86322065875085)) (node (lf 6375989323) (lf 108856349114400) (lf 6375989323) (lf 6375989323)) (lf 2056411) (lf 954848888547082268))) (node (node (node (lf 1597579) (lf 13690830900) (lf 1597579) (lf 1597579)) (node (lf 129754184654988) (lf 1103489672657010736) (lf 129754184654988) (lf 129754184654988)) (lf 1794139) (lf 3244337)) (node (node (lf 7527046280383705464964) (lf 1835080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228341815) (lf 882780298318970888) (lf 4228341815) (lf 4228341815)) (lf 1603336999258325028) (lf 3457381)) (node (node (lf 954848892909928580) (lf 1103489669972656136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933166948361) (lf 7969885229540465754124) (lf 48933166948361) (lf 48933166948361)) (lf 7449960495) (lf 1053944574500093959)) (node (node (lf 158331889221648) (lf 1130493676758532122) (lf 158331889221648) (lf 158331889221648)) (node (lf 184723188547600) (lf 8191237164420267802660) (lf 184723188547600) (lf 184723188547600)) (lf 3195139) (lf 8634112140179386712092))) (node (node (node (lf 11074084997) (lf 1035930175722176566) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 1103490773510832196) (lf 16040468655) (lf 16040468655)) (lf 15101305051) (lf 3473723)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (node (lf 15235326147) (lf 7969876220142187741192) (lf 15235326147) (lf 15235326147)) (lf 16577847527) (lf 3424627)) (node (node (lf 1777813) (lf 1103472078054785036) (lf 1777813) (lf 1777813)) (node (lf 129206375243971) (lf 6493992585651732906004) (lf 129206375243971) (lf 129206375243971)) (lf 132507124990128) (lf 123159933182042)) (node (node (lf 55528357437477) (lf 138001460477984) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569923) (lf 909831583300042794) (lf 14698569923) (lf 14698569923)) (lf 3195149) (lf 442408))) (node (node (node (lf 1630343) (lf 131956831207478) (lf 1630343) (lf 1630343)) (node (lf 1080961229026328720) (lf 1130534361910591562) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123710025195727) (lf 3195211)) (node (node (lf 401425) (lf 125358956118106) (lf 401425) (lf 401425)) (node (lf 125908377182403) (lf 7305577262904345001996) (lf 125908377182403) (lf 125908377182403)) (lf 1884388) (lf 10470121500)) (node (node (lf 120409073885339) (lf 137998641659924) (lf 120409073885339) (lf 120409073885339)) (node (lf 121509793849485) (lf 7305658333195195957270) (lf 121509793849485) (lf 121509793849485)) (lf 2056371) (lf 15301959780)) (node (node (lf 88858040197222780681601030) (lf 1130511269615927332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9003002018649834291348) (lf 3326231) (lf 131956831207464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943871886327852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1130534359494672422) (lf 26941055131661) (lf 26941055131661)) (lf 8191327264458147414166) (lf 3195179)) (node (node (lf 81000834017446539126980612) (lf 1080990366889197626) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 8191020976244990836744) (lf 1531963) (lf 1531963)) (lf 7181459523) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 1130485978969063432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035941177349128326) (lf 7453223273088327909388) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726061) (lf 16106553355)) (node (node (lf 86321998758028) (lf 1130494776001740822) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449862223) (lf 891820483057057824) (lf 7449862223) (lf 7449862223)) (lf 2007277) (lf 10469425180))) (node (node (node (lf 7158066364012550996100) (lf 14362001460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 1130514568956166192) (lf 3288719403) (lf 3288719403)) (lf 1558297154224209946) (lf 3375413)) (node (node (lf 385035) (lf 15704342600) (lf 385035) (lf 385035)) (node (lf 12819325087) (lf 7305649318299359805448) (lf 12819325087) (lf 12819325087)) (lf 15369789605) (lf 3424615)) (node (node (lf 10256777044238822162438) (lf 1103492968507588616) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 58829979623499) (lf 6125012668180596998164) (lf 58829979623499) (lf 58829979623499)) (lf 132507192090831) (lf 112155286896647)) (node (node (lf 1335331) (lf 1130507970409906202) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 8191246171619522560036) (lf 6107603027) (lf 6107603027)) (lf 3260675) (lf 94561490010152))) (node (node (node (lf 13221601413) (lf 589878) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1103512763743715396) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3277119)) (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (node (lf 14161633475) (lf 7969885227341442498568) (lf 14161633475) (lf 14161633475)) (lf 16577781927) (lf 3252619)) (node (node (lf 32437539397651) (lf 137998104870924) (lf 32437539397651) (lf 32437539397651)) (node (lf 8634004080183119200394) (lf 6494001592850987663380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1666396739890462770) (lf 14630871130)) (node (node (lf 125905692565667) (lf 138002265882656) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522515988) (lf 7305793455477668479024) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211535) (lf 15032975400))) (node (node (node (lf 79791760605864921497911300) (lf 981886979388538938) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 5534653800828964536328) (lf 3959873587) (lf 3959873587)) (lf 122610245099727) (lf 3440973)) (node (node (lf 96766755176584) (lf 1080992568059969626) (lf 96766755176584) (lf 96766755176584)) (node (lf 954875284410613892) (lf 8781316788803793485836) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076604459) (lf 15033491496)) (node (node (lf 8043492070650799079562) (lf 134700106858516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1062970472097464516) (lf 747682203089240090) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056518695862450) (lf 131957099675659)) (node (node (lf 1035923583015338118) (lf 1103500666968145956) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106488855) (lf 3277083) (lf 1966120)))) (node (node (node (node (lf 1335429) (lf 128654404042796) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 138001863180330) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 9076798001593970114710) (lf 3375405)) (node (node (lf 112710479126669) (lf 16107651130) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414162721943142426) (lf 6493929528659879837704) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15369789603) (lf 3490139)) (node (node (lf 46732801122309) (lf 1130493675550572552) (lf 46732801122309) (lf 46732801122309)) (node (lf 4899528773) (lf 7305658327697637818380) (lf 4899528773) (lf 4899528773)) (lf 15906676941) (lf 102263909990454)) (node (node (lf 120956816359564) (lf 1103489670912180246) (lf 120956816359564) (lf 120956816359564)) (node (lf 14966972615) (lf 882795691481841700) (lf 14966972615) (lf 14966972615)) (lf 974943) (lf 10469572636))) (node (node (node (lf 2483101701) (lf 1035953265466703924) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1130534360165761072) (lf 3154468903) (lf 3154468903)) (lf 121510733373595) (lf 3506485)) (node (node (lf 1187975) (lf 119860458373196) (lf 1187975) (lf 1187975)) (node (lf 1597507) (lf 882780298319052808) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3457387)) (node (node (lf 14429708439) (lf 1103503963624030216) (lf 14429708439) (lf 14429708439)) (node (lf 99739700883462732043010058) (lf 8781343814799604269076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1080995317913796814) (lf 1105992)) (node (node (lf 6644097059) (lf 1130514567479771162) (lf 6644097059) (lf 6644097059)) (node (lf 5839151171) (lf 7305703377987562766374) (lf 5839151171) (lf 5839151171)) (lf 3416479) (lf 981879282806915112))) (node (node (node (lf 1105927) (lf 981902372551442486) (lf 1105927) (lf 1105927)) (node (lf 1369121227842879504) (lf 1103500669249847366) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14832803997) (lf 3457347)) (node (node (lf 2214731789) (lf 119861129461846) (lf 2214731789) (lf 2214731789)) (node (lf 42336097181763) (lf 5682263784414951669772) (lf 42336097181763) (lf 42336097181763)) (lf 135805726941383) (lf 3416479)) (node (node (lf 10404224881745549475850) (lf 1103490769752735756) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1679437) (lf 7231916391796985692180) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 16107962379)) (node (node (lf 1026915284114751620) (lf 1130494776941264932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237829) (lf 7969885260326791331908) (lf 121510599237829) (lf 121510599237829)) (lf 3326223) (lf 981902372551442472))) (node (node (node (lf 221195) (lf 116560715481146) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 7305541231908302716936) (lf 169328347856932) (lf 169328347856932)) (lf 1008928926440472734) (lf 3178833)) (node (node (lf 1812127763) (lf 15436873830) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276964839556) (lf 6125012663782550487052) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1630363545428901930) (lf 94561490010123)) (node (node (lf 1286173) (lf 1130507970007253012) (lf 1286173) (lf 1286173)) (node (lf 8707854107422429315212) (lf 738675004102967322) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974935) (lf 774704900767809564)) (node (node (lf 22542605918217) (lf 1130534359360454692) (lf 22542605918217) (lf 22542605918217)) (lf 119311441748167) (lf 3522845) (lf 8043618180232095678508))))))
set_option maxRecDepth 524288 in
private def p27599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd42c7858d01aa06ac0d3835d133626544c789a71352085427b843110251f0e65589988b7f16fc383470593de247c19189f28c9716343e285290f8516fe0188c7b006a007c2c98251010a08b40f385910b1e16341558c59057202bc05580d50356069c1af817f06ba16fc4cd8999132226a44ca898f134e08f404080eb072e10c410a870518d516fe2c9822d0b1a018c655864b09ee16fc3e6464b8486020451b89f513ae29b410a80eb072e31aa2dfc5910b1e163427b87c50fa61f8c13b8581052619142df864b053a10c44fd8215147932ae4e58a19136628a451280eb047a01fc07f8009872e10c40044c918c0203b40d94c8582fe06ba637c069131b012c03d47078e0e31ba2dcc5b90bd604ca383c98d0e0e164c12b822c98cf08e40328c6a931b32443838213044e28ac51f8081046e26340d581a7034629cc4d589c313b6317c03180eb0176314c50b8c6b01d608044a18cab190926362c8898d1897094415c498d99221c1c1138a3f1456285c0328c4b046e02041098c668287050c4c64c4b989605fc64489c319221c1c1138a3f18a6285c1008943195705344ed81811319313e01e80729897276c63f8251142e313c4a1806501ae32443838227147e03ac51582370102163c0a381af1356180462585ad0baa179405d813518be0fc42408a72989f32443838a2b18fe094450b8227147e08dc6274c9b8db6182a648cc91018e326a648c9690e0e32944ed80df049a01f45158c91193603340d581a7034629cc4d589c30306018c62f8c85017608fc0fa8a16990704cc64185e499371c1c6398ca49923164c3838231145625a465289db01be093403e8c59004e00c40e08c7b142e270c032823f030632444b4870713b600c463d89c3030628ac2c982310382285c11f8065006a037c03e858f0b1a03540d581a706ba29cc4d58a6f18be03fc2188c9a99531b742f94ca78b9e16c430181ae994b164c1174ca38db6198a650c38700ce327e05d85d5193b16b433f83a89937058464cc0bb0be619c636e85d6801305842f985f70b6216e42eb86710176002419f4c978bee1b143384c9582be324e64185f0992303641c18c86991f02ec646cc690c01322e0a18198991316442c78179810e05e2631cc63030602144b447078e0e31be15d8a3e8e0f28ac383821513fe085c4b48055010a31bc4ed8c7d128632240bf8c590155322603080eb046e020463f81ab14e6317c643c0bb190b1754641c5ad190318040d84c7f8b220ae263ec055010a165407881db015600c40a6819918f7068c6244c6f8e0e28ac2ca80c30192034c11a8251049a285c51f8215042e27fc4b48055015605fc4ed8c4f1286076c0a6803118920662627c20101d606bc30385b90c620982405c5eb0d8a183a3ffc13300e61ee62f286db0b81178636e85e08e0f1c1c2c882b90f72313c128824d142e28fc0fe81dd13fd1c1e637858f0e0e1c14515858d0ada158c06081ab034e068c53989ab138603fc3ff8a6f183629a420f83f9101531e637186ca989703e407f8c4a981302246044c778b761842637c5950b1e16342b685630356069c0d18a731386119c2188a6f1836107c244880c8f7316343e285910f7228ac10486f10de60aec6374c75828a0662639c591049a0ae2638c611017616ec2ee4c6d8b22163c6364c6f98ce28fa0eec1dd003e079262dc1bd03dd313e62d8c4e98db04340be4c6b84b602ec3158c698db61752633c58f0b1a03bc12d862b0b5a175405d8385070e31723ffc9c313b6318c62f807f0b22163c2c6843110261ffc10481610be616c42eb8c6581da02ea631c17f0302060c4c6896918c3014c0554c5f8b1e16341c9838f18bb29a460d8a6e98b7164406680cf0571313e62c8c5b04a2093450b8a3f0f8e0804627894298b731642c882b90356069c5398c4f12861ef415d8a3f0402080c50b8c5113fd1ef62c7856d0ac61efc23387bd0f8210a420c4c4f989e01ea62cc59118af030462ac0c30571314e036825118a307040fa4c4f8b2615ac2ad804f00a212f2626c021006a076a625c9c3189316442c78c47810e05f261ecc3d0c9131160e381c90aed18e636f86389887303401b46438dc6190a620c129033130fe2bd83c1084e117c09483e8987b1b8c31b4c3b876e0f5a61cc27303da0a4a367c6cf0aad1a2e36c868a8d331a6437185f8986f10d414e8c358d3e1aa43284c338d1230c637186988d271b8c34942a58b220a92617c5fb0c771b6431d4c2d857a30ae136826701b130a6230809f0335309e2b5855d17d5309622e851f05e20dda611c42318430ed41ea4c1f83860a9a60ec4110816045a2b3c2d10acd306e044839905a20d7260cc25d0c161b6c31542a78b220a9a60bc0c1018a11f260ac06f062e162418a4c138cd2304636285ea89ab0c5c265c4cb09aa15da607c0cb01a200da606c1c3038a15da20bc589082e01bc1cc8316981701bc1cc831498130e6c1ae4c0787460362602c45906f9300e2b28571083130061c283ac8d471b6c3514bff88b20e025fec06917f703d403d4bf980d201ea5fbc3a917eb198c5f9c6db0cfd2fc612785468acf02241cc8354883b10742b3841697df1654246447b927210c44a0447988f6035423c4bed8ada157c5f5c4610b3913fe19b84fe97d311642ce4be7866e10e2370c6e30dc10f1e1e283c7006d) (q (ReplayFast.packedGroup 6 0x5ea323c6471a1a0abc2c688729a33092c62846478c8e34362c68591113933ee13a81cd19f5191e2c6864710e5339e12b82bc8c93341450246478b0209dc673858d1a1a0a74324864d0dc61b6431b864704fe0a4c0e881ed120e242c273890e9a1b16344224d018bba02ea67ac9b718322672673c58d0fe9338613a8280997b09d414e4c7d86ba291a636c27504fd319e5238391149931860d182b898330684636496d810e163c2c8896c92df021c2c78591007600f44ad897f12db041c0c7817a901b09dc157829c900326cc27b89be88f711ec48c47cd846e08e450047c5874611f23dfc393071e34023dec591034e0ae2325c0f119c107960838c7a82cf095c0b38d0504aa16542c68c7f01aa068c2a4864b0332049c3e3814d04ae341412a858d18fe03542a481e50406134c49141e584aa163463f80d50a8a15243de89df09ce07923dec2550b1a31fc06a87bb89a61522325c78d01aa0304063864b0f6e1eec3de818309a627223dec4d313611eee26989528f6f03040638c608c9716542c785930b1a16c405580b10042015c1ae83768b6316c432589470302252a325c187030625b22d8c96f135a06144a641678b2a156c2b685b104aa059c0a8814d07d231fc06081a3033233843c6864b01c203ac4a6464b8556163c2c8864b03fa205440087010ff5192e37987bb0c961edc08e89788e03056c305416782ce007463d8cad0b6209542c8870082cf16c412a859102ce31ec6568701857203bc12a85950ac616342b680d5034e06ac2a487010402245c4a084d1126a107c24483f910191c060d581a70c961ef4514464b84aa08e4032858d18ce0e0c2a484bf183233320b3c5b104aa03bc11c81e700ca163c2c68031005600cc38080c101aa06ac2a4835d097e059c0d180ab195a076c6868cbd0b1e16343df87c518d60cec6734167805600cc2c7858d01aa0d74018823903ce01940b38cad03b634343df87c518d60cec32547018b621bc612a8c7e8c97339c512460b84ea33ea2dcc5b90a6116c6325870101de192c383860b0472019437889990b6204cc2f586c50bb60e2c05d46f181de1bc4383453180ca176c30780bb0a6207ca378c1bd1a31192e383823903ce163c2b585630b1a1f3432587c50de61bc42728cf501d6306c27b89d68f9b08e403281fd040207a40778d19124e278c63e87cd12ad346e1068671817619c430b4d19810208e40328cb304be14b4315820d0c2b1b6c30a47cd80fa1f3268bc58f0b1a289460d8a229a2b019467ec23d0b5b02ec2ea85ad19f9344e0de84c303e5344636b860c9a1f04cc4cc4d0d83fa080448f460b834e03bc6368cad0c16272c0a38145124e25e40d98c4f1a171814683c6d70b89182e0a381450c1616b42e086010366246c627896e8c17019411e85d50c1602ec1c883951a0e08042988ccc9a0f163c2c68939183624d2627c0650402313a682c707047a00241c58d071a1234140d38c6d136227240a38145124625d40308181190d34160048d091a0e3412684c0811401341e07589c89a0b00244cb80630e0e0e2c11e80bb0baa16b430081b31391340e27b8a109a03284460d8a0e99ff018c05d8cb7027533f6315826099f709fc61e829c99f31b8c3244cf781aa0ae267ac0eb139533ce50884c314b933c62c7858d136226fc2618c1b137933be2558c798aae31e43554ced80aa02aa675c6dd0c2d33a60328ccc998f0e7c6634ce7942224e466680e7183133962ea86db0b99338e02b80ae99c3021402580aa99bf16546454cdd87220e5452e4cb18cda16f605d85bd0bbd16ee30586110b5a16ec2e0866b1961336e2ec80ba8b6b02ec2ea85d90b5a16d42e08667196332c403b4cd98582335e05d83090bb2335636b866699a701940338a0e99a316b42ea80ba999f0e6c2404ccd837a07c2665c2c519930fe41864cc78b1e10442404cc58b1e16341c88395198728dc60d8a34998313dc1628431068931b60438c6c997f306c53249e780c632d22d8c0f901fe31ec4d940098e0e00242d8495980e6000c09947cd81de0e2c65946f18b1a1f14378852d18d5173e049825b0b9e1b74316478980c604ca2d8cca504a201b42ca85910b1e163415c81f5018e03540d581a3006a06dc0e0819b06ba1f342d889cd136a25644f38a19147a28dc0c1843104321e222d8c063195a32f465f85b1042a085c4a84cbf847a275c4b189bf14da03ac0c18397192d32f62ca819b0b1e255c4f189b313962894514821b030610c43c447cd834e031c3e68998801309440368c51001132ee65b80ba996b32d405d4cb98dae17a265bc5e90dae176265ac5b90bb532ce05d85dd04be18ce2dd86329963001c1844caf89ee269a656c07f010226ca655c6db0bc9325e0318c8698d3018c01f80e513df01cc409c0bb0fa731a42e0400980121f0e12885bf80da07d2004c593010a08b438385950b1e163400f8031006a31ec2df87e3018203540d580af01560d740cc835f02fe00240d387c2801300c463d81b70b2608b404082430fa6018c0048813136a28f451b80ff072e10c427b8343192e05824d7c6c50bed204e10182150b62053449c45b1848602042c7858d072213dc409820d0c2e16c42eb80bb01d626b421889d88013279c4d789c713f627d407f80eb00111f8e1288c7e8fa7164c128822d0b220ae43e6c03118f6) (ReplayFast.packedGroup 6 0x21bc07f8d35190617a40bf81830dae195415e82b30532255c67689e290df07d40698cad0182018432389b5136609bc0de854b13860e2c27b80bb19e2176468881f290cb277c4ba8ccb0ac607d406a80d30b1e15ac2c688650c8e26d44d9826b0a8a270c40084f7183633c4272886e90cb0914030858f01fe34d464185e90dae195415e826b0566056c43249df92ea07d403089b1140e34d42f486d70caa28041208299056525d60fa80e51a9e26c4503807f1aaa254c6a9817f030225d43db82131402090414c82bd19da277c0dd820b0c2e1b7430181b29aa707d44d880e51aa535560fa89b101ca060c6a9cc950532280264ac0ff00fe32526a7c1f501ca035406680610b2a0a344db8d5300fe03fc6a7817f0332066c0d78053057a181430386d70d8a286c2d985c50bd2176c342823f026a02ec1f88d5d00ea005c18182bf1aa9357606080c7007e01044f58a41044e02bc1af836d1802291a6a7c1f5051a26dc03f8d5301ca04c406080c700c234f46ae8039007600fc020895b13d6290405580ad19da084c1b68d4f148e080411c838518d5357e40980789abb07d44db80ff00fe039406a80cd018e01842c7858d00ea170436d85ab0bca005c09a82bf07e20d7452382c51aab0c545224d53837a286a69ec13103ea06b419383311a7a29142008a489a7b03540668327065a291452082c9062934860a7848c9997039410082390ffd331625f854894170354069858d143206f411f80bb03e6331425f8549147d25b606a80d30b1a0e341c88a6514e60cd6270854883eb25b40d28335142a28a40aa864701aa034c06680c70b1e16340fa80350a560d7453989f589ee29b24b6c33513ea280419a87bf12da068c5038d3d02aa191c06a80d300c2163404082410176176436b86671416284427b8a170a9212fc66584d1141d282e19a87bf12da035406380610b1e163460d835d141e0afc16583f9060e0c8c50547bf8b1e16343df49f5871225b40d18d210cce19a436b86c50bb217ac4fa8a1b1aa6090c2958a4c93eb348433386d70bb201844fa89cb01ca3554041852b017635661248a2a93eb348433386d70bb2018404082410e0b03a405d407181aa031c03080710b1e16344fa8c1b06ba27cc15f82cb07f21c141834d219a4235560d180d501a6033406380610b1e16342c881f5006200d40bd835d02fe275c5238a2501ca02041208c869a4325b40aa864701a603340308d2109ee07ec25f84d91996288a690c96d01a6033403081fb097e332c29584d914d132161918308932b12fc0fb496d983206944d481a3133a0cd44cb8d210a570354069858d0f750cd60d281a31832035406980610b1a0cd42958991133a26a407282451ab6357405d85d90dae18344cc81bd03e612fc2a48d2092b3068c15e452b932a14ac07280ef139914ae4ca833502aa191c0d280d501a601844ac8201139a286429586c51909256619a896d048a1ffe03089590d4e18440f78011000a1ffa4acc0610b9217b44ac4d4d872e317a4b6c3350346031c030858f0b2225bc4e780e500e617042e286db0dae1794302896c991b275c60d89d4990b181c2f58c84932b03a44ca8c8d034a28a46a6854b1991353606a80d30b1a1514664c5a71455323619a81550c8e069406a80d300c2163429586c50bd6181c64289d90b4e35044ed4c85818e01842c7859112d9265619a81550c8e06940d180d501a6031c030858f0b22273c0728a1b0a561b142f5860712db04cc0d780f91aa90cd60aa8647034a068c06a80d3018e01842c7858d066a0a346ac89cf149608040f581ed01ca28b450d808112da1514526839709ee02ec52385d918360d7436b8a45057e199c664496d8a9629341cb896b817632340d9433583460af460c896d129200ec0d289a91ab6068c4ce8245132203940308d5d0176175c36e85af0baa1b6c30085c10b9a055432380c70b1e164403981e9066a32140bd43359832264406a80c70b1e163401980f9020e0d7400b896b134e0cd40c3809492db30640d289a91ab6068c4ce8245132203940308d5d0176175436d86010b8225b44b5803d00e607fc4ca8d4d19d9357604089989ab7163c2c6838f0726269c60d89a49ab3068c030828d12de273c07280730b821b6c2ea85e51aa6355e11f8a1a9aab05fc0bd4d538346273c07281a5149601842c7858d1aa625fc07d813507f2291460d8a4701060e3c05d4d538346273c07281a5149601844b6895b00fa35461c480ba9a9f28b4146899a9a9b05fc60c8d4b835e2642295c23f037a02042c685db0c1e02ec0f984bf0a56152462f8a729a9303fc0408299051a057c69a8cb90be9351e2a585409a8b270c14c8a2a9a870d7451b466d8cb619b26a0c54b0a89339667280ba9a7f175c05d4bf381760ebc5f985d49a7b03944e44d3b94320a645164d0b9a1606ba69cc29902bd25f601d803d12e6251c676897c9a6f341c2e84d3581fe04ca68cc06d1a3134ce040820a9a633124083819e9a1b021c2ca858f0b22007402c80551a19320e03080e5190534be65c86049a5b1b1430d4d278b2a163c6934d2b8bca1b6c30081b29a53199c18445d38d0e196c2e94d27891a11e2692c147123133b604280f3044e33b22dec5bd0d0d348e4d48d218b4e26aa68fc24b03e9184e36486128fa702ec3e980749a3b00740258d0d833e))) (q (q (ReplayFast.packedGroup 6 0x16344d48431134e0d746b482cb134133064a883870a5607d465680610262069c6a78a1b149a090c05d85d70dba19bc6ba8cc1148d35d60fa81e9195a0e1c03089510a56293450d82430176035406980cd018e163c2c6835d1ad20b2c520415782ae31f246ec243133228a41fc852f11b931f663e8d6f857635426b0c0611ac22644691c3f9026931f60bf8951070e14ac6a881f5195a018450d8a4d139e090c0c08183017625fc4ad85d719da1edc36e89eb042616bc30b8c7c92a30e1c29581f5195a01846ac80bb12a2271a628ccad18a2059407f8d2298a3351414c89ff8b4e28a2038c1f5195a082c10781bb13fe27ec27b8070938f0e1c29581e903ea035406980cd018e163c2c68d6d06ba35a416589b892a307d4656838700c214ac6ac80bb0baa1b6c300895113be25440fa8cad070e01842958d590176175c36e85f30532271c0af49df835e272a4bec9cb030225e24a8c95103ea32b41c380610a56356405d85d70dba17cc4be829902ca271e00983271add25f60bf81f5195a0e1c030852b1ab202ec2ea86db0b8235444e583270306255c67689e3007e01d24a8c17f03ea32b41c380610a56356405d85d70dba185c6a8825702b631444e38d75000a00fc4be89e312a2277c1054d7583ea32b41c380610a5635646b9c0bb0baa1b6c2e0832700e91efe0dd87be9ae3018409a49c78306272c4e381bb0432082a628c1e901a603346284d6f83ea07a4656838700c214ac6ac80bb0bb21b5c33380d3019a0c2425f81fa9adb07d46b5c6471002270a1a2c4f7068935661208d589ad3176436b8667057e00d40308323132a0c226b3c3f11acb03fc09a4d6386ba28926b0cd4313b135766838682982701841fc813518260c2a19ac58d0669356e1208299002600540b2833d042116d603085b49aab306c5364d5387f233fa63eca1b03ea32b406a80c700c2163c2c6803f0376005c10682bf09ee31f26a8c1e901aa034c2c68d510a8a002415e4d518b2614ac2a74cdd99ba29a41c68a6e9a9f292c0d4899c9a53018401f820300e614c62e286d70c5e0982295c52b03d307a40d382bd1a0a14c2662ccad136606f42f24cbf89a228d2642cd05136931c619383ae98bf0a64443453183d2069c298899b9336091c1248a069337285c1228a4c8a6303a40f481a70a62266c50b89db149a29cc51581f5138601fc0308c5f0176175c36e86170be6035406080c70b1e163414c81bd0416084c6318163086229bc60d835906ba29a41af82cb14b20c8c650499b81d207a40d3853103ea163c2c685a1142a292c4e08a290532266c1c88395135b32fc536499b945206f40fa89c100fe035406380610b1e163405d85d70bb21b7436b86170cce084427b8a6d18360d7453282bf0596130c6428a54931f0c9c1d445dd89ee222a0f4c1e90bba26622f2cc7103e117760f485311352356c4cb85e503ea263c03f80d501a601842c6823f198a26ac2a484bf133607c430886a70bba26b24cdc2011a0a266a662c1e90a6216844d449ad817603944c8453183d207d42c68591035606a44ce898f132e14c4100899b13320a6468289ab135a07b42948850935b07a40d489970a6208044cd8d0503ea263c0d5899d13320a642f2807f048a26440728061135a32364d5858f0ad6158c2c685910422225430b84e50dba306c2eb89a7072202ea4d6c1a903d2265c2988201133634144d581f5131e06ac4ce899900fe09144c880e501aa031c030858f0b1a13dc29689a70176306c1ae85d9134a0afc36b83271a5114c60f481a9132e17940fa898f00fe06ac4ce82451322039406a80d300c2163c2c6853103e212fc2a489ab0986269460d89a7072202ec2eb86dd0c2e266414c84f7042117960de89988a6306ac15e81a903d2264407281f5131e01fc4cb81ab133a091403086110d4e177405d860d0dae186406a80d30b1a26640de8299042214b46a089aa83d307a42f285311a9d195e2c7858d07220e54646465585560af2298c1f5135a0a3412280d501a601842c6807f01d2272c0de82990566195432b86d70d8a183429881f3198a276a6a7c1e9139e07a46a189d90bca353c6a8823f139535460fa89ad00fe035406980610b1a0aec4e680e71aa2276c2a484bf04c218bc36b860d199a272a6a8c9cd072e34526a7c201057627326a1c1ab139d342636f86cd8d9a155a437c1bd05321efe109820a8bcb27240f4c06101ca17940d581e9142a1efc4378d05142e2804684824312d5341606a80d3141716346a0486f8bca06ac0f480d501a616345028d050a92285409885950ac615b42688489141e107c1fc8327115107a60d580e503ea035406380610b1e163443782bb1a6a181430386d70d8a16cc2e285e90c1a176c3188a0b00e608040f581e9136a28f403f80ff0176005c1c782bf1a85282e07280610002000c09a8a0b040207ac6a88a3c94170fc406a80cd00c2282c50c8a3d047e33341fc84bf063628d2505c0e5141534d607281b2941708e413049df84261eda4bac8650b8a1b5c30281b290df07d4665886f057626d2437cccb01ca018403f8d350bd61b142ed860f0576282a432c06103fe00fc03945e581ca07d4030897513be332c43289b7145a03fc69a8c830bca05fc0c186db1a7a256c2e0807519da00fc4f5486592ea277c66580e500c209143ff81ff10ca) (ReplayFast.packedGroup 6 0xe8452e83270f7a082c3ce815f12c7000c03a47bd80c206dc00a81bd06122654508479d82fe16542c982130f3a02ac058805706ed1e761c4896301220ea20f4c43103d2345a011c0230f3a09544d08a4a8f3b01c42c889a103eb0ae4525415d80520362011c02300fe163c2c6897f01120e741ac835f02ba08d412a81f511b905762c9858d12fe02242c7839d06b216541ae82cb07020084014803506be306c01184310f7a057403885450a92036425f80a101e6027c27381df138e1e744efc8dd13e628d40b3c21502cd271e68b899907260c9c609497f804610c40388591148e25b612a82b8804710c42c7858d053225b4011802901a2358a3dec97f13421ef452549a1853228a24bfc06b12da25fc3de88dc92ff10c4035896d12fe163c2c6898b01120e741ac835f134208d43db49a18b261634218898b0112163c1ce83590b2a0d74165838106be01ac03880d9013e1e760ad83270f6e08243ce498b8f7a291a4bfca1b0f7b09543de496d853221dc14c81e9886201c42ca858f0b2616345128089073a0d641ae835f05960e040f487b780fe07d60748327194107a611a823b01b203cc50c41578bb2341c03b407181d207a40fa80d501a6163c2c6815700e226f460d83351ad914ae2d08a4a80e301c40ab81f503d232b406a80d300c2163c2c6859112da06ac0d48c970a561edc62e8c1b12fe262c2f986dd0bae02ec6498c670532222c64a852d13b5262e0b0816301fe0a644ce497f81a603540f481570356325c0fa8cad00c226844ef80ba8f6f14ac4b681ab00e2055c2c7858d0b22262c3db897f1836319c14c888b0a5a271a4bfc38b14d11ede4c5852b01a603540f4815712da06ac64b81a900e235440fa8cad018201842c7858d017617542eb86db0dba17042f986170cde33043db8c1b12fe03fc0b28299148e34f41a28d39800e01d24bfc99d134e356c1a247b7948a0a643db496d83d225b406980d502ae35bc64b496d8a5607a46a8815712da01c40fa8cad00c202ec15d85d70dba19bc30b85f3195a163c2c681ad12fe058c0b0801318fa0a645228a4d18360d145234c7d943627d66648a2892ff0304063858f0b1a05fc63e8cc113ea29144e78c1b0302060c523897f12b613dc029834306be02b24fac58f0b1a164414c87b71116306c2d389f49983276c5268c630532084c0b28011041531f60a2897c8bbf177c05d47bf935210c44d3465794e610c44a8407182ae07a406a80d30b1e163403881ab03521efc64b8c7d1982317460d833518ce0a646498c950cad324e4d58391134d31760d481ab02ae07d465689d519263172660ca23066a268264bcc970482090c52283351499325e50d8a23066a356263ec7bf00e206a40d5815703ea07a465680d501a601842c7858d0176175c36e85f30c2e317460d833513be31f40af801101fe084465789aa98fb01c43df89df0baa1b6c30081ab053206c44e749df8baa1b6c30089de98bb26945118a4501fe34e23dfc7bf0a56317232bc65713b531760ab838b138f0e144a849a19a2e0e4451547bf80e206ac29587bf129b35646b447bf80e214ac0ad817f02ae35440fa8cad0182031c030858f0b1a02ec2ea85d70db61b7430085f30c2e19bc4c587b7183606cc4ed8d4313ae356c27b8341041e0d7c0488213016225323dbc17f13aa06040c1898512c233b43db87bf13e5262e0f4815701a6033451184d903f501c60ab81f503d232b4030887712da26840d6852b0e0e090c05d85d50db61804038898b035e27624c5c07103d2055c43b81f5134206b42958707048625b4656858f0b1a10c44c58c1b13ae325c4d3498b82ae07d465689d5192e2692038c1f503d232b40ab896d00c221dc4d081ad0a561c1c12180bb0bae1b7430b858f0b1a05fc0ad807113162992038c15b02fe07d40f48cad1aa2055c4b6806110ee26840d6852b0e0e090c05d85d90dae17a433385d70dba185c2c7858d0862271c60d89d7134e06040c1898712c633b43db821300e1271e0ac89a508ce35c24d0c1e902ae25b443b81f5195a01842c7858d034e237414c82410176271c2eb86dd0be6185c295815f002208444d08a6514e6306c4fa49a182ae26824b6c0d501a6163c2c68c5d1a9a29944b68d5498bb0cd41c48a64938f05fc0ab8877034e2374120829903ea32b4030858f0b1a02ec2eb86dd0c2e14ac4e38a6514e6262e4ec8c1b0302060c536898b12ce13dc3db8213041d271e46e89a18862169c4a8c58f0b1a317246ec58f0b1a29145258c1b0862291a43bcd17086228a20abc1f5195a0184295838702ae270c4d989c7048602ea0abc58f02ae164446e832710ed23760ab8cc112a223744d081ab1a8632544ce49a199820e1c29581f5195a01840d68707134202ec1218d6101fe26624d0c8dd1a9e03fc4d048dd82b231f20abc157198225441c3852b03ea32b40308d771a9602ec6ba83010b1e158c2c6856d083e06b446e87069a9733040fa8cad0baa175c36d86dd0c0217cc0b080ff1a9535de0ab8cc112a20e1c29581f5195a01840ae8d4f017635846bac1ab1ad3286c1218a4c9ac307d406a80c700c2163c2c681ad0e0e090c4cc8a2907f210c46b88a250bd60d7436282bf059619a41838323143d353e2ec86d70bd2175436d8601198225440d78d60934333041c381e901aa034c06680c70b1e)) (q (ReplayFast.packedGroup 6 0x14b41008a6f0b6a28da649c3851827168c6098249048201fc03080bb0bb21b5c2f4802300e2163c639848107e232546608c93194206dc52e8cc7134d33062c687ba992b163c0388c7309020fc40308d65192932fe1258a0a9943008c124824100fe018405d85d90dae17a42eb86dd0c2e175436d867f0532324c0de8211066e300264ec061097e17941008cbe992b29a466389aa836f01fc0db4c73873e0e8c5344c7180c234e2609c2490482259e03f898a8493008c1248a1f12cd2fde1c58950943f0ccc1c38d1692cf163c1cd80890b1a0d7416582bf06b20d7c1998d17143e259c1918bf68493304c1c58c130492008c03f807100c2163c05d85d50bb21b6c36b867f0bd231c45118cc7073e31cc4cc496780e201842c78966992701c4030858f141e331c1cf899718e7359c2404c678426096a4b3c48107e2259a62ec5950b1e0e7c625c48103d211f251ec24900fe018405d85d90dae199c038858f144a28046258a23198e0e7c51e89989897130c1074c138046271c5154a3d890203fc14683f119fd271e2c683a3138e1eee12987ba938f01c444d89f3138e28f46638a01143226641008a55851a1ffa51ec387070a29724f9c23b048a28124e3c07100fe018405d85d90dae199c4e38a230b1e0e8c24083f100fe331c50081b71331271e2c78071074612041f88061144a0b144b3c327060d226e1d185b58b1a093c6a041e9880212320dbc0ff051a33fa011c58f0b1a008c0f489c71836299462e80e9036e292c53980710b2227cc121839500fe01840de89d50986312c2f241b781d201fc14c8a730486304c2c6858f183629941ca8061017617542ec86db0dae17043338c67036e28f42da85930b1a16442a78529113516d603080bb0bb21b5c33385d70dba185c2da83090406005416089fb041629540e084bb00ba084c0ef41b78b1a163c60d8c1314e629941ca824300c202ec2ea86db0b82176436b866718ce01b42eb86dd0c2e19fc12589670f3a12fc0fb81b70a5208424b3c0890b1e16344b34c6794e629941ca8061142a130c69c830898bb07a45144c4b840228f2609c58d0b1e306c1938a64938f03a44e34a4d942a29cc2b585630b1a164453284e513bf130c44a49c7804607a45398a6d072201c42c889c71496277c4f9cc4b1429277e01181e914e601fc4ea8879147927560388c72938f008c0f489958b4629ca4c5c0610f6f02ec2ea86db0cfe31c20f4c0e90046353403f87b7132a21dc12180610176176436b86670baa1b6c33f860103d216342c78c1b131606cc4ea4995804607a43db807f0b4e26524d0c2cb01e60e024cac0e90482353403080bb0baa176436d86d70cfe199c2c6858f183629a46a6898a82bb05741ae498b80c20c9c044858f0b1a119c183896787520afc1af835a8f6f01c42c889670f6e312c50d497f8176175436d867f075921de3838a4c8f6f259c50d897f004628ac500824710ee07a4044858f0b1a035c1ac835f0f6d259e0118cc883eb00ec04b41e9804610c45378d4d00fe03a40fa81e9148e09441268a11146e21e61008d148f7b080413041f58862008c53780710b22169c15c8a4683d310c40abc5a714dd008e2c7858d03d2008c0448c1b073a0d641ae8a6506be0afc1658a5500820c8c03f806101d20e1c0fa8235049e094c51e8a150402055a0fac38701d216342a484bf07562fd43ce402383d229b403f806101d20e140118235049e094c51e85ad1429008e0f48023145207a453680710b221ef40fa420f870a0184162820e8f7b16342a484bf070a03a403f8061048202ec2eb85d90dba1b5c2f986170cce356c3ce84d114c91e76030820f864e0c22011c1e914da008c4bf8a4a804707a41d08a65064e0314065838501d2008c03f80611452090405d85d50bae1b6c36e867f0c2e0eac1af833706c20d8c1078a5512ce084c67141e983d2094c127823501ae0324218807f0b1e16343ce8c1b06b20d741af82cb0f79055e0ab80ba8f7b01fc03080e907121edc05d8a510baa0cb464e479d80c228dc50880e9134107a60f4802300e216542c785930b1a1e743de85450a92262c0448c1b06b20d7401a802900420b2c06c8381014203cc24484e703be277c193859110f1262e0f48431148e25fe0388c7e8f7b008c0f484310b2a158c2c8856d07420e7452e898b083e1efc1fc848911051e7621880710b1e16343ce85450a922894044835906ba0d7c68b802918561edc50c84d30f991e761ce8a2483d301c42ca858f0b2616340f482410f3a022460d839d06b20d742a2854906be00d40148021059603641c080db014203cc27381df0f6e27cc6948a348f3b07a4120897f0862008c03f80610b1a1efc07f80e9071202ec2ea85d70bb21b6c36e86d70cfe17cc30b86670c1a057c3ce8549097e265452e833514220a340de81f28f3b0e2407480cb01a203141d08a5d064e1ef43ce820a83d310c42c7858d144a07a4044839d00520d724bfc06b004601fc03880610b2a163c2c9858d03d209044bf808918360e741ac835d01b215241af82cb01b60e0407984d30f6e283c51a89a1871216b610085ac92ff10c403f80610b1a03a41c480bb0baa1b6c33f897f0a9226542688a5c932b0e240748c7092ff01fc21880e900c20e2405d85d90dae199c2eb86dd0c2e17cc2ea86db0cfe170403580cb018a) (ReplayFast.packedGroup 6 0x120423e8c951826258414c888b09ee317452e496187e2018451184111aca26622eec58f0b1a16445328a2914e6306c14c85dd14d923ce479896118e11ede158807f00c2259c4a687b692cf32fc0f4496188ca169c6a8474186c61d02479c1e90496282c158c1e9049601c42c882b905611fce2c78591110d14ae13580ae85631fcc15888f3148a21dc1cf852a91e707a4158894d00fe018405d87f30046163c2c6859114b2169c4088299111613dc294888909b229941cd8a5c902328a41cf8a228fe70ac44a6896685630e8c1d082b10ea729142d28a64856301fc03082b101760e8c011820880f3018403c42098b2a122410442b1873a07a4125858d1a721d4a104c58f0b1a164444388eb04120ac450d47538bb21b5c33385d70dba17cc107879d1a2a291a0f4c2bb03d11d4611f8c5a84cb21dc503858f0ad6158c2c685910602130c27287510ea623c444480d911e6286c132820710210d162c68d3883d30d140f48a0712c201fc03880610b1e27fc24085b507e2266c65083270fe6258a4ffc02300fe0e7c1d1839b148a21dc52384c3058a083c520866510df1b7433741e983d20d161c1838707160e142da895083d3258403885950b1e21bc240847d0b6a266c0f4858f00e212041f885b500fe018405d85d90dae199c4b185d70dba19bc30b85f30baa1b6c33f858d141e29a40db89a5080a298419883a906be0d1452e897d81120d621a2c02300fe35841a28a2292c701841938d3c90df2584011807f00c20e7c1d1839b133602ec2eb86dd0cde21bc5078a11142e0b146aa486f80fe018405d85d70dba19bc30b839b073e008c4b1832718e62974437834309ee288a4b1c3a3073601fc03080bb0bae1b742f985d50db617040118963147a28aa4b0c02300fe01842c7858d12fa25845388a51140e29140378c1b148e16d44cd8877017617542eb85d90db61b7436b85c10be619bc2f48a41057e004c4ff8331062a29241f88409026a2672538c58f0b1a0e241c289ac94a325844be85b5133629446ab858d0b1e306c03f80610176175c36e866f004635a41988a7113ea356c6a84a7180de01fc03080bb0bae1b742f98023057e004c18a816507e20a640db8a2b0b4e29c40a589a89ad3175c36e85f30baa1b6c2e0802300fe01844fa89638532258c0b24d6781e603626b1c0610176175436d85c100ee00142f2496192fa25845258a45074231c62d0887694830d1450d49ff8b1a163c60d8a47004601fc03085950b260afc0038013058601dc0b08a4103fe05fc4f584bb00ba33b41be82f892c30e0c4be802300fe01842c7858d12c2266c05d85d70dba19bc5288c1b14b231c44ff8d5b868a169c5364c7192fa01840118961070601fc4cd80bb14b2294403885d70dba17cc6ab8c710662176436b860d01a20afc009801502ca356c1f88319097e0abc0f94d5b870606dc2d389a914e210246944a598bae1b7430b85f300fe25445158d5b14b1355e50a85a7142d31c62c6858f1836175c36e866f18e229642d38383004601fc6ab4a598bae1b7433785f307060314065802300fe2544515833f05320d7c1b0836302c629644b4817f00ae02b26abca6d068a28a2638c5d50db617046384a5194ca169c5344961870601fc1ce83a114ba283c12280bb0bae1b742f986170cde21bc6ab833e90df091406280cb00fe0d7c1b0836314a2258402b8a2310de02ba6b0c07f1aaf356c511497d92fa16d44cd838712cd35561a28a009aa3165424480230b1e164462f8a2a9a7b0c04183830b057e0b144c58cf314dd25f6193838700fe01844be8a071a7a266c5f94d3d81ae0e1c03f80610b1a0e745238c511a72083a628c6670dae17646ab80ba92fb0e1c03f80611a7a266c05d85d70dba17cc6a883f118a20344011807112f9314603f80610176175c36e85f3004605546284d518bb21b5c33385d50db617041938387049301841244d3d870e01fc0308d3d0176353e1208d4b848a280269ec39d01ae0e1c2c685d70bb21b7436b85f30cce34543ce8d39897e351a694c0d112fb050403f80f9020a05940b0829912f93456011807f00260b140b282991449008e074802299c710a420d47ef8b26153c2b585630b1a283c3f78a3499432914663899d01fe324e05d8cb702691bc603886f097ef02ec2ea85d90db61b5c2e08667049301d400383068047163c0118071049211f4240859517eb10a4246498b8b1e16343ffc08906b91fce5fa83ae8fdf139410087ef0a521fca124c07101ae16441248023073e1ffc15c8a448fff0e0c03f824900460e8c43b87ff0486262a44bc591112d263e11e824714091ffe06b824900e2164415c8a1a8f770a3427b8850849303a412443b180da092c06c424980461ffc199839b0492263c1d885c58b1a0e2c3dd8950876302242c7858d00460e6c1ae82cb183629441ac835f141e2fdc2da8a3504020104030832d00ee171436b868307612fde1998bf6931f0e1c124c58f00461ffc1cd80890b1a0d74165835906be306c124824100fe018405d85d50db619fc4c78a51065a0ea2609c0890b1e16341ae82cb00520d642c9824b01b203cc5ff47ff84920a64011807f00e201842c78c13070612041f883871926297466389a701fe04d42f586c50c361ffc19a838b14dd0cd612983348fff269c1c18241142206f414682110ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x8c038858f0b1a1bc4044835d006631242e246f18a560c0466e802313360404323807100c2163c2c880e90de2021c60c817d01f227d43a980810176176436b86670bd2258c3e983f9195d1bc6074830119ba008c4e189b1137e130c27c466f8b2a163c2c886f08bbb008c6b5410181a2032c29580710b1e1644080866f0f7a1772337c1010a56266c0748383019601c4030858f0b1a16442ee8c1902fa03e433783331836345c50789a501020a3465a466f8706008c32380610cde020405d85d90dae17a43e984f714221edc4d347d380c226ac3db8a168cdf0e0c0308a2514022664041828d017632dc68745dd8046191c2c7858d137a270c60d88008203035c06880cb0a5601c42c785910bba05f401881071ab204040fb84bf0cde0e6c19380e90706018427c8a25130e020401e87d28cdf14ac33785dc82031644065858f00e205f407c8c190cde0e6c08045b989ee2662080cd5901d20e0c011864700c216e432480810176176436b85e90202018426189ab0f6f0a3409945b981d20e0c03084f914de284451285b9134d19be18085910b1a032c2c7807102fa3564019832701d20e0c03083a506b60d7c3378c7c8ea735640308a73145228544d485b9810206f414685b88cdf020464f46499456130c50045dd8046270c3238801073616b22e2c9c30b5b169c4e0452b804601c42ca858f0b22093c074852b136e021c644817d004a041c2ee802319ea26dc4b7806107060e741d183a1148e292c52282c50c9114ae2da852b00460e841c180d1019603a403880610b1e164451189bd0102090460c817d0176269407c85d90dae17a409987e5051a283a295c02307460e841ce83830196171407480710b1e158c2c8856d0a5628944df8a6d0102090460c817d134e107c07c83f911020abc67f452b8cde0e8c1c180d1019603a4127807100c2163c2c8852b183205f401880f903ee12fc10784f90cd209043628a29133217ac691452b80460e0c06280cb01d2093c2c689b3048216b427c835f06c20d8c25f89b91296150402b852a8cdf008c1d1839d0706032c07480710b1e16443378a11144a26fc536824501021d4a337c3831a9e03a4127858d1a7213e22e2c0e9049e008c03885950b1e16442e289b7010e32240be8025020e17740118cf5136e25bc323806107060e741d183a1148e292c3378a448de3021c644817d004a041c2eec6f101b1171607485b507460e841ce838301a2032c2ee82410102018405d85d90dae17a43db85c50fcb008c038858f0b2226f43dec17d0062347a2e2c02300e201842c785910b8a26fc5368c1902fa269c07c8d228f6f177404082410706018405d85d70dba16bc1d0839d01961edc04080230c8e01c4030858f0b2226f45078a5d02fa06f419e80f9020e005c01e89848f6f008c1d1839d0706032c038858f0b2217144df8a6d14221d4e60c817d134e03e4366c28d1aa5177601180710b2a163c2c880e90bba26cc3db8087191205f408386cd07621bc6079819e8d9b008c4d98c191332163c2c8808700e205f40838979007a191c030839d07460e845128a29144619be19e8649864e0fe403a83070c57328c2e045dd8b6a03a41ce83a11402288c5128245070617160118647066e16b6041832700c2327a27cc061010632c410742b1940e21dc2c7856b0ac616342728a45098623c2011c0e9004507a62c7858d1359058e1f884808203340c50b402383d2008c038858f0b1a16440808383070e0e2c1c28a7112a2171437881630562306c6638a47142213e44e342b1870e0e14011858f0b22283c5228a5d04020ac450f44f9934e0d0e14c828d1099058e2c7858d198504060f480230b1e164c080854f02c600241a187e5040219221a1c7bd03d204040b180090e0e1fbc2c9854f143216342c78c1b146e008c47b416383d2164c080854f0f7a008c03f807100c2163c2c88163129a13e405d85d90dae17a41a185a7111a177414c896109010d0e08080230f7a07a42c9854f09f205541a1416383d2164c080854f0f7a008c0b184f98b1e163443b8a451436306c4b3416383d2164c080854f0f7a008c0aa8163073e17742d383439a8a23ca0b1c58f0b22288c14c888c820713dc50d410180e216444b687bd020233041d183a10ea504063de84f90b5a07a4011807f00c2163c2c68101148a281c60d82010472291c50d80bb037a175c64e86dd0a9217cc33780c9018631ac1098217042a256c4f58055015e02ac1af817f0686081c0b141018f7a13e429381e9004601fc030858f0b1a164411d80bb0bae1b742f9862b0532222c0b28011020604043668889092615f4262898f9a121ad2366c4d1193a283a315c7bd09f208ec31545ad80fe01841d08a0f148a09142d644f98a4e07a4011807f00c2163c2c68591145a28d460d83a1146e0cd450c8d3b140a27cc0de888b193a02ec27c88890bae15f436e84c50be61ad40b286df0206040436647bd864e008c2c788ac8c5701fc03080bb0baa1b6c31587bd1401259e52388f789ee23da479c0230b1e164444647d19336263c38342b185321f420f4c07103d20ac43dbc3830b1e0e1c1c5838514e2254423e833518262972158c1e9049601c42c882b9056207a4125807f00e201843db8c970176176436b85e911e633044b38a4b18ba29124b3c02300e2163c2c685910bba) (ReplayFast.packedGroup 6 0x1940de80ff051a21442d3852914da07cc1cf84810c220fc435385ed02750236080830105320a2407a808d0bba0a342d189aa811b0a642c7858d0b221c7438f884d10a20cec21882eb09ee0cf407f8a1714e631cc0de848107e206dc09d85eb0bd21b1436b85b70c3617d400b820b02be00e4046821302fe02ac4b441e984ca050c6b5856300e2008c2b681e9125a291c43b84f7056210c452581510836349a0f4c563028615ac27282651ad601c42c8829903d228444d38a6f19e60a3442741e984ca050c6b58071020232b42e283430b1e158c2b681e886870a642c7858d0b220d0c445884d09ee16b450b434385320a241a185ad0bbb168c50b45ad99a606f414689a5132226ac17584c301da32321a1c0c501a216542c9858d0b22214419b884b131a0df2144c0230b1a164449189170f76250a132c1431436168c5154143828626dc44d85a51381050e0388143051201bc18083a118ba093c2ca858f0b26099407a80d9010a0df41a18a4711ba1d044ad43438b1e16342c882990e3e1cac39887290f7e0cdc1468a108513158c0808cad0b1e15b466985b511360e0c20f8289148e281c5228a4b133a0b141fc843110be1f7c0f6830d06b23142144c89b0b6a0a641c18cd30b2a12243f987bf051203fc5088a5d14da0d743664289870610c43df8a1513b203fc14680ed19690996011858f0b22248c48b892d08f60d0a0a1c24f004616542c785930b1a249c50d8a251402266403480f5051a050c1d080d9010a1c94391837d066e1c820a1c9990b1e158c2b6889b1446107c51483f90862217a038c28900e235ac0a18265198e0c042d68a4711ba175e43b84f70bab16542c7858d091223aa2d6cd6b0b46331c18086570a5716542d642658ac615ac272852b01ea16542c685910baa291c5038a4510ee099426184f7112a056c64587ae8bab158c2b584e500d6164414c85d51422297453784c3112e1cb461545d58b2a163c2e2847d0902101424645c58532171427b85a7149917162ca8a73086216b624485ac828701c40a18a470b4629ba0a1c56300e215ac65682890a5616e466384e5020216342c88143140e291443b84c309ee0ac444a815b19be1eba0a1c29919a6168c1c180c5142e276c0de80ed0176175c36e85f30c2e082c1098c6302be03f40a145b98b72291c0ab8a6c8b73165424485b9132a292a2dcc58f0b1a10c42d6887709ee23aa2d6c58f0b22317a295c0230b1e15ac2b1858d0b22248c496893912860a6427b888b08f6331c27289df126901c62da8101074601c41ac85a501da27621aec0ed13ad0d6607689ce85db008c076891a851328941448a2b072228040328101195a272c1768c6514560e4450080650b1e176436b866718fa331c2408a2307e20b14324830c85db272c5128a2b07222804032810118ca28ac1c88a0100ca008c49385d90dae199c1768811058a192418483250292289a176c5a714350a261278023124e03d44d98a2500d604042ca858f139603b4038889b01b2122451484310e9d04060808241047e281a080cd4b143501c61d08cd307460e0c65680bb00e216541d1848900463494011810100460a640a3817d88f61fca080c147125901c62ed86c50d4a175c36e85f30706286c51289b3145210c423583f11a51008e08080e90a560a2404480710b1e16342c8802302fa00cc1ae80d70b59008e14483590b1a163c60d8101004601844d889bd136a080411c82ed0e0e0e542618cc485130404144852b80e21f8a147c38512d50a26074810100e21644144823505710a2614481010046191c147852d0e0d0a3e2c8807112da0402144c2890102020c51242898046191c1ac81010a5616b412a828f0e0e018405d85d50db6170414484f710f228422d6c59100e20ae4080452b820201c42c8896d0bb90d664ea810085db16342c78c1b004601c4030839d131600cc1658c49137226d44de89b1195a010419180e7040201dc2e086db0baa0e1c05d42eb8b7226aa147ca37143213dc51f42898b1e1644043807102fa041c50c8979189e28020f4c48119c611f2080c2bd0046191c03880610b1e16342c8852b020226dc43b808702fa25bc01981e90102090c27b8a4718360d74522838301d235ca0f4ca1b020314ac03885950b1e164c2c6810103d2092c33785dd01120d641ae89a1076107a6080802300e2163c2c68591051207a40448c1b06ba26f4019817c83d30a24295899b0202008c323807100c2163c2c8828f010e30640be8025006603e40f4848107e216b417684f7142229744d381bd051a0bac09b42ed85da28922d6c061135628ac50b8a69051a06f43e982eb8bd61b1430781f3097e0c5a0f4c2eb05da169c0f442ed8b1e1644043807102fa03e460c80230c8e0184041839109ee28044cc828d026617ac36285db017603944e542eb8b1e1644043807102fa03e460c8061145629cc3e980811a9a17ac36285db0e090a3e0118071137a270c62e85ac851314ac4cd8101004601c4030858f0b1a171424083f10de20ccc044835906ba0d7c01982bf059631244dc89c3136233c40208323072a0c3433186650cd61b6c36e86a70cc216bc30882ed05d6008c323849100c232b44d981bd199a344c00b81ff051e0a241dd8cee8de304042c780710b8a120423e83010a56158c2b685dd1832338a2e2c52b0202)) (q (ReplayFast.packedGroup 6 0x6ee321863681c3039c11b803f042a06ec10685e50c31011607080450436173a2f2cd0700e5173e03e85ce811b01f404644f980ca179226ac06f09a90e361c684f88b77019c2dd4417882e10620afc24102bd19c61c483ae80f701bc03d466f870e1e720fac07d03e911ee011847a8ccf01640ed407780c201da039c06100e501d6030807483df01940f7409780fa025a106c0810419058603f816082cb01fc0b2430980ce0c22049c07d01250d060418340860f019c183430d80ce0c32185c067061507ce03281f283e301940f8413580c604d209bc063026d04e60318138867f020c19f409580fa0252108c0810421199636c86ce8cc71b6435b46618db21a5a32ec6d90d59188636f8620802f1b5c00b45e38dae178a2d5c6db0b55194e32e86528c83197432046298cba18a22ffc65d0bfd197e354869e8cb71aa434746598d5219ea2fec6a90bf90b1e36482c68caf1b2435f46498d921ae2323c6c90cf1189636486ae8b671b8c2d9461b8dc61aea30bc65b0d0d184635386c68c0f1b1430345af8dba16ba304c6dd0c11155e36a85568c1f1b4c2ab460d8da2155a2d9c6cb0aad0b1e32f82c6802f16cc00b45af8b5e005a2d5c5ab002d0d76072806106b917de03287508beb01b468f435581120d52059c085016502be04280ae86af02241ab435b81120d6a284c58d0a1107e603681f883ef01b40fb41fb80da07ea1f4c57b07d1111e2c784468a1b163428644498b1e1122225c58f089511162c78444862f01bc18b414180d60502056c085015902ae04280aa8163021405844bd8af212f21f7c57b07dd0fae2bd83ea87cf15ec1f343ed8af60fb2285c58d0a15143e2c6850e8a0f163428342a98b220aa2151c591054505de043817682eb021c0ba417b810e05ea226c58f08990c660378318863701bc18d431580de0c522f9c33302ad17c61688c0a8bd7008c4a145e9804625022eec0231279176e01189388bb3008c49a45d7804624c22eac0231255173601189268b8b008c49145b98046247a2dbc023123516d601189168b5b008c489452d80462462295c02312590d76685807286b3128c01b43458a2a16721a1c63d067b1b24312433581ce313a18ec51f0b390bb6291822c841308ec075825a82bf020414c820902bd0bae02580f117f10ac607581b2851f01bc18e4209842234b42fb417d8d4e19620abc2bb009904ce19b87a28203196c33940bb8b9a1b6c2f8404d809a0af2038c0fb0265013605d80710202008c496804d00da2fea080c071017601b468f8031189206942b18c190ada0554323815702a210642c880870b1e05ec2ca84890202269c5358a6d07ea21841578882820305fc60c817d129a0bac0318101070a020c0768c8682af02ec0118939124e05f427b89428203272c27b89da817701c405d8a470106273c60c815702020d64147404d809a021c2ca858f0b2234720f4c04f17f902ee03880bb041207a2132c54b04dd082607a8c6e83d3165405d814d01ea01a4043858f0b22067c0bd801d00f5055e0318065132d02ee0aa86471832008c4918939122e091414680bb128613dc49340bb8106019401182ed070a02ec2ec86d70c1a055c0f981bd124d055e127834480e30af40ab80711ad605f6125858d09a6351a0abc2bd02fa291c0388a1b02ae21dc27b8023125a03d44e7806d03d105f6038815702fa06de07a806d00f6007c68f417d8046168c4a1415782ae01c4125858d074635020abc071195a055c5238a1b149610c42eb8a4b071e008c49682b106b2291410480670176176c36286a508d60fe41f9899d029229220abc07102fa29b4512829902ae008c49c8a6d0b2a163c2b185910ada0ac4244888708ce220c20a8149083d05f6038817d195a34640db89d901da0e142ca84891ab216342c88265036e29cc514829909ee06ec39782898ce208420dbc289199105f603881b702f90ac61d08334836f152c0db42658b1e16444f189fb053210c444341b79a3203d4125806d0b2609bc4c6823082fb008c493829902f906b6034804f00f5050e1cf84e48207176c05d4071857a01c40818d6b04ae3212081c143143601c40a18103148e099443b84f7036e06b46a18023125a030406681e9931a291c2ca85930b1a256c1be819b06c6060c3d041b7835206da0a1c265133607a45088143134e0a345128a1100ca29bc03f858d0b220a640de88510a5a14a40f986110d4e0d7468041e980e2050c13281e8841701946a441e984160304066898d03d10a26218852a84cb341403841e98b2a164c2c8837d03360a2414c81e905620a344e4826512a50ac62c8899104ca2522144c9cb1402255c4cc836303060a343ca426583060d8c3cc417d8b2a1224011817c83d3163c2c6859110a2213419b884a820701c406a85b503d2291c43b81030ac6281c06a85b510ee29142618023125a15ac27285950b1a1644158889502b61ebc0a6819883d301c406a85b51336050c2d181e88417008c4938299051107a62b1856b09ca337403f8591142e26ac53489db1a8a0a3407f80ed109e33fc1828848828701c406a85b50352051c01189430b4e250209dc027003e01ea046cce5012d01c665685950b1e01c40a18d6b04ca07a40468a4710ee13dc09d8c4b036f0c0446e85d482770e7c2dc408d8202163c2c685910532023450889a714de) (ReplayFast.packedGroup 6 0xe1c1928a0f152a0bec1fe8403150a12d42bb80ed1106247c5468a8305420ae2514c06b00d210a40a94a2780d201b4544824504722a3415d8a8a944b0c9454a4a0180d22a5c03589110b5a054c5008483085627ec511c4b90b3928060348a01152d287e3348cd51822336c005813482bf06f40af4a1b8ae2159420d4a1989e613c424c84bc942f033c05f854d09e614841374a15848a2952378c4bb0de11f7e22e87de8cf700a400c867a942328445bd8185161d28460c381811609283e0358069084e054a3f2c45d0fc9220e14682451105282e29180a90701281e5038a8514ea060c5414a07940e29ec0c28aa6940f061c0c08a788c57074c2584015802a00143154a0181a2033423f49fb80de27ec4ffc327065a2d924fdc06f00d227d6548831f151d12e6014801909720bea4f9c5210b3927ae037806d00d22aec4f1cb9b04062efa4efc06f00da01a419283311575218613981d1091e21842c28c7893b7117c23082f693b311542ce49d792a2338235dc26b03b509262e38669064e09222ddc23909f105862dd81f08177038c0c284310d7602ec0b049d5848e07c24e7c3a1062d272e06280c30a9127261b689c785960d520b0c0fd030a0582220c441188d270e62285be938310c40b249bf8886159a308c23f03e514ce3088532937b066c3718107188d1a7632b869c9373186c31b49b780d601a40a949b580da07dc01680d8936716442ce49b185ce26b624884a89357116c24449a98336066402980ae934f196435849a589361422405c491101613ea4d0c4910d56267630d84fa9337148c054822e9333015c0594997892212ac3f986b2931f11644c74995839e12c24c8c1ed0e3d263e04480850a2a0df24c6c60f130f196c1ea49858cb6183a4bcc5190b3925be230837c8a8f143428785110a8d1ab635681b292db12ac4b4c6250c79259e042896384d625224b0c2730501256e0488337162d255e22b84250fbd18463088d0092872d040c18ae28cab095c32a4931839e24b624884aa8e6b0cdc2194727832e1cd449889430dde056c3ab8727089e1d92393c735032e24c44a186ef02b61d5c39380c9018e0224042808708960f0c4ab82b9055e24b24abc02b003604ba4a1c94308b61d924a9c3d705022546320869092870214043819a9263250c49886fd19f61c6a4a1c9310e4e0324016808712a216fc37e8943039a1c6a4a8c213129b006c01681da92631c9c38882af1261250e5be828d16d524c604286fd0e36182c0e581d1046214843b741978192031c0cb8943057224c24a5c465086924c649886ee899313242bb4931828a24c24a1c9430e69252628e822e92870abc39349418c4a12a249ec1cf10c124c60428931125b24b45a28185161924c6042808712622de249cc3c9089506ee0dd8294926b0214043845b0335065e0428087028a065a498cb39030e2c0a496c18103062baa495c24b1245249e02b80ae924707040fb491f81fe225248dc3570ffe114c427491981060e3c668491787420c6a475c06b11d51e761e4879c9227124425748f786c60d8457648f38d161af236fc6df060d23c6287851506a923ae037841c86170c9c18548dd89ee0d0244dc5150a11225e07d80ff15bd22560318c92842f085c0de8d32911b09a429180a1045d222e25e851f0a4202ca444c0d7018a04ec0fb4887834204340a0481187322042441ccbb02712206114887981e602ba43bc4610152067a430c48f0955217e22b859c90a3115c1f3484f8792111a426c10702e9212e1e183e6909314442ce481185a20c5a405c4a90cba1af217fc58f0b390bd617a802105fd200602b836d05960bda3f9c64104fd0fa622883c307d11fbe1e183ec8fcb0bc41f647e387820faa3efc3c107d11f4e30d861e8f7f0bc425e47bd987a33823ddc42109091ede24d85068f5f114c1a884448f4311543cec16f088d1e6624f849d006d1e5621584848ea7088419e864e8ea304740c5474f8c52088a3a0c26b05791cc60a781988e5f09ac2a7472d84ea0a7a280c08301021244280472b8b1a1672394c3b708711c9600e81da8e47114c225472185920c5238fc98f098d1c7602b80ac8e0b25f43ff82cb17fd1bc602c81e08c570c24315807685671284283417d82fa0aca371c45b033d1b7e31580748bef012c05645ab834204340ba449581ea0ee60288bf882470a343c440e18402038411f81bd00c2020401e833501f617042e185ab193618542f085f719d208442c2828b051a1254305829d024619341dc86648d8f144c3634359894a0d6226fc389070e2f9226dc4db09be15da36ec45f0b390b5616a82d30aed0a26040824105320a2236dc6650d3610ca36cc06b034e03622e5c5cb0c2e0eba36bc5150a19099612782648dab0adc06c46d384de02bc28d8bea8da306ac36446cf8a6e0362366c51704611b2e25f83168c1b0e8c35342c7858e1832364c255180d1b1e24d850c8d8b144428646bf84ea0a6a35dc365012900ee01d80728d7300d40f046b7826a202c0f946af8592100418a46ad9a5e04d2354cc1f03b51a9e12a85468d4b0fc425f828e8d3f11742ce469785920c5a347c5b30c6d1a1e28b822c838b076c0e2850c8cf712ec17d4679994e024a339c2c905f5186630381b2859f1724319825a859b0b3c1668576845708ac2ce45e586ea16722e7cc670155))) (q (q (ReplayFast.packedGroup 6 0xc7c00b417d863e2b4a090c06d00d20c7c55c40bf819e02fc13740e1864e005a04ac3e3023226da049c02900320dcc513403d87f204d200bc01707c601bc03680e1171a06bc5c9803d012608a404a8227171607fc05f8019015a01bc4e980690bb2167422d86f6812b024c114806f13a601a42ec859d06e606c2049c06f13a601a42ec80cf017e006436980aa807b01bc0358b6d01f601b45c6803d00be00a400c8b0f00fa03740be81d50ba2024c04a821306be085c5c588650372170c2d785e105be04845cb83d105ed085e00c802703b507560be806f161e03740358b6d01f601b45c6803d1a0e178c432812117160f4433d81b1865a2e5a0bec06f00d62db407d806d171a0334012817f142205d414b82bb172a0914146812302fa17b20d7c3e300de03840368b8d002e033401283350472170430a81af02fe06c45878a1102ea2e3c14b821683630f8c00b80e100de06bc0bf806d171a0cd42e486330472080407380bf0032173a0d7c06f00d62db407d806d171a0cd42e186090bc200f409083d100da01bc5c682010052006419686f10cf60bec5c584a70372075410a8b8e81c303840d7801707c6039401e806f00da01ac19681b10c0a341c2f1807305c20a4419a8b6f05162f02148c06f00d62f5c5b8828b8cf603ec1e88120835f0aec1458017065a0a441f182c701f603840d7429180de01a42ec806d00520064506829117810b1e03780690bb201ac014801913462dcc148c9db146d06be072803d00de320c0d7835d051a18140ff8bdb0bc62e9c09083d10cf50a2e37580e187c6061c0bf801701ca01bc03485d9017e01b40358019065a03844d18b6f15f62dcc05680ab06e6084c51b8b710d2a0cd410082ce81c300940bf80cd07c6005c19685e702ee061c03780bf00da006407089df163e2f04056837500de01b403485d9145628342ce40e187c603ec066817f004a005c19685e702ee0cc40c0818701ca00f403780690bb2017c3738b2b12be2cbc5158a3716521a5419a8ccb0b82170c148828b195635c4592808101c202ec66883bf0672125c1634a37942e1672515c0290032114c513c3df05ed27ae229837c8dcf005c37380bf003202b40558523019a00940bb845300de01a42ec836d14821672373c0bf003202b40558523019a00940bb845300de01a42ec83770d4728042ce469580de08e411f8bca8bcf06040bf806f00d2176405f8019137628445c486a30159120e123823f17a50b8651e806f13d606fe0ff8ba4802f01a4037806b15460f8c00b8ab101f604d465c860501da06c40bf818714fe01a403780bf003202ac1098ac101da01a4037806b154603ec09a8cb90c0a179c675806d15760334012823f037a34cc14b81b102ea060455640bb810206f42d7401780d201bc3b0801715ae0cac565848d00e300a400c84571455005e210806900de1d841f180d1019a02fc0148025003210ac00b8483089e116422d8ad902ee0bdc1aa80ad155a2b2c56a8a7f009202ea00bc3e300d201bc3b08ab11266176405f80190912167423284b91596005c0bf818714fe02b429180aa802f0f8c024806900de03b40358aa301f601b455d805f036218142f18cb9024201c41da82e105160a441fd86951a1206fc3738016944b15c41f649fb80de01a4372caaf063e2ac225ac31f14f911ae18f8ac487c712d41f1846a87fb08e41fe446b829e27ea201c06b00d20c7c55043fd847e2af21f1c4b50052006423582f707c6100c1fe806b00d210ac2138327147e2a02235c4b5029e11aa351c3730bc911ae201832700d20ff40358a8107f20d7c1c98069144e034402f8a8501da0eb433f86a3123233442358a9300fa10bc4e48a7488070ff4512806f00d22a44524838901d201b45ad805f005200642018a3719b6177c68386170dca0be41af83ac8dcb12ec526440380de01a45488a49071201ac599806d16b600a400c8b4714960be420184bb0dca2d4c0ff8c68949701bc0348a91149203a40368b5b08ca017c2298a4b15de0db45b3844512320f0c2e0867b149b21945a94a4b80de01a45488a49071203a402f807d12d52926036806f16b608e41228b6105762d8a51bc0d100de01f40418aef13922d9a512c14f096923ae3488641050d12d61fe846500de009c512848b11d628dc4ef8331065a12d45ef48eb88ca122c192832711d5291e07382010472334444a85c1000601ca522c5c100e528960378a25064e0cc45b44a2580de01a45128a9094830cb452748eb88ca23ac0358069154a28fe1fc874c946f1194475806f00d601a456b8aa307ea1d321feca37064e0ff2516c1bd09f125d64b484b087fb0ff43b08975146e0cc4037832d145a2f7a51ec257040227aa51bc9750ec20ff40378069146e2b5c1958a2d159528de0348325063e2b3c516c48d005200641f28a2b88b20bda514c51d0b39283e68881f08b7707f42dd4a01805200642bd857905f5059e0b385cc8be717cc2ed4975829e0ff2378c327172d12d637884b512e9277e037806d13be2f124bac33117690ff63b083fd00de01a4548833116d203a44fd806d16b62d1c215867b12ea2d4a201c06f00d22a441988b69080627ea25ac1ff0ded0ff619383fc880700a400c842b05ed0ff60348a97140228a437283f100da2a240358a81122216b406780cd00be00a400c8a2713f6) (ReplayFast.packedGroup 6 0xccc08e852f01221cf43c3c48911f914be463849103a6216c1ddc27312da0a12047c6f90f020474403808f089e10fc1538271102e0a0431e862505be07443e0408f8df21e041998807023a206c24882e90cfa01f404789b30ffa1584139858105460aac140863d0c6e195c32185b309f60a541da83bb071614bc44a467d823a0d9c33b867d0d1617fc1ec875107660554223473d83a60ba439e47818f0215e44d9844f107902fe01a8021017d1e0e249852909f51da604887688f031be41998841105e1fec174809106ce19dc32e82df0eff073c3e5477781220d9a3b4c3670cee1974254476783a60244111475f8c820a123aec1d103a61f023adc859100a074c3acc2730509196632c8366817f0b6416580be8e9f0bdc25e474580aa02b237cc6f90e121d123a6c96905091d1e35886b30c82196c3a182848e8b09ac33c822d045e0d5c02a8035015a030c397854909ce07823a1c55507b11cf616f89a706cd1cee38989008e5b1eec1ed4717823a1eaa38acb3f1696060c57b4713889e26ca386c2e918411c2e168839906ad1c2622a82ff82de0bfa115c22b0df3114c4d985790df108ae2c8826b045a08bc33c836f04561ffc2b080330e070a9c37fc2a3034605da37cc45306921644044859d04d622342af8561045a08bc22382a3014e05c415a80d9004e078237bc2ab0e811a5634a87288deb162427246f380420782375c58908291ba622c84888dcf30f435f4503892615f428146d38cb61ac2364c69d087113161ce872e86431af4345866307b20f5c19084c48d5f0edc3948c3307a91a8e3e48839107e208c1db84930afa14a44c8469981de327a34ac6990ea119ee2ac859c8cf30e742a746718e5a30f463645038c22124c29485028c43157c2ce42ff888e157c17f42f385e6076425e46158f6a047446d46118cca1af2304c2e7122517de47583da8bcf116c4de424981d209221c6c0e907190a2e042828a8177019405d45e581da19c225cc451097103860d280e08bc7118450545bb88aa1e722d7c0f500f507d606e81f481a3163c2c8817b006616340bc80d50ffe068c02640cd8b22163406780cd0052163c06887ff05720132235c5130f6d0a460d2829080bf133402f441f8a3a144428d841f018a02c405785e100420d6a20fc51d0a22146c4be83570bc2008405940b5816a14442898769083e11ac03e80830102145c38681d3044616bc313454192fa0d5c1e182cb07d900562618014816b107c05a859b09121d7c2cd84890a8216ec03e80810a321c2425a87588bc3166c2e8c16f088e15d415345bb8b7611aa2a0c46b010601f404085408b9f01fc040872c816b107c235808300fa020405a85418eee150428c876703a6088c313865906ce0b9439d40b5883e11ac2dd877d0a3202d40ee854d0102020c5d0807d164e146423585bb06be2f342e880f11586080c2e745d180fa02040418b27000202c4057817f00962e44561820306b9173e37c81d30de502d620f877d0a3211ac2dd835f016a000405b807f00fa02041cd835712fa00d401082cb05a2110c0f18b0116fe2e145c380af110203c45c18aa9063e080c29880768b870e7c35745bb810601f4290851d0ed2140436085af8cb20d9c172873c8a831ddc28e870a8a7f074c11144b982de085a24bc1c10b7d11ae23585190a3e1d1a235c46b0e86146c3b4446b80fa020423584970a3614543bb870d096b14040e9874f0d85125e235807d01021d1c381851103a61d1411187d30a0111ae28e85230e8d110632e84aa883f1c5c28e86ff0a321c4c28887150a021af432e84910956073c37a44038c4208821f1c24b03f50f46018801d03c10efe5fb8001001e1b7a1bac1c103f10dce1aa86c686d723c4284436981ce0052104c7b900e9058610a8208802b00540b0433987460cd60d5847c860706f430842e180b204ba16fc2e912250b1e46b82e911910a4608a8440851701a407886c8845303c42fb42178786111a0eac2a7057106fe26889ce8373278c10081be8363134c0fd41af835e06c43c381d10f1506c60e681cf0f2106be3bf878303a61e02049c45b145101b629f80d70a81017e2b2855d0ad615c4622824b03ed010e02b80aa8033130c4ea4017802e010c00c832700d601a41928aa4803301ac0348043002e00641938a988033005c193805f0086005c1f1811900d601a4014801900da29dc0c38093035e0bdc37483df033d024e1f1804300d601a40368a77030e017c08c86e900e311840cf406d80d2010c035891500be16d400b81af012628dc54f85e500d201ac0368a9d0052006417c84bb153607f437b405f8086005c0d78071140201ac03485b500bd06be193840282fb157c2ac841e82430edc1ea4095837216ea02fc42b1445010e02180950ec210ac09084b900e2017c351412180860254014801902420bdc17c842b084e005c3a6875d060a139c3ad4121808600a4068898b14020da41b5859c81c3110c0bb40bf83b612f202fc0cf019a31fc0264043802e03840908069008611ac4fd83e301f60c7c11c80eb00d2017c0d981d50c0a180465c8cd1060604d2021c0e1002e0f8c03489fb142e05f405f8a190426089c25a8043030e037c33c417d802e01a407083e30a9605f41ca812113f603ec0d780ed036207560408abe8363091c034805f196a0a3415d8ac8835f)) (q (ReplayFast.packedGroup 6 0x1f0622a816f0f42112c26287c086e30dc40cd48818e5221a634e84fa90cb0f6436989ac90b3074c3ad46af866e0ba4357883f82aa0a9a41cc41908360e7c23e483384e60edc4a94831818a11fa416c39b12f920a661884348f6f09cc3b446118c22240c22a87b690470e6c1ab4805823206623bfc2e31845184641e84b90efe21ac3e488ed120209cc46183370b02240c27388ff0c2217423fcc6470d191f4e00f803505ed1f2647683b711a51f061cd847e8f731ee446947bb810e0a9a3dcc8af084623823dbc5790a3226ca3cec08705491e5613c827b006d1e3e06b80c504dd184624986108f0f15e44bc477f8af2164422f859d0a32240a3b4c1cd04fd1d661d08314898b06ac15244b98af2147c115412985960d6a047c08f0d4604a448041e38a3a26ca094c08f0d4620f425c875912fa0e7422084b90eb20d6c16582d7011e04a425c875906b6008405f803503c625f406280af073a23f446187ab103202440e984c48eb31cb4047473d88ce2382397c2a70ad213941dd825105491cb62bd851b08ba26ca094c45f02520fb238ac0d502ed1a8e22b87948cfb15cc15144b9811e15ec1998451097226cc28e85190a3619f44208793105e1fec24880910d460b9441546a38efe1c4a33ec08f097219f43d5857b08a226cc28c851b0d4519f604787150af611444d9851d0a36146433e842b10311c56047871503a612442bd84511366146c28c83330cfa1cb4048871305ca10ac457472d8856230a331c63b0cba0a1433184ae8e2b11442bd89b30a36146433e842b11f91a8e215867d88a20f0c1f383e90596016c17c466385ba04641f645d18f0623fa0d7c6bd0cc6131a05fc519017d023e0d7808f0ba215e428c89b30cea116446946758a3225f41ad839d0e5e02fa2e8c1af0ba21ba446945e1856e0a8a2e8c1af011e25f41ad80c5073a00d4010844103c602bc41a88d5117620240e988d313561e9404884c59632168458d44418a3a1cba20fc2e713620b664c386b0835f06bc2cd8489120206bc28e808f0a36146441e88fd11862064476886b09220ba40e983b704e6160416c43bb8b7e139216ccc79122506be16c81af077626ac3d943bb835e2402115c59117d506be16c808f035e15e411580bf06b626cc37484610f5506be16c808f04560eec37483bb083e26ac0d787970f461ea43d682df04e616041db849118f1107e4d5879287771eac1dd84610b22167441e8333083e077440c88fd03a616844fc441f9032110447e43bb907a25f41ad839d006a008416581e31032230c47e82e903a62ec42d08bae845709ac0478679045625f2190c05d05f508ae4cd822a85b3023c16c841f064202fc1ad86e912010c8604782d9083e05fc422811d103e241c48086e912fa0d6c46580c50066008416582e9012202c40978aec85b3023c19982d9023a131437483bb09ce23fc47688af092614a42be8783076e0c821ddc4c5083e1ba416c881911fa074c1dd44c5883e0b6408e817f011e25f41ad80c501aa0e740198021016205dc09787150b422d2457a81831679107e0bf808f045613144be42d985b21ba441e42d982fe023c60d897d06b6035c06280d5073a00d4019802105b205dc056872f017e078c15385bf04e215a427286a3105e1fec3e5873d0122073c58d408f8ba2236404785e10ba21e9420f808f0ba20ccc33a84910cfa074c39680910e260b94453472d8a3622ea33ec51d101119d628c88d4883f023c28e851b0bc2174428c841f06661fe441688330f1e20c4048849105ea20a41728367165a19d42d0899c8ba3023c19985e10e5a1ecc28d859b108a1d6433e85d1119519f628d85190b362314048867d05c622c23acc51d103d1cb604785e10ed21cb43ce878703a60ba43c0859b0eb11e1e04785190b361e1a3cec08f0a3617843d187690e5a023c28d8519118e074c3c0879185ce22923c0c11d0e8e244a396c08f0a3a17843c687810f220ba40478769023a14742cd88190ffa258431f865b0e591e46047851d0a36201a3c0c781011d1e2e17489ac8f03146428e881a8ed3023c2f087930666023c28c878110821e2c17484910ed11e2e28d882e8f03023c28e87fa89530ba425444418922074c22042ff84e616142d9408f85fe023c229848911a51d6e139827e85ff023c22982ff0df315e44d942ff811e114c37c82ff0eb312243d546f9811e1be4229848912011be637c808f0eb2114c3ad878103a612241ddc491023a0eec4354781891220623adc4530f0d110627d84410d791d66229848910791cf629488428e270d9c4d384ae8ba30ba4048867c811f174404787a5011e2364047873d0af21c4c469473d811e1be4199883511aa124440481d31176024422086230d7a089427d82570a4e153a39dc0550165023e2e8808f0f661744047873b0af21c4c3d5473b8df21744047879306661e343d187ad0922074c17482df0d56186c27d85a103ba0bd45d745d188aa1742047c08f0e7a15e439d473d8df2023c422811d0666232c40f8091120e074c174867d06ce113c33b88690c761d62297c3b507ad023e0bf86f9011e15e405f8357018a0e7405884e70cf226cc1f1844f11862064048886b11fe1fac29481ed1645023e3c0811d0df20ccc047852f089e1d6c048873d11f91d6e460875b03a618f4312891305ce228a297c781011e) (ReplayFast.packedGroup 6 0x143207ec38f09bd02ee02485190af226cc0c98979005202ec15d85910e2608b409640cf866e140a05dc51905520af42b9826b01e6249c25e4029809214642bc89b30326065422f84550b221c4c4bc82eb010a015460f82a7054a076c2ba8573056a0adc04e87050cea139c25d80bb02a610b4067802905b60c3c36a40cf819e110205dc27b0ae615d403586d902821e5418782da809315e428c804908be16742c7858d0ad603f43df86750af2146422f859d05d6013405d85b881fb15e428c804908be1674620856d08be063c25d83ec809314640bf804909ce083422a845b08c206540c980fd00ae200417b849d0a561464493850d0b0f03cc3b240fd8a32139c25e849d093603f4295c26b045903f61ad82eb011603f415d85730a9e23ac12a80d503a903f615e854b00be03f40a984210c5a20643f58403839a20f207ec2570262052c07e883d0a5621ac40c858104e60a543e084030c8914ae43582af112103f607e852b173e2acc19788ae8a5720644808207112103f65d18b9d0b0e2d545c080fd1751083628c82eb0af216742b585b9097a200402680bb85761754116816680930bac05d845b09763484024420b89ee083205dc4bb05d614642bc84e7017606540c7859d0b9a163c2b1856d0a5a05fc0a78c7506ea17742da85c50f72082c41c8419035614aa05dc4e703960bac024845508c202ec13582bd0b5a0ae40d38153084218b646988c3107a22bc476889105c619dc63645ad84aa110205dc0550a32076c24f88628093015428c85790b3a16342c785d70b9a16b4024896f03b6084c054826b0cea175402685db046e314c16185c5033203bc63d825f01f202ec316496f8332252e01a80310b1e311c63d80d511e3262c02642d785ae0d52431c05503b602bc01a80f30a9e218c28689ca8a8303042a048eb84aa1522467c39f062d228e1fc891e90c702bc062835482bf126c28c850c81fb03f40af483f82d6111a402c67912f9033e13d8795181e033c2a447f3839a31b23e0c7a1039a1fd410387d48f43209c10388448f2310ac24647659396153a3b0c25303ed1d360328a46877f02a44b7410b80ce0efa084c109021615da395c5170e550a260de82888e7f1fac0f688fe8e0b145c39f87050a2e02a4230823109760e0239fc57908aa26ca382c49b0a2e1434284839d011215e41aa80290a2e1c1436a82a502d203642c68263045e064c2ce46d5856a1b52397c5170b1a1c4e22d859c8e0b0274134822e868f3014382834718111c2e096845b014a108424646af95420c9c5b94689903a074c421460f83a607443e345bb88b612122c3cba3177613dc5de43bb85920c620aec39d02b90dc619b88bc814b0294096845b091a10ac0964017802e1cfa16fc4651355029609680a504e215841b8897905be161c2dd83bb103e232c47c81d305d204843f986908777124430783b70c220eec4c681d30b021ff2308c2e90f21183e40a88bf03a60ba40ce45bb905e2114412883b05d212441db858113190b7e096845b1012236445d883503a612442c388d1066e229c17286ab0e26046416f458788b605bc2d04371814a1584096845b0b2218441b888db121e04b42dd88fb076e107c45c43718ac209c42ba812d08b616442ce88db06e2243c096845b0922161c47d84370b66183c344865f07ae04640cc8155129626aa1b8c16f06e2112a33bc95102411846292859c8b7711b42dd40a58c22029230dc82103a6211a308c12d0ba3116c5fa43bb91d6048216cc45b0919029605283bb130e0b6447388cb11f20ed4174846707aa1a24618883f08690b66096845b0922174435782e9102a237c16c883a8ba322fc45e882f086e119c2bf85d110b51686398848c8777029446788d911761244153815502de234421b8be70d362174451883485b30ed40e982d8814b04b422d89870b42146c24486110902035c1cd83a3073e0ddc1be851b12f2156461380a505f613bc01a83ba8c2305a426245a1921e168421b88e9092204b422d857f08ce236c42388750ba3228c139869b0c1e10d432d8155100a0f5a2d0c98711f5161e2bf858110c51506062848089f70b944ca4437876e0ef4467412d825a184447e42df8116067a096c12d12010676478827e825b0b7c22f84910b0e09c42ba88190eca1d8441e886b03a6198c33b869b0d7a240c2c0872d0c36230c2a088ed077a0cdc47084fb0ba2149c2d0812d086e0fb40aa82dd132206722a0c9030b0e20f42ba82df08be2064138849103a6198c35e87610eca05bc3d087c1089611dc199854109f61744293812c8d57074c3a689128d3b13ec34e8436825b117c2b089b304f609e42b9812d006e0c4439782a10a9a0af22a0c45f07da06741b685408b0f240416f8c3f107a20640e9898711da124447083bd10d6161c30dc27313390b7e30888fd11a6240440c883d0922074c4d685750ac215cc13c886b120625e44d388c30f920b7c0b7845508961aac199870b0c36174427d85270e5d26b640c883d03a6240424889870f9221ac4d3c2730b0226763f985569323022c1b3498782de0a9a4c2c51b070125e628d822a92db25441ec4829905218da347c68f0509254e63c82de91e325a448948eb8da6244a0ddc1bb04fd0b6616c82de918b26141ec48c18b661aac49648b1814a01c20aec08902b9228e13985870cc9))))) (q (q (q (ReplayFast.packedGroup 6 0xebe0408a2c802b130c1ca80ef002a29d40a88af3075e0c943418cd514f20c2253dc15115e50056077824704020c9c00a44f9847213e40de8ae694ab295456e4a79801e08f4077838700ce2fca194c147029629d41948af294db0aec5754a698822169c57a47bd8f7a32f2264c4cf0991295e18f8327159d1c5e38b88d2880f2d445ae821516bd0ffe20383ff0aed103e205840f188928be4f68365129d104e2098576907f115441f47e9877a1fa217ec36506c22bc20f2c0350392079417e48df8742237c2708035051d04e61fb8138875f0e1c19283ae944f03ec4f3412f80a604ba50fc0570af215ec50f43ab86c20eac27b868110de0d02512c05b025d287e1658a7887570d841d54817810a205c1184a1181d20cc41d78d5d00e9282602b8a68802722541bd8013060d27461de83fa9287056c61b4887812204740c648698a3e1174178837e819308340644817803600b40f047e9866e21a421947bb8a462faa3aec94316691b265848b75030a2d0210fc343043d151e0c28b0a8197284450f40c981960324044854684fb00d4019827c869311741788a250f7d09a629182690692301235cc49b006609ec48f86c7054e0e740b983548d4f022436345078d0e08c407980ac893f127c0eb87be88ef0e7435341f59a6e07d21e9c32713e10d2e1a5850686bb15e42794249864e297a0dac5610f761c9a08fc4210b32123408f419780ba1ae417d411f907a29b41e9842102322a0c0a985990af215ec08e811f032e2a140cf8a27110e1b2423b81b510ee0274051824906ba0b2417e435d8af227b44e8892f044e078451781c106ba0804504424980d610842bc85590abe105412489ed13a224bc527822703c2039450e82bd145e070419482370da2282453d8a56849315e42bd82f4836b15e42bd81dd123a27144f680e500ae19cc4f881b50c0e092223bc42102a6289c44381a1021a065c03585790fd20af43ae85990ab215842af82690546311c23b8445073210523f4c1cb0b2e0aec11685790ebb1d7440b81cd0fd12a1653684210d921c5a53dc201002929b653d8a6c9507108454186c914d92a0e21081190b320bac0cf848d0e2f1c5c41e4a818af207742cb8a7d85d607a41174a7b88421b2253cc36d05f90bfe24782fe94ef04744174a7381d2213a538c55d0b2e16d2537c11d0f3d29b62bd88d294d71eac08e88d294d315e42bd8672832f15843dd81968d931664246469d81de33f227fc69d066e13fc2a886c88d3b0cdc34e4a6584ea0a7e103829e8dbb15ec36e4a6183a209cc4cb4a5d80a602ca52cc2511385294622e82f107cd064e0d2819285af0f2416b4a4d83da09dc14941678b2608b40b34a4b80c2039c11b8102808b08ec0224a498af6163c228859c948f113c22d817681e3166c117404b809603c251fc8f10596013251ec2af04ee0a6a51bc3bd0e690836250820c945714d41594a278b320662511c18703022bfa00ac395002921fe0aa8299054a21fa1f7c45d07dd287e50f8aee943328645724a1f968e060c59d4a19966e060c5a14a178fda1f2c0e987c6941707340e78840940300fc03a454584aa1512318c6070c6127ee07f813493c7134c0fb49df885e05da4edc4cd0aed2756068852c937300744dc49bd84ee0a724dcc03305f11e266958788936f115c3c849b187320b44147492b80be24ac25e49ad864a0ea24d2c5131349269e28e822c8e470d44391499d84a607ea493c11d12c10eae1c283aa8cf319e429b85068957124431289270955265661a843486d308e41b4499189b21a5a31ac0ef04ba0eac30b8634842f114410b498d81ce01da4c3c4a1123d25e622a816f0e6125be0b782a8929709d42d94927839608b248fc5170a11237e270876084930e1c12440fd88ca03f2106c51104190bce29182f28f7f147c3df428b83560a2a281c44f0a05212e228884a910716444a5486380ca220a1bdc063143d0de61bd859b06f1213e196804100e920e6039800503e11b7e1248327182235c400980030dbd200603f891e8f930f14096426984d2098c06c47c1823a33821bfc08501120dfa3b2c0870112112a392c41b119e1062078c0f1015d1b661db83d88cef0d6c02646758e7a23b2316c0d512fa01322eec49f03c916d629c8508843f081c10f450388da213a27ec2070fe626e427e43c58b221c4a16dc2ef078a0fb2106c5350a11079628c820c832b022416d419383560aa20b3c5d5009a059c2dc40bb8b3a34c40cd4029805214642bc80bb08b61c4c0cd819f032607943a040bb805214642bc80bb08be1674281851908be064e2bc859d0ad626cc1878193097902ee01485190af2065405d89b30b3a064c281c26b1949064e0cd819f1296199a05dc0290176146428140cf8346311a05dc19308c2115405d84e7019d16b610386708a5700c43924193805214640c9850384d608ba1b8c8df06e2239a0cac0290a3215e40ca89b30b3a15ac25e830f819a066c0cf80871296041c0f2805b009a0b6e1658036856b0d6c24e82cb0979065623084550a3200a402484e7032606540af80cf9202224440c883d0f92230c47f88ed040e09d4067420d803e00d43a74195817619d20c9c45508c202ec096418f826a002c66840bb89361464284850d0a6e02fc1aa404984d608ca014c519005201242bc89b308be02ec24d84bd1002) (q (ReplayFast.packedGroup 6 0x2bac00581d4875329d4100828985762ba2081c10d15be03e41d48103135e0a241d1839d08622bd2144c3a90222043c4a38945099200cc1d48161021a2b7c1bd8ae5021e044420982890a9110c657889c105322b9a144c06509ea0a245734413928e25142188af507260e3c5778af105fb2a6417e841288630ffc205c38715dd0ffe2088a9882070ea40b0810d15be0dec572806500fe04440878243128e2514081838915ea0e1c1c28aef15e2104426d89b0875305841d443f3821e04341cb839507222bd45778af1183a26c21d4caf706f62b94032810d07162b7c03f824315050c2626e84e30aed090e121830915ed090e1218ae686f700c42df4379864e2a3c53a430985f208d401889e285f30be457242fd873a141448d41c985fa251c4a281c703920ffc5798035003e0c5c57b8ae7048602040b080c515360e2c030833117e50bf601a8318859b0a34536405f82c2251c4a2884f15da0b3403a832706622bbc579805f09b20ffc18c42d380ca2b9c040881285a308044c642a18742002c1278069003616ba105c39500ce090c04081b084130c7c66c41b182c22b846478d348353090c1c641a78486082a0d0c37b060d00f601e8149804216bc5748a8d15c203ac1688af101060b24576837905fa0e140a88af306560ea439b85bc807b233c01e84d915c904ee0058235047a052201ec39f062a104456e840b07e2233c25f800b128e251401e816109a2135457b824710022a4c09d8adf15d6063c1508c5517f105260348ae88277233c25f8161026b0ebc573403d871606fc57b400b807a29d400580c102a22bcc1dc832b15d900f60058161007a2bbc09d8ae501aa0cc41968af315da1a5c39085c3097e13441f8840915ea2bdc56e8389048e2a4c4008aeb03462b7a05bc3850361002e09d8ae500160e2457a81ab15d606a456e828d15c2069444b81610f11002e57080b715d6069c0d181ab15ba225c57a800b15e60fd409a85ef0c2e1792005c00b0247054453a40b782c2052405b8ae102762b94032824512d502de0b0803d15de04ec57280d5010601fc05b8af115be0b440d081a315ba2bac54983f10629002e0b0813b15ca0b4c03f800100162b7c0d081a315ba2bac104812285a704ec57282d305f308fc57342d381aa00f457782d315ee134434b8aed02c204ec572806519b6341c42742d382c2052401e8aef02762b9403280d5048e336c6b18d0703fe213c03a8ae315da00e400182c909760c5433982f907e21f7c44a840915b905860768ae0829312fc01e8aef02762b9406a83170636204416482d307e22bc41bc808311ee04fc56e886315d6068c0d58adf089a2bd421888a0827301d40038308807b04ec572803d15ba069c575824503422b7c03f8ae101da06a457a8065027229d419382d6827300f456e8149007a2b740d48af515e6122c19283f3027e22a201ec38702762b9457080ed007a0fe457a81ab034a2bac56f8897048a0a3454f403d95c20e1c07686df14ea29ec57080ed1a5604ec5728139007a05820d8caf715e20b440df4161851a2baa01ec1a7034606ac56e8897007a2bd209dc1b102760582207c4d903ed05865708add14ea280407285a715ee2a840e08ae315ce00fc03985c10b9232ac319840f15d605842a1440f8346103c44b81348b4f280454b413b8182034c09d85be8363069c0d48aeb15ea06c42d38af69403034c2df801f01822fe406985bf03822b8c53a820315d20aec5008ae09543034c4f145438a862ba20d8c0d303612a5e57382430102034c2df81c115c6007c0fd80c117f229d46348395152d280653a80e515d6034c030849703f62b8c57384d909a62bbc57b83950482341c1938a008a87035406080d30a96134c13286cd0a852a7e03f89e6953b02045734a4599a200145224a9789b22bba013cadd152e09441fc8af503560fc425f8027153a0e345784a9d838e09440d5854108860752013cadd07f22bd40168027003e03641cd8af1071a2a6e5fc8a74881f134c0e08ae307e200d4016802715322bbc1fc8af50da2103c07b4a9795ce070457183f1006a00b4013824315ee2a5c3688af507f22bbc2708a9987420a3a54bc24315ee08dc57484d3081d2a5626987609527018c14686b719b633fc688801103e51ade005800d0d6d29e61c2838707120e2c5788aef15ea2bdc16884110eb1103e07a8a7501b6030c53c8ae51526103c0fb4a9381b603d453a8a7915ca030c54a8aef152607da54ac0f514ea036c19385cb14012a4e01a80c5062d103e4a38945070a0e1c1c48af115de2bd420789b094f307fc50a8a6c937f0fc41fc8a7885af0e245f9418f809e2b8c0fe8ae9028e03d4570815100ca01445768021037e2bdc1238add15e603b4549832b07162bc42f8839910220fc42c4880115be063c1d4835f137e0b5c20c418f8d0619fc65c818e95270e1404180ed07722fe457688f7004206fc57b888915ca0194123815115e60cac64f488989b2222418b49ad803602f45fc406980d203d406c468584763342120c0810482336a30cc61915262ba230cc49511ee29ec0768385135a18643424a93951a0e140768067010625aa547c083063e2bb424a8ae9151a2b84076838700ce2a0a546c23715cd2a166488ae0950725ac570425d95d2080c077823d04ba08545734a7982822b72516c0e900ed) (ReplayFast.packedGroup 6 0x4e207ccaef0026003c53a8ae101f22bdc0868669021f181c69a410d801e29d41ce811481f3003c53a820b15cd01a61938a2c807b0e4419682c30755004e0098ae5097e00f42a58af7048e130c577838b001e29d4030881115e2020c0d8403d80262b9425f803d04ca09bc57b80d709862b9c577869715da0c5c40882bf15e20e440078a7502c20cb41d5403d80262b9413184bf09da00f457784c315ee2fc4036839d0d8d00f625f801315ca002c408803d00d20e8457b406995e20e14041800f14ea018412381b0807b01bc06c802f062d004e25f83e2801f01a457b800f15de05240df400f828e2b740b0803d15d22a3453d8387064a0fdc07c800f002503e619280f880d30e2c01e8ae9151a0584570814715ba018c1588601153a334201ec9ad00d200f457b406995c2002c150806915de1864578403d892a2bb407a89ad17f20544089802115e60cac0878aef007a2224245810c821f2bcc19583f107160584570814715ba0c0430c82c10342043c20e4113892a2bb40a38add02a22bcc08983f707ea2bbc01e8af482272bcc1958ae1071605840a38add1152122c01e8aef0c320b040d0810f95e20e6c09d410d8fae063c5724069873a093c0344103801a002c0a040f987ee068203dcaf7073a2bc41d18af506f20b14041806702c20e0c006800b15ce08dc66d8cd5137e0c1a015c1c9081d009624d84bc80330b240df401584a6134c4da400d801a2bbc1c38a9d02c2005400c8add048603e444a401582c2043c572800d15de01ec5758025049a0954574801515ed00961f8802500322b740878ae5005601ec575800d15de0fdc57980630486336c6838103021a0a241008122821b043c57282430269040e0f6830500f2048a015c3f1005501ee00c8add07e2043c572828d0057040c00c8add048603e44f38025821a2bd403d8adf004a00ac005808315e20e6c221854101b1040e0868af500f62b7c00580d70206020c57884430901040e00c810315b9043e570837b15ce0204121824b15d203bc00c8add00c625aa086c01915ba003457783f9048603e40b08a9d112901ee0068aef00322b74121807f027a2ba4077807b15ea0e4c451407b801a2bbc1c3807b15d600ac09e8ae9026e009400580ef021e036400c8add00fe0554031824301f200cc00e8d3f19520ae414b879502ca045c217811280f704f4574807b15ca006456e828d021904f603d8ae500322b7403f800d15de090c07c8161070e0b344f3410f821e2bdc00c8add00fe0034577806304860e0c1ce83a30bbe2bc457a866d058a0fe41bc8306821b03bc086800d081504de077810f15ee01ec572801915ba0034577825515d60a341c3810c821f05840068aef00f62b94087801515d1043e00c8add00f62b94166810e822b083c578410f801a043c577407b80f600c40fc4113879a150203dc0310f8612fc57584cd09a601ea087c395021b006456e807f020703e412189e680f700345778af7072a006456e807f00c6090c07c80330062002c0818ae901de16fc69f85df01ae2b9c654866d05320594217836b0ffe2bc416289c1061a058c57a400d80322b7403d811515ca0a3457582890486043c08684bf022629d410080ef09f209840068a0f0c5d045626c810c82270064019801d007a2fe40628315182a0f340a8841882230e2457a410f821a0e2c2688af6821b00cc18b801915ba090c07c838307322bc40418161112a00cc1f8831880f701ec00c8add0706058407c824307322bc404189e680f700cc18b84bf062a090c0b0811315ea1004579803d14ea0434087833115d217b4608807b18ee171c5728075000a07ca086c033062a044c57a840115e6090c08785ed182231dc19885c7021a0444572411382c200cc18b84bf062a0f341f8801915ba090c07c8947128a0e2467f807f0d6e2b7c572811306110436077884f13222bb203dc03100f6092c086411184020b4400281ee821f006456e80f907e204da03dc01915ba018c12180f90066043c1258ae515ce020403d816119b5043e00c8add048603e401980250056002c4a3894501b2036c4f3807f15be044c08a84d4821b0e2c57b84e103ed040e125837a80f732e468881370d4a0c0a00cc24301f200cc4a38945021a043c0888adf00fe040c00c8af7049e09541298ae915d62b9c57280ef0532019403d813d15de0ffc57a82fd15e227041c78c98827b040c00c8af7049e2ba41298ae5027a03bc121814714ea0ca42988078827b08040a38a7480f7006457b8111021e251c4a284c88033040c0868adf00fe04440878243128e251400c8ae9049601ec108813d09962bba09ecae500ca0e5409e421182060064574824b15ca01940868adf00fe090c03d83f3027b058469f407b821a2b7c081801915d209345758ae70532092c57281bd01ae090c07c803319d632a4108816509ea13dc21787ff15e1006600c8ae50062043c0888947128a07e426b89da8033040c061801d0032080400a8a7500f62bba00cc0ef0206035c0868adf00fe00cc1478af5072e006453a801515de1b2c07780c3012a06b4571401980ca043456f807f0486340463b813d15de291400c413d8206035c019813d06290a3e1c5806501de040c0868adf00fe044408782430066340463b80d715ce06f400c8aef128e251420884cb051d040e086810f0206))) (q (q (ReplayFast.packedGroup 6 0xda217cc57b0d3d0a861508c0285ab0e2c34c42d38b361232168c08100fa2c92167c1a507363124019898a80870df40218376859b04741da82e911890b1652885710f7d0b0e1e0842707cd05e60d281788563094c2a742a1919e286a0c4c15b0f8230bc0c440dd82b60edc4ca89bc8077037401d428f8782214206fc9d71875023606f808c851b09d4034428992a20a12132c46d0911044e089844a84c70ef423383fa834315f40d041f382c207ca130c081149509762888678849b16441874243894e1c2a052c4a7014903e62ae80f8848309ac4d3423f8a2228aa066cc49020e03442ca80cd010e00cc478819f049a359a11dc51d046108d628c874e845714442da42118be20df2078c0f103b9064602c8c428057069408381910055083e2218c08804f009c1928a56804f009c19583311595009e0138bde81f315942b9856b01f1082e3698c208413147436e41f3825a148c115413b8b0a2932024c51d04d604ec02441f1867a08920f7c09d01ed077e29189b2838f0ba40e3870c839315ec42f41c792821a320dfc459091906c608e83da831304740c441af85ea0bec02b8c048353162420d41a1892614a4263418f88ba0f9a0bac0811a35058e29582e082c3145411540258a2600920a4c00b0ae21c8a09ec2dd02321aaa09dc94903b904de1ac86c4826b09540d58135033604ec09b87c4827704d4690819e8273120409bc16f057104d622a845b0671048e24785830aad045e24d800a822b134c4ce405d87360172089c17502f6069422240038722000a088c2d50629043608e85f680a7066c029819882171ae438287028207147452440f985aa0c6206dc50d04620e744e440b988e220fa037c1d100de0a1a05bc4a5001501ee018801d03bd01e628d8be880ef163442440758a6a261a039c5390d9d01be4b484ac80d70f2c188841a80d307444cb405f8a4608ca02ec2cb0ffd01062bc89f280731e0c24981ae804f295c1968ad6802b128424d84e8802704744eb83da802308741a1827e801f081c51e400d8a2e1432005c3510dad001e29183be800b0db4094400385862372000c00105f2000405c800315d608ec0088ae88007000405c8004800300041c38aef071602da000c00300022b94002c00b15ba001c06d80c3001e29d42df81fb09b22bbc01386de8003003400380db00262ba4298800d000e036c0078a7500e600040098ae9001a002c56e800701b603140078a7500c2334466d89ef0e9a1704688800507e201e40f88305097e0c6c57740138576000a006c003001e0ea2001c00b15ba001c06d80c5001e29d40308aeb001a2b941468002801b00345748aeb0023003c53a8d1915c600fc00383e301b601842fa81c715ce135c1208d0700bd00360078a750022080c100800d15c607045724011800e036c0078a7500162b745758011142a2b92008c00f14ea004401f8ae30382001c06185be8023003c53a8061000e036c54e89ee801b001c061800f14ea08042df8ae480072a746688cdb13ce170468880030022213c03a81f315da0c9c25f869715dd002e005810300262b941f185890019004e003810300262bbc2088af507121024579800f14ea0cc42458a8501b601843eb88550e7207ac6684013800e040c1f880db001e29d4193838715ce08fc085400d950a328c003800b02060fc4061800f14ea251c4a283e3097e270c2068aef14f20c2a005cae9001e001c12b80f6800f2b9c005801515de004c0038ae50472003c53a820101de018404083af19b612fc683800d15da0b244e7869d15ed0036020832d1459002e1c48af50026001c572823901de003c53a820100162954575801515de01bc1c5838515ee2bc404486d080170054577800d001605042088110802b0054573402b887a05da00ac00715ca02041c3800f14ea0c9c0098239040203bc0308d5e800f004c077800f14ea0184003823504a62bdc5738081071600e4577832700562b8c0e0805d097e00541048aec80bb003c53a801301de001c11a8ae700722bbc193802b06ea2b8a01ec5190a9d00e60038ae704a62bdc06b801301de003c53a899109b22bb4408803d15e100ae01f8203042a0b3c03b401580ba12ec0f040078026003c53a801515de00ac25f84d315ee08f403580070406125c571400781de003c53a80690072001c020803f0cde2bb4571866b097607043198c6703bd01ae1c3800f14ea0c9c07785ca80570054577801304ae003c53a800b12462b8c01f820300d21724319825d00f626d200ac4d90056136400583a11369004e574801500262b9426c83e280272ba400a806f001601ac009838b070a2bdc578824f01120362009c06b15d20054037800b00262bdc12780d90e4e0aec3ce401395d2004c573823f02c2003c53a80610102336c688830300d60054037800d001603e4578808901b20934575828d15ba29a40a040f995d2004c573823f02c2003c53a806101f101ae0358ae681f313dc040853280d708fc040800f14ea01841c181b0802b2b9c5778013001e29d40358af1002a2b9411f838c802b2bbc009800f14ea01ac57880f9001600540d48af680d703e4005808907622b945778013021a2bdc12780d900d62b745738387001e29d40b0806105762bac14682411a220c0a086c387001e29d419381610026018412382bb15d62b9c169824119aa) (ReplayFast.packedGroup 6 0x163428b885e883b083427743e992d218aa043c087011211221e3c429090d07f624d85130a1a0f1c4d241b9837207f455b43bb877604a41d24113883a0fa442582cb02250b3616685e68c5f116c4d44619936e240a30bc47f0746153a308c5130b1a15e43894265889e0992306c11d12da249a0f8c1f10c7907d60e6895a81c71fe43bb409781c6025a01dc1f500750d5e1ab80570d9902c605889cb0761181e45d8091101117de47188ef120e28dc46345ef884e1f8a2f6c7850fb602443e341fd83722aec0fe8ac68bcb231c4778337120d11c602a847089ff056c27f44cb86661b1a00bc4cb002d170640780911179155e46982e9118513a62ab84e8872b17041ca45af8b5e23322e1c5c3120d177e40488bb01221e92247c4af1226123c48540ab8b0e02aa284c0730a1117662ec80c8826f00dc1a981368bb315c43b242f98a2a0be22e9c6e5065a1bc22e4c8b7114a0cdc45645c788461e922e1c893040e206a251c3b711b10d3e251834e8b83170446a82e305ce231a2e0c2e505ce22ea1a2c58d06890e4e2c7839285f3163417c45bd832a1b122dac58b02110d3e1a786d68b5f0ba446d45a78a3212f201cc58103da00e2288c5950b1e164c2c6804d147e14422d0c1ab05710916076824488eb11d423983ca86170c2c50345738b0a07b42b942db85b61fd22c1c3cd0a9d15ce19b803888d720444e7846a8aaf0cb41938bd688ab2a1c0fe8a8884a300cc17d41fb84a207ea185c30b03fe115208ac1151349151e357832d063e2a8a2a2c20d134a13ba26fc38509bd150e568831f15b10d66284850b01120d62299c5f50f860af227cc05b05f513b627684f88a630cf41b64511870225f212dc0e70472096c3178d071a2220e2283cab7063e2ad2282c0d70a89140e4d0892c89f32ae418f8aba89db0cb41938bc089d32b1418f8ac689c72afc56984f7159913562eb831f0bb1127e471846711dd0b6e3ed83370fcd035e06b8cf68257163c26a4017869221a4178845d0a3e0b6c1c08055002e127c05580c50ffe3092092c86906921efc092812b07cd0fae2b883ea89c315441ec418f884e0f040c744dd885206fa26dc51d102d1356290857913b113362c789d889970bc41a144c988860694667449983a21d6a1b2c36512fd0f8e1f1899d0a9d0a8624c82a0877f11841df42638afe098a0f2c1c103c9131e23a830c849b165412640db81b6142216ac06113dd00e62948038847b08f416a44ad855621fa253c0eb0d09079600f81e4848b091454943578a2e141a159c51d0391029e053805b0701044e089835701aa213415944a588b61b8c083819a82d703040b5429f84ee0a7a24bc63b0f6d11c6113887886f316441bc43c38a3a0f0c12044559432288c2a38b76889b0edc39a443d8186030406282b907d910c62a884ae884b0f0c116441d82260fa220bc42b037d104e0aa808b0335102e02a8059033d0ffe0aa8a6487f7113c238848887af1d8428443c78a6e271a1e1c745045d0a8624e82a0875b16441e34393889e1672166c01d015d0ace10b839b022505ae22a816b1351044e1e184510226041c2254289818220c213ec22d081608ba0f3c10702f5048e1ff8ce081bf0ed408e828907ad02e645c8857017222bc43d88b3136e1e7c13b82af114e037c456882b0726048c401827d050a18dc67c880d0d7e05541038503116e052410682cc8247037c456844f0b1e14742ce855d0ab2157c4158277055e160449386370c821b843218cf9052620340f381550a06111c12088ab08ca072c1da81230b52265c45a8527056622da06fc2770b02056c1db880d0c9a1944332865f091e124406f8728817302e445740df916a0eb445b40b9917222cc05c83f301bd02e643d882b08b6215c15780b907f605542d040b98b1e21ec415885704ee1d04049855f01720ae41208a710396265c45b40df914e21ec41588ad0826037c2088421037e0e52209c8b9116621ec415845b10ae0abc08c819902aa0fec3a080cf07a20902208c3b712da3382147c425051d103e21082d88623107420b831110210ebe054846103350ace1d782b2881b08bc606840b80aa07821bcc2090af6117c1bc43ff82b620a21fdc87b0c1609f61fd882a822309f408843fb83a6200a1fbc1a303310fce22f8790858303cc0584017802e0b020c8c017032104de00b813687db005c6164073802e01ca134c01704d10f9e00b8798832b005c0ca43db802e1b521e6c0170da10f2e00b8c2a81b3005c06c4037802e00da1e3c45b012601dc05243bf83be058412143b1816203cc2a743af8be21392166c8a5115622d43cf8583091e0b321d6c333047d0a76155829c8757056c048818a8753005c39181730f5e0d4428881370a161b4404d89ea874319f400640b38166266402a8024873314541a8800b0a16128430643978f5e15c40054395914e18444594359802e0d621c9ca6f114d0e360aa873086f707f4490437980ee04b21bacb57151607fc5a7436d812208921b5c44f09190da62278076868711443f74329885e0d5218bc74305010c3e1de8942861b10a4245430b8eba1b240c3818115f906c60d8811d0511025e04b83ac8613146c2a74067863e019a001c35f0005025e2e9809685830f1c1f640678582019c1ca8cd6860f0e8c240430385c2289425e4301801a0e7448f42fd864e)) (q (ReplayFast.packedGroup 6 0x1c43d88579108621c44d9845711ae0edc30682e31169037640e80710f620244421887102b6037422b88d70ea20d3c2fd40dd80e21ec443883c708ca0abc06e89b711ad027e00085b5060502364db881d04ca2394438884304e601c43d888d70d3a0a6c06f4071908623fc22d881d0eea0a7423c863719f2023413485150dc60664613809f02aa01c41fb85090a1a11dc44d408d91fe207448581f1011a226214ec8ff05b20ff416388e50872235c48288c910e22074210870d0d22190414e42c787fa2414344881d11fe0b1c23c863d0c4a123c464881d07fa241434483f111fe0b1c21c88d708f20f5422d8077121911e614e887087ab18f431f86250cb612bc2a883c3023e0f5221cc3f311fd0b1e16e828f058d0ff640e83fd11fe1844485881d08b6193404688990b221e1c48643fd90e20d3e31d829d8f6e1fc214cc4290d09045e14e829880271ec408b82dd05e2235c34e8012822f1ec40128117039623d4636815b077a18dc61882f9899610e214dc1cd0fe10a660c580910e822072046c275040e299414d815505560232134c2690b1a1a7c4828689069e0be446b845b068a22d427c82e703ba27b2038c843057a095c22d819f10ee022c40e82990b1a1a7c4828689044a188c31d875b00e10a6640e890b03e22264103875314c907c625c82431209023615e845b033204640cd808b04ae023413587f1103a07340f8408d857a116c0cc814d0232066c079808b00a6095c046881d015e0a6448281d303e307c4143429989721a7c44c852d05321732046c45b033602a42758579008204ac397804d105a26aa023c04701190e462bc84bd0b2615da129c4d304a6248a180c797023a2172158c8d1117e0b8c45641bd823a19ea09ac3cd010a04d20d3c42f08f1065633587fa80db01b450b41758816076a080c60f005d01b60178a0b0c1e1fea017c7ed1416206a011c9eb180a305a001c021005e00d4011838d060201b40ba85c500ca195c02685db0be6316404185d50b9a0ff40b381bd0b4231341098003079a17a4077838f1965000e10985cd0bd6069c25d861d0bae00a40808003073105d62c985f5056216fa036c30100420e342c68591006600d40ba806d0a0a13440ca804c82eb0c04010838d0b1e1634019803502ea12942f9417580420e3428885c50bd6091c03283010baa195c2ed83910b9a059c07781bd09ee313410981748caf163c2c68021006600d42524511860200841c6858f0b1a00cc01a87c3009a129660d8195832a1352180c8b90042164418080b8871b16441758bf9018a315c28843018b1e164445680290f3e197c2b5858d13aa0c045fc84e713950d5e3738ce081b70ef423386da8017148424d8705004a036c005835682770abc09d4367871a20ac252887b06661f6445284e7116a00a43cf83670e82200a1b3c7f3012218f4323865706ce1e0c16e8698871b0e34252c5190af222bc4d9844f02f50e3643d882b039631b431e833d114a00a43cf8741100602446738224868f152c4d2417b82f603141aa8741017d05ee0bd84b7011214641a38c4d06b60d5406a8508868f00a41cc417b8a3205ea070c0290a3203840bdc2b503fa0092070c4b7068e0e34019817702f603043a2848701c2023a243c519134a152c117438d890e0d6a1a3cc4d0a561c541aa431583b2075c01b43018a320c0425e84950a9d0c060f4854e855323d443381ed0fcd01c61548071005221d2154c2a908c2148c054819b0dd206942f38301068d0aa615484a50dd10aa62c7869f00e321b443a851b0552118443581bf0dd201c43fe882510d606fc18a846110e6090c4298207071a19c218ac1cf0f9d044608883148d3f15e434f46a589a2245a128c01d04a11a7e28f8be882870e8c0a141f78fe21fd424981f6863b15e418e45438a860c9c1968be08d3b22d421188d681c71dfc17180e283ef1f843ed87e708561fd20f2c519125607940fb45bd893614642ee8235097a00cc2de44ff90761e4c3fd882f104e21143d084fe8d33009445b4685916a239446b877f119107060e083d6863b118418e467d866e2cc233dc74709610c3e44e87b311ce23e413a830e8cf31ecc08e88d88cdf235c08e87b08cdb04743ee466b901204743c644138c7a18dc19e8cf9044a104c65e466993fe27d220fc3b50846107a332cbab064e141a32fc15b10f518ce28d809f068d18ae1758bf900a20e022ddc2eb0701158e00d802f05f60dfa069c0d301aa1522038c0710c550d2e18a839f13550aa628d8c26824f158c33d40c9824e22c2038c515184e0aa4064809f04da03dc0a6807081930adc064851507b601cc1a542a988c201dc2b082bd055209b40b48515184e0324039834b07d9129623080a90336148c2218c0484d311840548523184e066c2528877126a0c042dd81a50c66311c13482bc8b77053c2dd463383560ae412a889a8c5724d421e8731034a14222d0c0350de5159e0d289aa859b18bc1668c46860316342918459131e16742b0855d060114e64b3845900ee11042b0855d0a720c043a085a10dd10e8629a84ee872f0d4400683a10ae20e5a180c2a3060222341ed442b88ce1fa21e1c2e907b1044e2158112875310bc2b342fd84020bf216bc0ed05ad0e6613583c2872f0ea41cc839685fb0e1c17e40cf833e041c0674487801a0c041aa44498af6) (ReplayFast.packedGroup 6 0xa405880850af200b44d982a5034a026a016c46502f213fc0168493015a13f4403880f08562052056c885111e1fa443e40858036016c18384e701a5006e00d847509ce016c28c82bd020a153a016c8cb11f222743d9881f0122056c583401b80b600144168029017a0e64042801b005a076c3ab87490ef61bf438d86ef03ea1c42021c04309ce016c3ba85290ef5017612581e4808702b423a805b015a14642738013008615e405f871308ca017406581a50989032e28c857913660aec04d40bf800a016c41684650b2201340d584e70796004c014847300ba010a056c5270079017629485a3061d010e2948844800b00a4374845900b614642bc804309ce0e4c2ce81270ada15ac2b78005072201740ae40ab86022092021c45900b614642bc859d000a010a04dc2a3054a09ec523408f800a0102043c2b5074a0eec07c84bc80e7127425e405b80b615e422c834480b702ac02d8347009e015406f86a7015a03dc03983fb0135016e047834709ce126c12e831b0156007c28c83d7002612f40288029017e153c02b805b0d4e03dc043895900e5021e18580870195037e1a380ab03b2126c28c84bd00ae08ca055c0ab17f2023c06f854102a20daa06fc0ab01bb054424540ab81ba126c28c80ab06ce1432055c0df068e00a405985190a9e0374273849b04ba1a9c07080ab0606042c07b848900e6113c0d181170bba1f643cf83d70615042e07b83cc81c3163428c81c881bf03742bc858d012604f40e580e10e820aac06f879f10f620ac38088ac81bf0d1c28c85790b1a217c09e81cb0126023c455849b04ba042c05b82710902122c21088a70f3e037c41540e18b1a15e4070413d8a3215e42c6849b097a07f4070c44f1451037607084570b7a0d1c070808f089e139c24d825d063612ec27485d301de037404d4117989a0dca04dc49b04ba026a06ec34709ce023c24d825d063612ec2748519038213b411c821301b903862bc807681bb06cc318825e817f1e1408b81b8815b0d1c01e408f868e15e428c808f078a126c12e815f01ba03841aa8021017e02b424340e18af20da206ec4e702be204424d825d0af2146404783c501860304132817b06aa271c07082ab03aa00cc05f84bd051e09c41708487039608a42148153004e04c4009882b10ae15f40dd40b7856e0af2055c01d006614ac11a408f84ca126c11584c7011d026e0af8c4d06a9023e15c817b02bd021e00987e1060a1f62011c0870046146c22986f903b9010e28d84bb09ce261402a80aa8047114c28d86f908a6146c0118043011e0d3410781391365010e28d845306fa0ddc0438023027a010c079854f02ba134c25f80190c96163c2ce806d123a27944f882fd13b9008e28d845306a217640a480b70dae142c06e81710ae201cc222809b0045057628d837d0b0e010a09ec16f02721f22043c51b08a6163c2ce8787010e09ac2b084db0a3608bc15180a10b0504e62b082a6810f114c043813908a6163c28d8621088904e61cb808e826f06ac09c400d893600340eb81d90d720d4c01b41178f4e0c143cf410f8f8e1fd43ea806d0b5a1f2a083c48d120504161d188ea81c708a4049804a819310bc3ff403b843600ea033c10f04c1011e10f8c6c801309d40e98996800b15ac179858f0b1a001c29080090462222c1768005092a17ca004c5950a4212ec1c080a1000e33b40238521057a163c2c6859509760ddc60d8ced01a232b4071870700121f440648a35139a28c450284c301da019a064c0c90e0d038e2c7858d04aa0572064c58f0b1a165425d83771836334c0688cad06be0bac26a823c808f14842ca84bb0b1e163406a804700661ffc1bb40478a42165425d837f00060c52003c0070976178a003c00708c215e4054852110ee0ebc08380c907ce12f4126859c800f0224003401380262434220890d020a14dc48580c50026011c44c884301c621c428e826b04e61644120842503961cb433782850c7a12ac482869f11fd04163ba8013008e226448681050a4e210c438858105561474135859107b623ac343888d03961d6c31b863f0dc2196c2d4846511fe122c0e48298820b004c3a0890c81bb05cc09b40479086004c27785210af2011c06e88f4808f21c448680e3002613bc15787b10a4215e40ad80470c1623fc46b81cb10be08ec17589d4808f038c3d88871121a004c493863f0bfa18dc67c8c31023a09dc109877102b606241db8411022e1ca421a8cbd03160e3c156804681c713bc014890c81bb0e4c47f4013802623fa04fc957027a0a3a009c01309dd023625780718cb61382009c84300e21ec440e857901ba07c4071890b0b1a126c00989b30d3e115c46480b30cde024404f401381c6242c24d81f1011a23d406e88e5077a01c43d888711086207444c815b002623240598091020a1a8c2328435069e1a6a082c8f50f6222640ad83bd1086235c3378751000217ec2fc81e706061a2c6188105187610d41fa8af8802701c4071890b01ba2394009884281c7023447a8871108601c43d8881d01c622640ad829f069e1932071c81d03e2037447280710f62023447a8579108621c43b887730b2226cc34f84571192235c3378091066e038c3f887b7039a18f431b863f067a30c42fe8225044628dc0c6823705ad07c628c890c81bb10a4169808d11ea137446480dd1132)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac133826d03ba06d42a582bb003e1bd418980d9027e01b44e2899313d227f44ee838b0489007e005857903ba01d42bd85f5036e136400f803505f601b407240758af213ba02dc7f30c6e33e4007400b917220ac457805b11661f640e8885704e6027c28e85810172164400588ad0392229c1db8861002601d445b84911181027e02d88b31006215c2c0800b115a20ac13981d3030a22dc2488189114a172406d88ab0326229c04f88ae832712441db89528313016c4598803030a22dc248882b03a6215c13985810172002c456872d0486229c3cf83b7023a1a3a0c2c05b116620ac42b82730fb21da431e8625010502e602d80b88017002c4154069878a0eb421082d28017016c00588031166074c42b82730eb618f431287d9127a004c1068069116d002e4158189001622dc00688b30326229428e818502061c2445383950f3e1e2c08e86b10d66196c32083168017064c005807509dd064e0118189801a02e20c2c18508da22ba0c2c1850ac222e428e826b072602dc30b4185917220ac011851d032622ac006826b0206185c4538395089e0ed442b848d0c1a25e43cf418384f20a9a0bdc3df0859033e067819a80bf0c8402f405d85760172092c125085905e6175823a801b00140064175835a0ee42d3407385de01ca0b9c14f004d023e22c808e802300442534095802202520b8c0110e9905a6008889482bb00446684149802231aa09ec011196504ce4d280ba825f1ba41e6830882530ba40e880cb0aa6155425786d307850486618815b05f1045e0e685ac817f0bac05f410b84ae14c2082c66d0f9503e615b8169054903c622d819b0ace179a05ac0a90dc5020e49e820d00250206135899a80ff20bc3c980910ff501f60e687f680231d8c08280b500221de43b185010d861b04329810b01f21ccc3a585910391004638c80b501e21c3c040858d00221bb43b1807f010601f42ce839308ae1d5434a874a810301f4040857b0af21c643a5876d01f2189c29f40f180221bb43b1807d0102112428b874b01f21944085873301e20e4c09c89550e3205cc097811d12ed03c6376807f010601f43aa87290d4217fc078410b8b9e1c6207cc0110dda01fc03e85fd01e31d4438c401181e200443b1877d0a3a09ac117809d135604d42a740f181e21de438787190ec603e4082c76d000a1df207cc07d010212d2078c6fb0e1e1d8c308876d08b6073c3be808100ee07744f040118e3203c407c87330ec60af412b807f010601f4040870f0df6073410e80110c3e15541388c3112de1d5416f843a81f30af412b807d0102173c327833d01e2088438740f18e821df2076c40d04590396332832d0a0d03860e186ff183d037e0f68bc681bb0fa442c40d3895215441e1405f85ea0bec02b805e81970744046c2e9050618f431f8625011902fe0788232817b108c29740bb883a13ca056c637186217da04dc005121d01c61ba8455040608045a6406f83a20a1c03780710c7d002e353800a810f156c06885930b2a220c0ba82270176068c2c78d0d03c2023c2c6862c810b080412d4067817a10f202ec58d0b1e000c33b405b800a22ba01ec73f10d500363a0883d09ce004c43585850fd607b413982ab0526191431c875b03960902005c00d001500e617281d112ea1262019c5c10f4d00b6629822c8037181c0488a76800b15e428c83930136139c00d800500b6004c014802d0f661e8c3cf87a50f52021417187830d7a1a2c019402d80b60014273809b002600f401c802d116e0c14473801b061900e601c88d10fba15cc42e403980ba0ac417183370fb200e442b405d80ba0aa443381a10d6a18e4493883a80bb14a424983370f06220402e86c1030a196202ec3370db223cc3c1403d8136001445d88bf076e139c009805b119614a424987db0afa20bc42d81ed04e61c7a019c1210842122a016c01b005a00f4245800509ce00cc02d851908520c6418d803500421aec043403d807a00ce00d830d0d4900b600d800500b600b41c1897d09bd00b62738013013600b400d800500b600cc2a580bf0916017404185c905b6019c27480ad09da052c0a78201047207b45518a27152102b627382530bba1d82033c4bb0fa61d840dc405d805a00cc2a580050a32016c4028bd915aa019c5cc40338136139c00d800500b61464244854f00ba032c0698033178603a40568129178100ce2418033097604a45d98b9903fe00fc07286fb05a900ce0198b9701d202b2019c0e500c202b45ee82b506b625f4238803301aa2cac1688a47190e060c5c440d38196001404d84e70a32153c02e802d00b62ac456d8ad515760ad409480ed00ca091c2388acb14fe0b441b240cb800a026c27385190a9e017400d89ab005a020c0658ab115b62aec0768065048e25fc1b1836114fe2b2c079871c8197016c00282db0b92026c27385190a9e0174016801b0196150c5e384bb03fe2eda065c0050136139c28c854f00ba016c2e482db01a6006c24584290196004a069cbc903fe0cb45dc84bb17c5032e1b884670195019e0338bd0819714a447c40bf817e2ac40758ac6817f039c0728b92815b29cc19685ca8137006c35140858f6604cc3d4402d81ba006e0168085003600b41838440810b06ac3a04043860e153a016c519010a00b415d854e805b139c009804300b6001400d81f70a32) (ReplayFast.packedGroup 6 0x1fb408088c70f6e18f431b863f067a30c432185fd0cb630e414a8293002607ac0a687ad06da0964106890701fe26dc46a40ff8122221c3a880ff036618143018601197232a40ae89fb02ca11a451b414d8b2201e446383f311aa002c3bf85d111c5052608e87bc81eb147407a41478a461164031413990e60abc44e40ed956a085455f4011802203b2071c01101c50446008811082630044514411f80221caa084c0110e5d03de008839281eb004426640e980220d12073c0110e25036e00883ac8127004404940d38022064205cc01102c102d600881de80f3004403c4077802201da053c01114b1025600887ba8117004408440758022078a034c0111365018e008859c80c300442bb4045802207ca01fc2f1031e002c61285f102e500ee229800e804f009c005401f8022116c29180b50f7602a41d780a711060784118400f801e00ec477883b03a21f9a007c011003e20ec00788bf007623bc01f800b05ca23ec022888f04ea067447c872f11d901160088591003e00fc04988ec803f23b440a8045111e23ec008803f08b620ec01d88ef0012007a022c8fb002200fc01d806911dd0066172800a801f23ec00c8011008a223c433827711f6146c01f846100ee2fb447c849101022054007864d0cba002c41d81d30cc618244684045802200fc1df84b911dd006600c88ee807f23ec01d883b007e23bc47687a911a2011440a81d300a3027c0de40458f520474433851d04d6249c31e863f0c4a196c06988bf0a7212ac47c404385d210c41e1403f807620ec43388ef007e23bc3f388ed0892298447c403f90ce20540e987e70eb618f43128931010623e201dc01911f5007e03b88f88033001447640118022007c2cb803b00320bac119403b9502004200cc01105d600440a6814702a2002c2cc857b033e006401d803f138a253c4fb81870b8e047a01fc57900d900ee00f897112f6086c0004019801600442bc85590af6157c40d8809032a0b9c4c4898108460144339841b101d0046008800b06620044005835d003e165c2a78325065624cc00c892e8023002c008893b008624cc01d831f125d00ee03a85790af6004401d8197003e15e42cb8045123900ee25f85790af6007c494835d0b2e015c50f854f05f624dc26980db070a1684490809512390046031801f0af215ec008839f007e010c51c8a5305ea2824164869706be2594190808b007627da021c06306ba007c2cb84010d4a153a01fc32d001500460058011065a002c2bc857b05ea03a2008c00b00220cb4074800a8023062452f801f146615ec2bc85970b32158c031835d0a9e004421683f1080a268c01f837d14b6015c1c282fb006a2a540b88a0c807f15ec1ae801f0b2e153c519800b00c615e41658a1f09f20c844af898307a6274c07b803e80230d7400f85970a9e28cc2bd85790b32158c005806313a6004452d82cb143e13e419080f712be260c1e9803f879a061c101803e8023018c4e9835d003e165c2a78a3301ce15e42bd82510b32158c1af806106660e1460081af0d061a0433f82bf197221bc008833f0682290c21784f5079a06ac021863302ee0fc420289bb13f6268a045c4d90115018e07a8063122a02e40a5893a81eb002c00f835d0b2e153c03180f5026202e42ac855f065a04e400c814b082904e6529840901d104c60be800b00320cb44cf40f581720d7400f85970a9e16642bd86a5026203d449d4131801616642bd824901eb122421640e9949e0c9c497406382620d7400f85970a9e15e4031817d01cb1344277406386ba007c2cb854f0a4e15e407281cb03ba0f4403187e1074215e44718837003e16642b085970abe239c1468503110a0ccc09c85e1088a08bc0bb80a906e1018e00f835d0b2e153c2bc80e50b421d640ee821304a602e42bd8063127e28ec5318a1304720c9c1c3820105fa18d426080f5038e1f72031c06307f2007c5198933141a036c1c4823904020522072c35d003e165c2a7857901ca03a404588df045a01b44fc83f913e103a62bc80e909dd03d62bc87ec81d3007c2cb854f0af214d400587ed0af61f7420f87f481cb0d7400f85970a9e01d4269808b0fc102e62cc85590af6157c2108485017204c420c87b881b7007c07480ef125102e62cc8421090a025c48a80b9028a244205cc57b023e0fc43dc40978662002a045c08b012e247410089dc812f080c1bd408b803e24a44f281ff14050116119806c807f007c5198a43008a257a00fc01f0af213cc13581dd030a15e40ee80f5092a0bac05c808a803f007c01f85990af215ec2cb84f304d6077406d821105ea022e045806d145d022e0458806807f022c00585790af6062452082f506be13cc135854b03ba299c4f880e5071600fc04b4189864e002a045c5790426077404585790af6062407a849505d602e41ca895c8313084c04580e50af20616036891c81cb002c00f85990af215ec2cb80db064e0cb44af895d04220bd206dc57909e6152c0058579064e0cb419880db00da27c206dc0f3003e16642bd85970be228241bb8a53015e0ec421680210695022e2cc801f0b2e022c2bc857b01b60bd410880e50016125419389250432247206dc0db011616642cb83810af215ec1ca40e593e2086451040db93da086450e40b98b32165c315409f85ce002a00fc35d00ea12fc1f885790aba)) (q (ReplayFast.packedGroup 6 0x24d44db82d908420074057802100ae102c04c8823079a00e401180db01ae026c1ca834b00da138c0c48baa815f02bc2108005017902be08c86e3000e116c0cc89ab01ea0af403d8079015d00764d5811908b6066407a86e3000e0af403d8079003a05b4057cc57015d01ee0d280050b263124167807b02ce0a2c2a740f588b606640d2893507960e6c0ab845b03320b6421081a5126a0f2c05b826d000a001c3718079015e007406b80bd81b6008a00dc01309361464002800d005202f400e802108d601a4042803b060602cc00d87850bda0414000401b8166126c00e8303022a03f4012804f107a006c07f88bb10b61e8c0f6811d151203d45ad40ff80ba234a00dc86b03da2d6400d8b1c81fb12ec07e8403103103f643581ed169a2c4400dc19500361eaa05ec49b001a1b1c06780bf0a3201a404280bd0d5208d207dc82f000a006401140f780461fec04187ca80170e9c00540f58646002a078c32f001503be182800a81d310bc23140e5885e1202070c42f08f90366217835a81af10bc623400f888e003a06ac44b001d033e1a8800e817f0d4c00740bd887e003a05bc46f001d0286221800e813711b4007409582de003a049c3cf001d0216228800e80d7113c00740658792003a02fc58f001d01562c4806a80a311fc49c847c8037084c00d404992c220ba01ac27504e6214a016c7470db212bc34885530ebd00461358967002200b40a38741194a0284097402d8e82003400880070a3a03dc135854f04aa00b40608241045e01540f083d101c20ae2016c26b0a3a00440038424802309ac008851d057a00b400680030092025417a80f5010a002c2a781ef00a204d4277842d029e052c29a84d107e219a42a3880509d213b42a180fb01de08e407e816880230214001800d04d6147401a839505ea175c03184630a9e0144277842d099e0f240084035810a09ac006851d006a01940284035800609ac006851d00be00d413e4065810a002c006802300ca0b9c00188d2810b147453e817880cb000c21683f100160034011896704d6147410985d700c6114c007896306de02842a7852709de12fc29e823f09a2134c29d80d9007213a427680b7027e202c0428239057a03bc63085470676200455540518a9e039401340038206014422b82b300ee01d401c87410006003c135851d0426329406b802d05d61ffc2ea85c50bb608e4032833b01de04f2028c103001e024c135800d0a3a1d042a78255067213bc268853b013601d40318c61000632944c5805081370ce422e80bf01360304212409b88ba002c04d86750a860f7c1f289b90282054a04dc3c1084e1baa028c2eb08f500e64808051121e211401c889d0136003c00387b3017a26dc33c40bd82b61bdc3de409b921e014428e80f71201014604d8039017a2404067800f0226014204dc901082e014640f88450136008c0e980bd0f66014446c40cf908a207c04d802303a600e444e8c6d0c6e30c405e89010f66056c30585a5086a26dc25140bd9202033c4878845103e026c01181d3007222743bd845b18da182c31e841302aa189412b80d5119602f43fa40d5857a30a409740cf807204e205ec4fb0015026e04d89008073240404d890f0fea008c42289010b2201e4465800b007221ca052c40f014902b612184b9004502a622c80e881471164034409d8686003a049c0490411021e23080e8810311140074067842e003a02ec2e3001501262c98049045a012403380a900b9019e2c98230809316540248227010e066a024c5950b1e16342c8800702fe0af406b8c53019e0cd4054897d009216dc2ea85c50bd2176c07787cd00ca246464040498b2a102c1c6400787e6001c00f8395000e0fcc00f82f5009213ca003c00b07e6116c2908041000e04ac03480f101460bac00182f717de1354214834a8093024c02482eb0bad008e47e809d00460fcc46a402391fa027422d8023112621b415788410102019c0078275076e02b461b890902aa01dc0cc85c301a902b647e809d00ce116c23283c7093d0276420802311261eb408688d5023a0274007815b076e05242d28122813b23f404e826511c502763d68841021a235408e802311261f04017c63f0cb602f40054023804600bc007876f108202743d688fd020202b41e3890901fe11d415e409d813a23f2056c84108ae116446a83b711aa0574436402f8b22040440d80ad10da23f4484807700f2116c46387ad0fda210401787b701fe18f408582bc815b040405687ad013a04b2056c10d1082008c24f859111aa047447e890900f221b40568960821b26dc47e402391fa26dc08089090046235403387ad04ca238c0058395005e108c08688408213146c031406791fa04242c7809d1126019c4844109810223f206ac11906ad02764208081103621b43f687b70c7e196c0a6890880cf116c03b807900cd020604080f512110206084845b121204c428e826b194a0204051809d0bca20145fc85da80cf019c483881b040e030406a816b0c5e17944be81a3034a2f3c2d28bd480cf0a5c033881b052e1dbc31782cd02aa26ac23783ed055621b44de864d0c761fb43db88408203164447e890901261eb42c8810111aa23f40a3890900ea21b42278841001e0edc0aec3950c1904062c888fd0566242207fc86d04e616041558591052e1dac40d88fd00f2) (ReplayFast.packedGroup 6 0x17b2003c903000e236c0048459108e002c047851f1042028c44f800f0c220c744d58c2717da00e4093856f00be081c00a841106ae23a416e82ab08e60e440268c4d0191003e42388db0f6a147c051889f011e208422c800919c218dc67c801511d2006c0228065013600e41ff800e803733e41db815b0242028200ac009005e3382005c007108e116446d8023001600543da801b113e028c05a85150c3600e404f8780803723a40118847076a0024670863f0cb6027c1ec40158046211c004801f0086021c410861b113e00e410380470caa0d5a005c023108e116400488db003a227c00589ab0136027c208400b908e236c22c801d113e09d401187b50016017c04d8147013e012430d84210361002e46d8459003a227c1db800b08ca0f1a005c7b5108e0024091400780aa240c46d88cd108e002c00385210f6a01ec1db805d0c1a21d2005c00b0aa6154441088471206002446d88cd0fee1da431f865b00ba0f62005c821108e01f4423800b04e621d2005c8cd11b6208442380551206002414286370c7e30c42fe806b11d2006c005889f076e0eac4a587b50b3e184400a406b876a15fc2d940559206008c00488cd11b61fdc094884680a3004c10680388093019400780810b560c42022c0cf0d8d010e05c80ac8083025404c812c805b0044278401d8036047c01c85910082008c004814700ea00341e3809b0b5e0edc432401b8036011404a812d0b362fd200dc01d003600b428d80a2805b007400d8005004601540068009001600b442d88bb00920edc31e86370c4a0bfc0288012805b00240028023001a00b440481290f8d00b60048023001a074c021827310ba0ba401640438046074c004800d07e2023414287a510ba181c31e86370c7e160419e86430bfa1d9c1b6818d031603ac25681590d5a0a5200dc06b001a164402a801d11a6006c3c3802300da29ac021401b80d60034074801a80870a1c31e863f0c4a196c02188c280370034469806b00aa0074435827310321eac3f588c3023a1edc065863d004619242738013003600f40d0803880d701540068591003a21ac084803b14d6015e3d588d3076e2584419860d0c7a184c04f88190fd603c401181cd040a139c01e401d90ea240c2c0800d11b6002c1db805504e61ed430a8591003a00e44b0860d0c6e16cc24880230d3e0174466401d801a236c481800b076e21d402a80a9119a09cc3da88db0c2a1fdc30680cb05ba008c01280b3003901562c8800d0ff61e4c41a8847107a00140048079001620bc07d86d90d1a18943238777066e03dc01c405189ce008c036809f0961002e035800a801b18640068023136e01440068011136e008c00c88c30e5a015402b8038803300644354057801a02ea00cc019107a037440c4055907a00d44cb4051907a240c0e98011103100ae02b8796801b00ac052802b12ae146427383e3084e003402884bb103221ac3f5801303da20f40e687b70c7a184c1028097173901462f7802b80a200ac25d82c280a301440a28427005614641e0807309ce049c3924051884e041c015c14507c20a8405583e50b3612f422e808508ae16541e084f10b1206a402a84190116034c1d483130056031c02840ab87ca166c25e808508be00340558667006300c413c8c1f0bc2277a055c3e50b3612f422f845d001a072c0428457023220f440c88c30f560a1c048863f0bfa062c0ad8890814b255c481405181c2021402840a194ca00e204ac0370a260116022859101ce240a022c029006f00dc022803700460284052886b012a0de42ab80dc814b00dc41e4095920600de2e880a5006e116c03b80f909d6128404a856904f214cc4d5814301c90256052845b00ee13ac250803701f20a9c4d580e509920e8c287409381de098a044c3590a1a014e1ce8328806f025415380950306116c049857504f603540448053006d029601180990149028604c88210142116c2c880e70132146403b80a50045028604c88188127024c05f80d48133001c0088902803b058c00e800080f7017c0358062803b00743da40578ffa024442d4021806a0a0200ec8210122233200ac44d007100264db8015003a047400488da803b00244234015802a00243da400b81360f1a004c9b7002a0014008802300da06540ee8009037e0bd41ca8bad09621acc314864101561d6c3c9883500fe20bc08d82251626002c50882eb01d900262148421000a004400a89b7032a01b4011800900f20e5405580dd096220d410588368013002400e801501a204642d887b48013001400e801501a226dc08c8011004616c40048194803b007400282eb0022077403685b88013163401c85910f3600243c9401d85d60054068852d0b6e06043da401588b6122408c86e3002a03cc15e80c501860b6422d8199085204da00ac119003a0b6422d8199136e00540aa8429000e24d41e6813308ca008405b8437108e208443a84350d36125c3fb402180720f6c4238821113e045c3fb4015803a046422d819905b2001c15e826f034a1e3c066824f04ae10a401080e5014200542b2850f00ae211c03e882080af00e44238821008e227a00ac00704de093c125878f0222005427284f0802b039c00a869f09e50056003801509661492010c1a501ca025200ec45b00ee001400381190dc606644d580f5057a01ec03c80e3034a))) (q (q (ReplayFast.packedGroup 4 0x10841ee806104e209fc31b869311c203bc4e840178022000400684ef000e001425d809d0e7a31340e5801302be0ccc00a87e507de0ecc21084330d3618ec3308017006a09fa00bc001001a024c41b401580a61512008c00109de001c00284bb013a3134014801701b21cec007c039000200340d3873d001619f4461400980d200c404240078c32000600a80090002010401a8007002220643f587690c7a189400780390052020c011400f808221ac02d8890800300240038011000204640b180151032234c00787eb14ba230c00581cd0252008c2ee84e703f200f45884015801220f2000c0090e2e0004007c0070022002441e851b001e00ec03480210c6e190c40c87eb0012001c43588910276016c028400f800e002441e801100ae21aa000c0090e2e002400380111032234c461800b00022664160873b00ba101a005c8190f5602444614009800e001400480370015002600380050022077403680090016116c0078109037e053c4b9400f8016001c22d8077000a00440ee806d0012003c4b986e30332039c0258155021e15344d582bd00e20a4405384d703f5003e005814f05b1002e00380050022077403680090016146c22c800f12e6018a007c14f037d002e003800500220774036802300120e5417a8b5114ba2c4c2ef807f00de) (ReplayFast.packedGroup 3 0x2c09282c48017001c27780010052003428c80730632003c002801314ba238407788190fd620f40e6800b1629003e00084ef000e1464007805f010a018a007c011000e13bc000800f002e0fac2d34017800200342778007000a069c39e8519002201cc18c8349005226643f5801307c6005c59081ed10d5005e000800d006600ac07780de801f000400684ef000e00140d3873d0a32003c0bd81510bd2018a007c00109de001c0028519002201cc1a48029004a0364058800e8023001c27780010a320014009800d0396313429584bb096e0c6404e80110b1a005c39680690112162c0278027107a0004006873d0afa)) (q (ReplayFast.packedGroup 2 0xe0008003000e008c00c88c2800f139c002c02d001e053c2778007000a0004005894d001e00a400885190cce002402c852b07ce00346268319002605d40f480c301820314144854f109a152403380150389004e25d8026802313bc00082f1000e1464007845d0b7600fc000400b89de001c0028001001a) (ReplayFast.packedGroup 0 0x89b712060014000800309ce1cb4106803900461fac41e828d1121))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27599 : (runProg 6 (evenMask 217) (s27599,get4 s27599 0) p27599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h85 h92 h94 h96 h100 h104 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s27599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5233 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z6404 u85 85),Z976,Z976⟩,Z2220,Z3469⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5551,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6731,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2453 u127 127),Z3690⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5848 u48 48) u60 60) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1765,(R Z6920 u85 85),Z1765,Z1765⟩,(R (R Z2744 u54 54) u61 61),(R Z4195 u91 91)⟩,⟨⟨Z653,Z6138,Z653,Z653⟩,⟨(R Z1976 u104 104),Z7316,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5310 u56 56) u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6466 u85 85),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2242,Z3528⟩,⟨⟨Z289,(R Z5655 u100 100),Z289,Z289⟩,⟨Z1485,Z6756,Z1485,Z1485⟩,(R u121 Z2544 121),Z3741⟩,⟨⟨(R Z462 u12 12),Z5978,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1820,Z6968,Z1820,Z1820⟩,(R u126 Z2816 126),(R Z4328 u91 91)⟩,⟨⟨(R u71 Z742 71),Z6204,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R Z7506 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 (R u63 Z3219 63) 64),Z5008⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5406 u60 60) u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z6572,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2334,Z3570⟩,⟨⟨(R u71 Z320 71),(R Z5732 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1663 1),(R Z6822 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2629,Z3808⟩,⟨⟨(R Z545 u91 91),Z6020,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1894,(R Z7068 u80 80),Z1894,Z1894⟩,(R Z2873 u127 127),Z4524⟩,⟨⟨(R u65 Z840 65),Z6284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2112 121),Z7605,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351,(R (R Z5066 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5474 u48 48) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6640,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u126 Z2394 126),Z3632⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5800 u48 48) u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1714,(R Z6886 u80 80),Z1714,Z1714⟩,Z2658,Z3880⟩,⟨⟨(R Z621 u15 15),Z6076,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u40 Z1925 40),Z7121,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z2953 121),(R (R (R Z4666 u48 48) u60 60) u124 124)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6354 u85 85),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2175,Z7800,Z2175,Z2175⟩,Z3413,(R (R (R Z5163 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5275 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1038,Z6418,Z1038,Z1038⟩,Z2224,Z3489⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5561,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1352,Z6735,Z1352,Z1352⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3707⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5860 u56 56) u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1788,(R Z6932 u80 80),Z1788,Z1788⟩,(R Z2767 u85 85),(R Z4227 u48 48)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6154,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7370,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z3058 121),Z4929⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5353 u90 90) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,(R Z6484 u85 85),Z1118,Z1118⟩,(R u76 Z2275 76),Z3534⟩,⟨⟨Z293,(R (R Z5673 u48 48) u100 100),Z293,Z293⟩,⟨(R Z1499 u85 85),(R Z6767 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3763⟩,⟨⟨(R u76 Z479 76),Z5986,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1827,Z6985,Z1827,Z1827⟩,(R u63 Z2836 63),Z4380⟩,⟨⟨(R u71 Z749 71),Z6224,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u40 Z2052 40) u48 48),Z7535,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z5034 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5419 u91 91) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z6588,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2345,Z3589⟩,⟨⟨(R u71 Z325 71),(R (R Z5745 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1689 65),Z6848,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2640 116),Z3830⟩,⟨⟨(R u76 Z581 76),Z6036,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1899,(R Z7079 u80 80),Z1899,Z1899⟩,(R Z2877 u127 127),(R (R Z4548 u60 60) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6300 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2121 121),Z7617,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5490 u48 48) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z1222 96),Z6652,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u63 Z2418 63),Z3647⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z5814 u56 56) u60 60) u124 124),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1729,Z6890,Z1729,Z1729⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z4094 u48 48)⟩,⟨⟨Z628,Z6100,Z628,Z628⟩,⟨Z1955,Z7154,Z1955,Z1955⟩,(R u121 Z2957 121),(R Z4683 u56 56)⟩,⟨⟨Z919,Z6366,Z919,Z919⟩,Z2185,Z3425,(R (R Z5172 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5287,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,Z6428,Z1049,Z1049⟩,Z2233,Z3505⟩,⟨⟨Z267,(R (R (R Z5570 u48 48) u60 60) u124 124),Z267,Z267⟩,⟨Z1361,Z6741,Z1361,Z1361⟩,(R u57 Z2512 57),Z3715⟩,⟨⟨(R u65 Z428 65),Z5958,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1805,Z6946,Z1805,Z1805⟩,(R u126 Z2800 126),(R (R Z4248 u60 60) u124 124)⟩,⟨⟨Z685,(R Z6176 u80 80),Z685,Z685⟩,⟨(R u7 Z1993 7),(R (R Z7428 u80 80) u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5376 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1127 u85 85) u94 94),Z6504,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,Z2310,Z3548⟩,⟨⟨Z297,(R Z5694 u100 100),Z297,Z297⟩,⟨(R u63 Z1568 63),(R Z6786 u80 80),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3782⟩,⟨⟨Z493,Z6000,Z493,Z493⟩,⟨(R u40 Z1836 40),Z7024,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u63 Z2842 63),Z4408⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),Z6244,(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R (R (R u40 Z2056 40) u48 48) u56 56),Z7545,(R (R (R u40 Z2056 40) u48 48) u56 56),(R (R (R u40 Z2056 40) u48 48) u56 56)⟩,Z3320,(R (R Z5049 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5427 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6604,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2380 126),Z3595⟩,⟨⟨(R u71 Z329 71),(R (R Z5766 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1698 65),Z6860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2645 116),Z3839⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6048,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨Z1905,Z7087,Z1905,Z1905⟩,(R u57 Z2945 57),Z4630⟩,⟨⟨Z879,(R Z6318 u80 80),Z879,Z879⟩,⟨Z2136,(R Z7667 u85 85),Z2136,Z2136⟩,Z3375,(R Z5107 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5501 u60 60) u91 91) u124 124),Z141,Z141⟩,⟨Z1235,Z6692,Z1235,Z1235⟩,Z2431,Z3666⟩,⟨⟨(R u71 Z361 71),Z5828,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R Z4121 u84 84)⟩,⟨⟨Z641,Z6114,Z641,Z641⟩,⟨Z1960,Z7241,Z1960,Z1960⟩,(R u121 Z2961 121),(R (R Z4701 u60 60) u124 124)⟩,⟨⟨Z940,Z6374,Z940,Z940⟩,Z2189,Z3441,(R (R (R Z5185 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5296 u48 48) u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z6452 u85 85),Z1082,Z1082⟩,Z2238,Z3521⟩,⟨⟨Z284,(R (R Z5579 u60 60) u124 124),Z284,Z284⟩,⟨Z1461,(R Z6749 u80 80),Z1461,Z1461⟩,(R u121 Z2535 121),Z3733⟩,⟨⟨Z440,Z5968,Z440,Z440⟩,⟨(R Z1815 u100 100),Z6956,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 Z2809 126),(R (R (R Z4307 u60 60) u90 90) u124 124)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z6188 u85 85),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u71 Z2016 71),(R Z7468 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3205 126),Z4968⟩⟩,⟨⟨⟨Z35,(R Z5391 u90 90),Z35,Z35⟩,⟨(R u7 Z1135 7),Z6518,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2320 u46 46) u61 61),Z3564⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5705 u56 56) u60 60) u100 100) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6810,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u116 Z2598 116),Z3789⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z6008,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1883,Z7059,Z1883,Z1883⟩,Z2855,(R (R Z4487 u48 48) u100 100)⟩,⟨⟨(R u1 Z814 1),Z6264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2091 57),Z7551,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3324,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5457 u48 48) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z6628,Z1194,Z1194⟩,(R u126 Z2388 126),Z3611⟩,⟨⟨(R u71 Z333 71),(R (R Z5784 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1704 65),Z6866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2649 116),Z3861⟩,⟨⟨Z606,Z6060,Z606,Z606⟩,⟨Z1921,Z7099,Z1921,Z1921⟩,(R u121 Z2949 121),(R Z4651 u48 48)⟩,⟨⟨Z909,(R Z6340 u80 80),Z909,Z909⟩,⟨(R (R Z2161 u46 46) u58 58),Z7712,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385,(R (R (R (R Z5136 u60 60) u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5525 u48 48) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1279 121),Z6715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2448 u127 127),Z3675⟩,⟨⟨Z387,(R (R Z5833 u60 60) u124 124),Z387,Z387⟩,⟨(R Z1761 u100 100),Z6901,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2738,(R Z4167 u84 84)⟩,⟨⟨Z649,(R Z6124 u85 85),Z649,Z649⟩,⟨(R Z1972 u104 104),(R Z7298 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4715 u60 60) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6390,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2207,Z3451,(R Z5198 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z6406,Z982,Z982⟩,Z2221,Z3470⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5552 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6732,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2481,Z3691⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5850 u48 48) u56 56) u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1770,Z6923,Z1770,Z1770⟩,(R Z2745 u61 61),Z4211⟩,⟨⟨Z654,Z6142,Z654,Z654⟩,⟨Z1977,(R Z7332 u85 85),Z1977,Z1977⟩,(R u57 Z3032 57),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5321 u90 90) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6468 u85 85),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2244,Z3530⟩,⟨⟨Z290,(R (R Z5656 u48 48) u100 100),Z290,Z290⟩,⟨(R (R Z1495 u85 85) u94 94),Z6757,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u121 Z2550 121),Z3750⟩,⟨⟨(R Z464 u12 12),Z5980,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1822,Z6970,Z1822,Z1822⟩,(R u126 Z2818 126),(R Z4340 u91 91)⟩,⟨⟨(R u71 Z745 71),Z6206,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),(R Z7508 u85 85),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u63 Z3220 63) 64),(R (R Z5010 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5410 u60 60) u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6574,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2336,Z3572⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5736 u48 48) u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1666 1),(R Z6823 u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2632,Z3809⟩,⟨⟨(R u76 Z574 76),Z6028,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1895,(R Z7069 u80 80),Z1895,Z1895⟩,Z2874,Z4531⟩,⟨⟨(R u65 Z845 65),Z6292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),Z7612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5479 u60 60) u91 91) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1210 96),Z6642,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2396,Z3642⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5805 u60 60) u124 124),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1723,Z6887,Z1723,Z1723⟩,Z2659,Z3881⟩,⟨⟨(R Z623 u15 15),Z6080,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u40 Z1928 40),Z7138,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z2954 121),(R (R (R Z4667 u48 48) u60 60) u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z6356 u85 85),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2177,Z7802,Z2177,Z2177⟩,Z3415,(R Z5168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5277,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z6420,Z1044,Z1044⟩,Z2226,Z3498⟩,⟨⟨Z247,Z5562,Z247,Z247⟩,⟨Z1355,Z6737,Z1355,Z1355⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3710⟩,⟨⟨(R u65 Z422 65),(R (R Z5864 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1790,(R Z6933 u80 80),Z1790,Z1790⟩,(R Z2769 u85 85),Z4239⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6160,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7404 u80 80),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),Z4931⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5361 u60 60) u90 90) u100 100) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z6492 u85 85),Z1121,Z1121⟩,(R u76 Z2281 76),Z3545⟩,⟨⟨Z294,(R (R (R Z5678 u60 60) u100 100) u124 124),Z294,Z294⟩,⟨Z1553,Z6771,Z1553,Z1553⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3775⟩,⟨⟨(R u76 Z481 76),Z5988,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u40 Z1829 40),Z7009,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2837,Z4392⟩,⟨⟨(R u71 Z751 71),Z6232,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u40 Z2053 40) u56 56),Z7539,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,Z3317,(R (R (R Z5040 u48 48) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5420 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),Z6592,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2346,Z3591⟩,⟨⟨(R u71 Z326 71),(R (R Z5748 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2642 116),Z3833⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z6040,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1900,(R Z7081 u80 80),Z1900,Z1900⟩,(R u116 Z2911 116),(R (R Z4583 u60 60) u124 124)⟩,⟨⟨Z864,(R (R Z6304 u80 80) u85 85),Z864,Z864⟩,⟨(R u121 Z2123 121),(R Z7636 u85 85),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359,(R (R (R (R Z5086 u60 60) u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5492 u48 48) u60 60) u91 91) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1223 96),Z6660,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R Z2423 u15 15) u48 48),Z3649⟩,⟨⟨(R u7 Z342 7),(R Z5819 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1734,Z6892,Z1734,Z1734⟩,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R Z4114 u60 60) u124 124)⟩,⟨⟨Z629,Z6104,Z629,Z629⟩,⟨Z1956,Z7174,Z1956,Z1956⟩,(R u121 Z2958 121),(R (R Z4685 u60 60) u124 124)⟩,⟨⟨Z922,Z6368,Z922,Z922⟩,Z2186,Z3427,(R (R (R (R Z5176 u48 48) u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5288,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z6438,Z1076,Z1076⟩,Z2235,Z3512⟩,⟨⟨Z268,(R (R Z5575 u60 60) u124 124),Z268,Z268⟩,⟨(R Z1363 u28 28),Z6742,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2518 57),Z3716⟩,⟨⟨(R u65 Z430 65),Z5960,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1808,Z6951,Z1808,Z1808⟩,(R u126 Z2803 126),(R Z4291 u90 90)⟩,⟨⟨Z687,Z6178,Z687,Z687⟩,⟨(R u7 Z1995 7),(R Z7437 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3197 126),(R (R (R Z4950 u60 60) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5378 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),Z6506,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3550⟩,⟨⟨Z298,(R (R (R Z5696 u60 60) u100 100) u124 124),Z298,Z298⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6794 u85 85),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R u116 Z2587 116),Z3783⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z6002,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1871,Z7046,Z1871,Z1871⟩,(R Z2848 u56 56),(R (R Z4415 u60 60) u124 124)⟩,⟨⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R Z6248 u85 85),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z2083,Z7546,Z2083,Z2083⟩,Z3321,(R (R Z5052 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5429 u60 60) u91 91) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z6614,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2382 126),Z3596⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5772 u48 48) u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1700 65),Z6862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2646 116),Z3840⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6052,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1914,Z7088,Z1914,Z1914⟩,(R u57 Z2946 57),Z4632⟩,⟨⟨Z882,(R Z6322 u80 80),Z882,Z882⟩,⟨Z2151,(R Z7672 u85 85),Z2151,Z2151⟩,Z3380,(R Z5111 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5504 u60 60) u91 91) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1239 57),Z6708,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2432,Z3670⟩,⟨⟨(R u71 Z363 71),(R Z5829 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1757,Z6897,Z1757,Z1757⟩,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R Z4123 u84 84)⟩,⟨⟨Z644,Z6116,Z644,Z644⟩,⟨Z1968,Z7265,Z1968,Z1968⟩,(R u121 Z2962 121),(R (R Z4703 u60 60) u124 124)⟩,⟨⟨Z943,Z6376,Z943,Z943⟩,Z2194,Z3443,(R (R Z5187 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5301 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z6460 u85 85),Z1088,Z1088⟩,Z2239,Z3522⟩,⟨⟨Z286,(R Z5581 u56 56),Z286,Z286⟩,⟨(R (R Z1469 u30 30) u61 61),Z6750,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2538 121),Z3737⟩,⟨⟨Z458,(R Z5972 u80 80),Z458,Z458⟩,⟨(R Z1816 u100 100),Z6958,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 Z2812 126),(R (R (R Z4308 u60 60) u90 90) u124 124)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6192,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u71 Z2018 71),Z7494,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3207 126),(R (R Z4977 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5395 u60 60) u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z6522,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2321 u61 61),Z3566⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5715 u60 60) u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6811,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,(R u116 Z2602 116),Z3801⟩,⟨⟨(R Z519 u15 15),Z6014,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1885,Z7061,Z1885,Z1885⟩,Z2857,(R Z4499 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2093 57),Z7553,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5462 u60 60) u91 91) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u32 32),Z6630,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u126 Z2390 126),Z3613⟩,⟨⟨Z334,(R (R (R Z5786 u56 56) u60 60) u124 124),Z334,Z334⟩,⟨Z1706,Z6868,Z1706,Z1706⟩,Z2651,Z3866⟩,⟨⟨Z609,Z6068,Z609,Z609⟩,⟨Z1922,Z7100,Z1922,Z1922⟩,(R u121 Z2950 121),(R Z4654 u48 48)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6348 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7769,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3386,(R (R (R Z5146 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5530 u60 60) u100 100) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1280 121),(R Z6716 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2450 u127 127),Z3677⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5835 u56 56) u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1762 u100 100),Z6910,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4183 u60 60) u84 84) u124 124)⟩,⟨⟨Z650,Z6126,Z650,Z650⟩,⟨(R Z1973 u104 104),(R Z7300 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4716 u60 60) u124 124)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6392,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2210,Z3454,(R (R (R Z5206 u60 60) u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5261 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z6408,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2222,Z3471⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5557 u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6733 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2501 u104 104) u128 128),Z3692⟩,⟨⟨(R u65 Z415 65),(R (R Z5855 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1773,Z6925,Z1773,Z1773⟩,Z2757,Z4221⟩,⟨⟨Z657,Z6144,Z657,Z657⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7335 u85 85),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z3033 57),(R (R (R Z4919 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5325 u60 60) u90 90) u91 91) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6472 u85 85),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2269,Z3531⟩,⟨⟨Z291,(R (R (R Z5661 u60 60) u100 100) u124 124),Z291,Z291⟩,⟨(R (R Z1497 u85 85) u94 94),Z6760,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u121 Z2551 121),Z3754⟩,⟨⟨(R u76 Z470 76),(R Z5982 u85 85),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u40 Z1823 40),(R Z6975 u85 85),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2821,(R Z4356 u91 91)⟩,⟨⟨(R u71 Z746 71),Z6208,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2024 u104 104),Z7515,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u64 (R u63 Z3221 63) 64),(R (R Z5019 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5413 u60 60) u90 90) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6576,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2342,Z3574⟩,⟨⟨(R u71 Z322 71),Z5739,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1672 1),Z6831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2634 u52 52),Z3823⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z6030,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1897,(R Z7073 u80 80),Z1897,Z1897⟩,(R Z2875 u127 127),Z4539⟩,⟨⟨(R u65 Z847 65),(R Z6294 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),Z7614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5485 u56 56) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1212,Z6644,Z1212,Z1212⟩,Z2401,Z3644⟩,⟨⟨(R u7 Z339 7),(R (R Z5809 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1724,Z6888,Z1724,Z1724⟩,Z2665,(R Z3947 u48 48)⟩,⟨⟨(R Z625 u15 15),Z6086,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u40 Z1937 40),Z7145,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u121 Z2955 121),(R (R (R Z4668 u48 48) u60 60) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6358,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2180,Z7820,Z2180,Z2180⟩,Z3422,(R (R Z5169 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5278 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,Z6422,Z1046,Z1046⟩,Z2230,Z3501⟩,⟨⟨Z259,(R Z5563 u56 56),Z259,Z259⟩,⟨Z1358,Z6739,Z1358,Z1358⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3712⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5866 u56 56) u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1791,(R Z6937 u80 80),Z1791,Z1791⟩,(R Z2770 u85 85),(R Z4243 u56 56)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6168,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1990 7),(R Z7416 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4935 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5363 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1124 u85 85) u94 94),Z6500,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R (R Z2289 u100 100) u124 124),Z3546⟩,⟨⟨Z295,(R (R (R Z5685 u60 60) u100 100) u124 124),Z295,Z295⟩,⟨Z1564,Z6772,Z1564,Z1564⟩,(R (R Z2584 u52 52) u58 58),Z3778⟩,⟨⟨Z484,Z5996,Z484,Z484⟩,⟨(R u40 Z1831 40),Z7013,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z2839 63),Z4404⟩,⟨⟨(R Z754 u80 80),(R Z6236 u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R u40 Z2054 40) u48 48) u56 56),Z7542,(R (R (R u40 Z2054 40) u48 48) u56 56),(R (R (R u40 Z2054 40) u48 48) u56 56)⟩,Z3318,(R (R Z5045 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5423 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),Z6600,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2347,Z3593⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5750 u56 56) u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2643 116),Z3835⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z6044 u80 80),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨Z1902,Z7082,Z1902,Z1902⟩,(R u116 Z2917 116),(R Z4594 u48 48)⟩,⟨⟨Z875,(R Z6308 u80 80),Z875,Z875⟩,⟨(R u121 Z2125 121),(R Z7637 u85 85),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372,(R (R Z5098 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5497 u60 60) u91 91) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1228 96),Z6664,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2428,Z3651⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z5821 u48 48) u60 60) u124 124),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1735,Z6893,Z1735,Z1735⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z4115 u60 60) u124 124)⟩,⟨⟨Z631,Z6108,Z631,Z631⟩,⟨Z1957,(R Z7195 u80 80),Z1957,Z1957⟩,(R u121 Z2959 121),(R (R Z4687 u60 60) u124 124)⟩,⟨⟨Z926,Z6370,Z926,Z926⟩,Z2187,Z3428,(R (R (R Z5181 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5290 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z6440,Z1077,Z1077⟩,Z2236,Z3517⟩,⟨⟨Z269,Z5577,Z269,Z269⟩,⟨(R Z1364 u28 28),Z6744,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2521 57),Z3718⟩,⟨⟨(R u65 Z431 65),Z5962,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1813 u100 100),Z6952,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2806 126),(R Z4299 u90 90)⟩,⟨⟨Z696,Z6180,Z696,Z696⟩,⟨(R u7 Z1996 7),(R Z7454 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3198 126),(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5380 u60 60) u90 90) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z6508,Z1129,Z1129⟩,(R (R Z2318 u46 46) u61 61),Z3551⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1581 96),Z6798,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u116 Z2589 116),Z3786⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z6004,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1877,Z7054,Z1877,Z1877⟩,Z2852,(R (R Z4416 u60 60) u124 124)⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z6252,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R u57 Z2086 57),Z7548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322,(R (R (R Z5054 u56 56) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5447 u48 48) u91 91) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),Z6620,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2384 126),Z3609⟩,⟨⟨(R u71 Z331 71),(R (R Z5777 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1701 65),Z6863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2647 116),Z3841⟩,⟨⟨Z599,(R Z6054 u85 85),Z599,Z599⟩,⟨Z1919,Z7091,Z1919,Z1919⟩,(R u57 Z2947 57),(R (R Z4643 u60 60) u124 124)⟩,⟨⟨Z887,(R Z6324 u80 80),Z887,Z887⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7675 u85 85),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3382,(R (R (R Z5113 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5506 u56 56) u60 60) u91 91) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),Z6713,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2434,Z3671⟩,⟨⟨(R u71 Z366 71),(R (R Z5830 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1759 u100 100),Z6898,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2719,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z646,Z6120,Z646,Z646⟩,⟨Z1969,(R Z7293 u80 80),Z1969,Z1969⟩,(R u121 Z2963 121),(R (R Z4704 u60 60) u124 124)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6380,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2196,Z3445,(R (R (R Z5188 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5305 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1097 u30 30),(R Z6462 u85 85),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2240,Z3525⟩,⟨⟨Z287,(R (R Z5582 u60 60) u124 124),Z287,Z287⟩,⟨(R (R Z1470 u30 30) u61 61),Z6751,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2541 121),Z3738⟩,⟨⟨Z459,Z5974,Z459,Z459⟩,⟨Z1817,Z6963,Z1817,Z1817⟩,(R u126 Z2813 126),(R Z4313 u91 91)⟩,⟨⟨(R Z703 u94 94),Z6200,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2019 71),Z7497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5401 u48 48) u60 60) u90 90) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z6524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2325,Z3568⟩,⟨⟨(R u71 Z318 71),(R (R Z5723 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6818 u85 85),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,Z2611,Z3805⟩,⟨⟨(R u76 Z523 76),Z6016,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1888,Z7065,Z1888,Z1888⟩,Z2858,(R (R Z4503 u56 56) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6268,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),Z7563,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5471 u60 60) u91 91) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u56 56),Z6632,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u126 Z2391 126),Z3620⟩,⟨⟨(R u7 Z335 7),Z5792,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,Z2655,Z3868⟩,⟨⟨Z618,Z6070,Z618,Z618⟩,⟨Z1923,(R Z7110 u85 85),Z1923,Z1923⟩,(R u121 Z2951 121),(R (R Z4662 u48 48) u56 56)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6350,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2163,Z7797,Z2163,Z2163⟩,Z3388,(R (R (R Z5155 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5540 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6723,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2451 u127 127),Z3679⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5841 u48 48) u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1763,Z6918,Z1763,Z1763⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4184 u60 60) u84 84) u124 124)⟩,⟨⟨Z651,Z6128,Z651,Z651⟩,⟨(R Z1974 u104 104),Z7307,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R Z4723 u56 56) u60 60) u124 124)⟩,⟨⟨Z971,Z6398,Z971,Z971⟩,Z2216,Z3456,(R (R (R Z5220 u60 60) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5266 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z6416,Z1032,Z1032⟩,Z2223,Z3472⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5559 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6734,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2503 u80 80) u128 128),Z3696⟩,⟨⟨(R u65 Z418 65),(R (R Z5858 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1787,Z6931,Z1787,Z1787⟩,Z2766,Z4224⟩,⟨⟨Z663,Z6148,Z663,Z663⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7336 u85 85),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z3034 57),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5338 u60 60) u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z6480 u85 85),Z1114,Z1114⟩,(R u76 Z2272 76),Z3533⟩,⟨⟨Z292,(R (R (R Z5670 u60 60) u100 100) u124 124),Z292,Z292⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6764 u80 80),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,Z2560,Z3756⟩,⟨⟨(R u76 Z477 76),(R Z5984 u85 85),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u40 Z1825 40),(R Z6976 u85 85),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2825,(R (R (R Z4364 u60 60) u91 91) u124 124)⟩,⟨⟨(R u71 Z748 71),Z6212,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z2031 40),Z7532,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u63 Z3231 63),(R (R Z5027 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5415 u56 56) u60 60) u90 90) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z6580,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2344,Z3575⟩,⟨⟨(R u71 Z324 71),(R (R Z5741 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1680,Z6832,Z1680,Z1680⟩,(R Z2635 u52 52),Z3824⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z6032,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨Z1898,(R Z7075 u80 80),Z1898,Z1898⟩,(R Z2876 u127 127),(R Z4543 u56 56)⟩,⟨⟨(R u65 Z851 65),(R Z6296 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2119 121),Z7615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355,(R (R (R Z5071 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5486 u60 60) u91 91) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1217 96),Z6650,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u63 Z2413 63),Z3645⟩,⟨⟨(R u7 Z340 7),(R (R Z5812 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1726,(R Z6889 u85 85),Z1726,Z1726⟩,(R u116 Z2693 116),(R (R Z3967 u60 60) u124 124)⟩,⟨⟨Z626,Z6092,Z626,Z626⟩,⟨(R (R Z1949 u46 46) u54 54),Z7152,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2956 121),Z4679⟩,⟨⟨Z917,Z6360,Z917,Z917⟩,Z2183,Z3424,(R (R (R Z5170 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5283 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,Z6424,Z1047,Z1047⟩,Z2232,Z3503⟩,⟨⟨Z262,(R (R Z5564 u60 60) u124 124),Z262,Z262⟩,⟨Z1359,Z6740,Z1359,Z1359⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5869 u56 56) u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1802,(R Z6939 u80 80),Z1802,Z1802⟩,(R Z2771 u85 85),(R (R Z4247 u60 60) u124 124)⟩,⟨⟨Z683,Z6172,Z683,Z683⟩,⟨(R u7 Z1992 7),(R (R Z7427 u80 80) u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5371 u60 60) u90 90) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1126 u85 85) u94 94),Z6502,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,Z2295,Z3547⟩,⟨⟨Z296,(R (R (R (R Z5691 u48 48) u60 60) u100 100) u124 124),Z296,Z296⟩,⟨(R u63 Z1566 63),(R Z6785 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2585 u54 54) u58 58),Z3780⟩,⟨⟨(R Z491 u90 90),Z5998,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1833,Z7018,Z1833,Z1833⟩,(R u63 Z2840 63),Z4405⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z6240,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R (R (R u40 Z2055 40) u48 48) u56 56),Z7543,(R (R (R u40 Z2055 40) u48 48) u56 56),(R (R (R u40 Z2055 40) u48 48) u56 56)⟩,Z3319,Z5047⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5426 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),Z6602,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2377 126),Z3594⟩,⟨⟨(R u71 Z328 71),(R (R Z5759 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1695 65),Z6859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2644 116),Z3837⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z6046,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨Z1903,Z7084,Z1903,Z1903⟩,(R (R Z2928 u104 104) u128 128),(R Z4624 u48 48)⟩,⟨⟨Z877,(R Z6316 u80 80),Z877,Z877⟩,⟨(R u121 Z2126 121),(R Z7654 u85 85),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373,(R (R (R (R Z5100 u60 60) u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5500 u56 56) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1231 u84 84),Z6672,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2429,Z3663⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5826 u60 60) u124 124),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1746,Z6894,Z1746,Z1746⟩,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R Z4116 u60 60) u124 124)⟩,⟨⟨Z635,(R Z6112 u80 80),Z635,Z635⟩,⟨Z1959,Z7220,Z1959,Z1959⟩,(R u121 Z2960 121),(R (R Z4688 u60 60) u124 124)⟩,⟨⟨Z938,Z6372,Z938,Z938⟩,Z2188,Z3430,(R (R Z5184 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5292 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z6448,Z1079,Z1079⟩,Z2237,Z3519⟩,⟨⟨Z270,(R Z5578 u56 56),Z270,Z270⟩,⟨Z1447,Z6745,Z1447,Z1447⟩,(R u57 Z2524 57),Z3719⟩,⟨⟨Z436,Z5964,Z436,Z436⟩,⟨(R Z1814 u100 100),Z6953,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2807 126),(R (R Z4303 u56 56) u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6184,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1997 7),(R Z7461 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126),(R (R (R Z4964 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5388 u60 60) u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),Z6512,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2319 u46 46) u61 61),Z3563⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1582 96),Z6799,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u116 Z2590 116),Z3787⟩,⟨⟨(R Z517 u12 12),Z6006,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1879,Z7055,Z1879,Z1879⟩,Z2854,(R Z4469 u100 100)⟩,⟨⟨Z811,Z6260,Z811,Z811⟩,⟨(R u57 Z2089 57),Z7549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5452 u60 60) u91 91) u100 100) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6626,Z1182,Z1182⟩,(R u126 Z2386 126),Z3610⟩,⟨⟨(R u71 Z332 71),(R (R Z5781 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1703 65),Z6865,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2648 116),Z3854⟩,⟨⟨Z605,(R Z6056 u85 85),Z605,Z605⟩,⟨Z1920,Z7096,Z1920,Z1920⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4644 u60 60) u124 124)⟩,⟨⟨Z897,(R Z6328 u80 80),Z897,Z897⟩,⟨(R (R Z2159 u46 46) u58 58),Z7705,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3384,(R (R (R Z5131 u48 48) u84 84) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z5524 u100 100),Z164,Z164⟩,⟨(R u57 Z1248 57),Z6714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2438,Z3674⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5832 u56 56),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1760 u100 100),Z6900,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2735,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨Z647,(R Z6122 u85 85),Z647,Z647⟩,⟨(R Z1971 u104 104),(R Z7294 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2964 121),(R Z4711 u56 56)⟩,⟨⟨(R Z966 u84 84),Z6386,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2198,Z3446,(R (R (R (R Z5190 u56 56) u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5308 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6464 u85 85),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2241,Z3527⟩,⟨⟨Z288,(R (R (R Z5584 u56 56) u60 60) u124 124),Z288,Z288⟩,⟨(R (R Z1472 u30 30) u61 61),Z6753,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2542 121),Z3739⟩,⟨⟨Z460,Z5976,Z460,Z460⟩,⟨(R u40 Z1819 40),Z6964,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u126 Z2815 126),(R Z4316 u91 91)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6202,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u71 Z2021 71),(R Z7504 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 (R u63 Z3217 63) 64),(R (R (R Z5000 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5403 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z6532,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2330,Z3569⟩,⟨⟨(R u71 Z319 71),(R (R Z5730 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1659,(R Z6821 u85 85),Z1659,Z1659⟩,Z2613,Z3806⟩,⟨⟨(R u76 Z526 76),Z6018,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1893,Z7067,Z1893,Z1893⟩,(R Z2872 u127 127),(R (R (R Z4506 u60 60) u100 100) u124 124)⟩,⟨⟨(R u1 Z827 1),Z6272,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2097 57),Z7581,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3331,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5473 u91 91),Z88,Z88⟩,⟨(R (R Z1206 u32 32) u56 56),Z6638,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R u126 Z2393 126),Z3627⟩,⟨⟨(R u7 Z336 7),(R (R Z5794 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1713,Z6885,Z1713,Z1713⟩,Z2656,Z3875⟩,⟨⟨(R Z620 u15 15),Z6074,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1924,Z7120,Z1924,Z1924⟩,(R u121 Z2952 121),(R (R Z4663 u48 48) u56 56)⟩,⟨⟨(R Z913 u84 84),Z6352,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2173,Z7799,Z2173,Z2173⟩,Z3390,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5549 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6724,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2452 u127 127),Z3689⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5845 u48 48) u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1764 u100 100),Z6919,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2743 u54 54) u61 61),(R Z4191 u90 90)⟩,⟨⟨Z652,Z6136,Z652,Z652⟩,⟨Z1975,(R Z7308 u85 85),Z1975,Z1975⟩,(R u63 (R u57 Z3030 57) 63),(R Z4904 u84 84)⟩,⟨⟨Z973,Z6400,Z973,Z973⟩,Z2217,Z3458,Z5227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27599 ok27599)
