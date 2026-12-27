import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s19226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116994970222805032) (lf 155653) (lf 155653)) (node (lf 100066766635142) (lf 9150593979034708475980) (lf 100066766635142) (lf 100066766635142)) (node (lf 14966972615) (lf 7674737338654227218470) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 352267) (lf 9150485875051465343020) (lf 352267) (lf 352267)) (node (lf 11879678096) (lf 1103490770289606676) (lf 11879678096) (lf 11879678096)) (lf 141302345490593) (lf 819749693805658123)) (node (node (lf 117108257235077) (lf 7822257256844736544822) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 7010483398720960593928) (lf 69823216705591) (lf 69823216705591)) (lf 16040902862) (lf 1035933476472012864)) (node (node (lf 4228112411) (lf 1116994970223198266) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 891813891221798932) (lf 1646665) (lf 1646665)) (lf 3260681) (lf 918817891967991832))) (node (node (node (lf 1335435) (lf 1008918473160097832) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1035944469642133588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322158224) (lf 891809489148756016) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 1026915281496997932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 1103503965503078436) (lf 169328347742228) (lf 169328347742228)) (lf 1603336999258325028) (lf 102263909990452)) (node (node (lf 48929945346069) (lf 900819989488533558) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421857) (lf 747672310840082440) (lf 106115691421857) (lf 106115691421857)) (lf 135256306630834) (lf 1117004866834595916)) (node (node (lf 53330676293657) (lf 8486457142587358347328) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416009) (lf 936849887629803542) (lf 5436416009) (lf 5436416009)) (lf 3293463) (lf 900803495471939608))) (node (node (node (lf 11074084997) (lf 1117018059967332392) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 1035953265735155812) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526963769429) (lf 1071961172301512766) (lf 66526963769429) (lf 66526963769429)) (lf 83572212269080)) (node (node (lf 3288473609) (lf 1116998268757737524) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719513) (lf 1103496271203270726) (lf 106115288719513) (lf 106115288719513)) (lf 1108016365720846534) (lf 837769595577647158)) (node (node (lf 101715631349897) (lf 1116992771199942710) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 8191210127429340741640) (lf 5033746499) (lf 5033746499)) (lf 2039929) (lf 1117015862219309152)) (node (node (lf 8265006124671624741008) (lf 8265060189303468556360) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 927853687049044106) (lf 7674611231267590848538) (lf 927853687049044106) (lf 927853687049044106)) (lf 3391789) (lf 1116976278525526040))) (node (node (node (lf 1630343) (lf 9150404810258172526636) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 1103490769484300296) (lf 4228259887) (lf 4228259887)) (lf 1576312652513787934) (lf 102258474024971)) (node (node (lf 1812111379) (lf 116555346772020) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 7453115184498247565320) (lf 105016045559963) (lf 105016045559963)) (lf 991273) (lf 1008908580441292858)) (node (node (lf 10403094669) (lf 8265060181606887161914) (lf 10403094669) (lf 10403094669)) (node (lf 125907571875973) (lf 6272640659568023879692) (lf 125907571875973) (lf 125907571875973)) (lf 1720444884563640414) (lf 837753097467265048)) (node (node (lf 55528357437477) (lf 1026930673317609544) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 891800693055733792) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3440955) (lf 125351036878888)))) (node (node (node (node (lf 548883) (lf 1026926274868150312) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 9150621000632472748108) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223437) (lf 855785095679164458) (lf 6510223437) (lf 6510223437)) (lf 3391851)) (node (node (lf 1400971) (lf 9150503889449974857772) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1103478676466827296) (lf 3691421747) (lf 3691421747)) (lf 140752589668512) (lf 864785690750451723)) (node (node (lf 84022336846697872777953286) (lf 7379562420672666271798) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309471) (lf 6272631650169745866760) (lf 105015911309471) (lf 105015911309471)) (lf 909361) (lf 1116998268757737483)) (node (node (lf 10805829787) (lf 8265042170506912530496) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 891794095985967124) (lf 48933703852103) (lf 48933703852103)) (lf 3244301) (lf 1035911484024455192))) (node (node (node (lf 1597603) (lf 1008922871206674472) (lf 1597603) (lf 1597603)) (node (lf 102266125508746) (lf 116556689129556) (lf 102266125508746) (lf 102266125508746)) (node (lf 5973385237) (lf 909831590682116158) (lf 5973385237) (lf 5973385237)) (lf 3416479)) (node (node (lf 1695889) (lf 900819985864507444) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1103492971191943216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1099008066820260004) (lf 116557292929076)) (node (node (lf 18143619751945) (lf 8265096208204882935862) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171361) (lf 828759097586614280) (lf 106115557171361) (lf 106115557171361)) (lf 2023543) (lf 1026937272601968724)) (node (node (lf 87046201075363972919787536) (lf 8412724209487914467392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455614601) (lf 882787996242837526) (lf 114912455614601) (lf 114912455614601)) (lf 3326235) (lf 8412634115505134338072))) (node (node (node (lf 13221601413) (lf 126452293746728) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 125352782151780) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769417) (lf 909835982286176326) (lf 66526963769417) (lf 66526963769417)) (lf 900803497686532120)) (node (node (lf 5436219409) (lf 1035937872303685684) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897432) (lf 134703731114058) (lf 105565532897432) (lf 105565532897432)) (lf 8121016421) (lf 954863185889493046)) (node (node (lf 828750302635278472) (lf 7822284280641524072506) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 7453376393276635529224) (lf 15235375299) (lf 15235375299)) (lf 1153058410315284664) (lf 1117018061242564708)) (node (node (lf 11476967587) (lf 9150503904843137646664) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7453340374375221149722) (lf 42336231399437) (lf 42336231399437)) (lf 3260721) (lf 900814488306286632))) (node (node (node (lf 79791760605869319544422404) (lf 9150422824656682041388) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600047) (lf 1103512759717183496) (lf 7449600047) (lf 7449600047)) (lf 15101321423) (lf 109960491499560)) (node (node (lf 10403094675) (lf 123152416636980) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 666607517547266056) (lf 846779546229620890) (lf 846779546229620890)) (lf 1630363545428901930) (lf 1116994971229945914)) (node (node (lf 12684894349) (lf 8486457139288823463994) (lf 12684894349) (lf 12684894349)) (node (lf 125908377182341) (lf 8191120057635816423436) (lf 125908377182341) (lf 125908377182341)) (lf 17249018049) (lf 954846689523728408)) (node (node (lf 88255274378863047984037892) (lf 1035937873914544200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 7010555471708161441828) (lf 6376005711) (lf 6376005711)) (lf 3375425) (lf 8456142888)))) (node (node (node (node (lf 1204357) (lf 954873077803057192) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 8486511196778003169364) (lf 3288670247) (lf 3288670247)) (node (lf 123709085573321) (lf 8191210146121038413866) (lf 123709085573321) (lf 123709085573321)) (lf 3285391)) (node (node (lf 9887797105876965343236) (lf 954857686116761644) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 134700912541728) (lf 12282388643) (lf 12282388643)) (lf 15504023779) (lf 94565113888779)) (node (node (lf 10671562903) (lf 9150449851752004452406) (lf 10671562903) (lf 10671562903)) (node (lf 105565935550622) (lf 7453223270889304653832) (lf 105565935550622) (lf 105565935550622)) (lf 974899) (lf 918844284206678088)) (node (node (lf 10671579287) (lf 9150485886046581620800) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 7010483406417541988374) (lf 48933166964745) (lf 48933166964745)) (lf 3211535) (lf 8412553050711841521688))) (node (node (node (lf 2483101701) (lf 1117009263874179112) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9150612004428334268512) (lf 26941055131685) (lf 26941055131685)) (node (lf 134154714382484) (lf 999907981276201030) (lf 134154714382484) (lf 134154714382484)) (lf 3441023)) (node (node (lf 1695879) (lf 1116992771199516724) (lf 1695879) (lf 1695879)) (node (lf 135802505339063) (lf 134702926594110) (lf 135802505339063) (lf 135802505339063)) (lf 1892455) (lf 9060565044)) (node (node (lf 88520954929301) (lf 954863185017077814) (lf 88520954929301) (lf 88520954929301)) (node (lf 141300197695649) (lf 855785093397463048) (lf 141300197695649) (lf 141300197695649)) (lf 8523800631) (lf 1117009264881107028)) (node (node (lf 10805780625) (lf 1008911878103760960) (lf 10805780625) (lf 10805780625)) (node (lf 110514207752328) (lf 936831191771381782) (lf 110514207752328) (lf 110514207752328)) (lf 3277089) (lf 954846691000483864))) (node (node (node (lf 1105927) (lf 864785690750517292) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 136347898544234) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1818826) (lf 999913472794493008) (lf 1818826) (lf 1818826)) (lf 1035911486239457304)) (node (node (lf 14026940557) (lf 954875276826345524) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120780440) (lf 5534653800828964536328) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 843817) (lf 1116992771199516683)) (node (node (lf 12550660251) (lf 7527172404258653405242) (lf 12550660251) (lf 12550660251)) (node (lf 125907571876035) (lf 909801897425715208) (lf 125907571876035) (lf 125907571876035)) (lf 2105581) (lf 136348502524010)) (node (node (lf 12013854883) (lf 9150539933640156676168) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323595) (lf 7305703374689027883040) (lf 130306155323595) (lf 130306155323595)) (lf 3424565) (lf 1116987273641295912))) (node (node (node (lf 684626317392527492) (lf 8412580083304722071596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288703017) (lf 1103490769752735756) (lf 3288703017) (lf 3288703017)) (lf 1843297) (lf 125353654517800)) (node (node (lf 46732801122323) (lf 125351439925300) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559213) (lf 7010438362724686807048) (lf 12953559213) (lf 12953559213)) (lf 15906480301) (lf 102263037575179)) (node (node (lf 103364428988556) (lf 8412724206189379584058) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670172895966150788) (lf 1071957875780075532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3252619) (lf 83569997578264)) (node (node (lf 125355869642914) (lf 8412670172889455689804) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 855774095059959844) (lf 7449731143) (lf 7449731143)) (lf 3522881) (lf 1008906378532012072)))) (node (node (node (node (lf 1204359) (lf 109958276907048) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 8486529211176512684116) (lf 2751766537) (lf 2751766537)) (node (lf 1008921229322191048) (lf 855780692129726512) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3252619)) (node (node (lf 11610988677) (lf 8486511174787770613804) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 1103490771363348516) (lf 837769598262853778) (lf 837769598262853778)) (lf 15504007331) (lf 94567060717612)) (node (node (lf 6715326495144419672198) (lf 8412616117599299239990) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028256) (lf 828753600028393480) (lf 175926223028256) (lf 175926223028256)) (lf 2007219) (lf 1117002667811340360)) (node (node (lf 14966579351) (lf 8486421113790339317824) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 747680007421476886) (lf 48933166948361) (lf 48933166948361)) (lf 3162391) (lf 7527172385566955733016))) (node (node (node (lf 4630683653) (lf 123152416636968) (lf 4630683653) (lf 4630683653)) (node (lf 11068262641749675245580) (lf 1035951068054077536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16510599318) (lf 891817185730150462) (lf 16510599318) (lf 16510599318)) (lf 94567060045835)) (node (node (lf 2214731789) (lf 900825483422728244) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 16443179096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61029808136231) (lf 136348770959412)) (node (node (lf 101715094462601) (lf 8486529194683838267446) (lf 101715094462601) (lf 101715094462601)) (node (lf 9445602264933595480224) (lf 101164197281800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16712130743) (lf 1026943869671735392)) (node (node (lf 15100813457) (lf 9150620994035402981440) (lf 15100813457) (lf 15100813457)) (node (lf 12175202411205714526218) (lf 7453205266386399789082) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3260711) (lf 8486529178191163850776))) (node (node (node (lf 581639) (lf 1116987273641361452) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1103478674856214536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 794709) (lf 1116976279532273688)) (node (node (lf 11879587985) (lf 112157300195380) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 6272523563778688778248) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 827433) (lf 864793392096739386)) (node (node (lf 1532059) (lf 8486403096093294919738) (lf 1532059) (lf 1532059)) (node (lf 117111747322053) (lf 7453178237092054122508) (lf 117111747322053) (lf 117111747322053)) (lf 1941693) (lf 136347898544139)) (node (node (lf 8338730055520019054755) (lf 1008916274808094792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 101165807894560) (lf 130306155323589) (lf 130306155323589)) (lf 3408183) (lf 109955995041832))) (node (node (node (lf 900803498022609030) (lf 8265042159511796252716) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91880723694654925561987088) (lf 1103472078591655956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6510288977) (lf 136348770959400)) (node (node (lf 117108257235091) (lf 1117019159478976564) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 693629115311538184) (lf 35738356244535) (lf 35738356244535)) (lf 8523735119) (lf 954868683447631936)) (node (node (lf 2214846487) (lf 1008908579568877626) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106405347334) (lf 7010438369321756573716) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3383707) (lf 7379472332187444281368)) (node (node (lf 56628540153895) (lf 954875279644983372) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 8781442903887011250214) (lf 14966989007) (lf 14966989007)) (lf 3227975) (lf 900822184887795752))))) (node (node (node (node (node (lf 286725) (lf 900825483422728232) (lf 286725) (lf 286725)) (node (lf 126455045701766) (lf 1008918475173527628) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040845519) (lf 891803991590617126) (lf 16040845519) (lf 16040845519)) (lf 3424613)) (node (node (lf 614411) (lf 900814491930394668) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 134702523662358) (lf 105564995944592) (lf 105564995944592)) (lf 141302345375905) (lf 837764097751072812)) (node (node (lf 14295408773) (lf 8264979114614571089974) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 7305631303900850290696) (lf 106115691405495) (lf 106115691405495)) (lf 1958094) (lf 105562176831552)) (node (node (lf 6375596059) (lf 1116994970625966138) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 101165002588180) (lf 44535120453701) (lf 44535120453701)) (lf 3293449) (lf 954846689523826712))) (node (node (node (lf 1597579) (lf 1026932871938015272) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 9150621005030519259220) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229187940496) (lf 8191246178216592326704) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3539321)) (node (node (lf 1187979) (lf 9150620983040286703660) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 134701315194918) (lf 1499191) (lf 1499191)) (lf 125909316706469) (lf 105557411659787)) (node (node (lf 18143619768329) (lf 7822338321638029361206) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 6494019600652427411464) (lf 106115691389105) (lf 106115691389105)) (lf 2040053) (lf 1117004865827602443)) (node (node (lf 10625612834976808763408) (lf 954868681233039424) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5973286921) (lf 101165136805910) (lf 5973286921) (lf 5973286921)) (lf 3195163) (lf 9150485864056349065240))) (node (node (node (lf 13221568645) (lf 125352782102568) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 9150621013826612281444) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287332377) (lf 7674737355146901635140) (lf 53332287332377) (lf 53332287332377)) (lf 837753097467133963)) (node (node (lf 5435957257) (lf 918844280247222324) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 134703462678598) (lf 136902151184567) (lf 136902151184567)) (lf 1108016365720846502) (lf 864791188308672523)) (node (node (lf 720660063086346376) (lf 100064014712886) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13356277955) (lf 8781505937789120135176) (lf 13356277955) (lf 13356277955)) (lf 8121147481) (lf 123153758814219)) (node (node (lf 2617548835) (lf 8412634141893413404744) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8191120065332397817882) (lf 1679437) (lf 1679437)) (lf 3440941) (lf 1116976278928293912))) (node (node (node (lf 79790579942186610048679940) (lf 7822257251347178405932) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1103492968507588616) (lf 3154468903) (lf 3154468903)) (lf 1843423) (lf 105562176487464)) (node (node (lf 1812127763) (lf 1117009263874179124) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 630578720528236552) (lf 855787295844221098) (lf 855787295844221098)) (lf 598057) (lf 1026922978950807610)) (node (node (lf 12684845205) (lf 9150503897146556252218) (lf 12684845205) (lf 12684845205)) (node (lf 125908377247941) (lf 7305658327697637818380) (lf 125908377247941) (lf 125908377247941)) (lf 1720444884563640382) (lf 864774695634141208)) (node (node (lf 55528894308389) (lf 9150611991234194735176) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027648652) (lf 6494001601647080685604) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3473723) (lf 126450682724392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257109032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1117004865827848268) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223433) (lf 909828291207708714) (lf 6510223433) (lf 6510223433)) (lf 3441003)) (node (node (lf 1663115) (lf 8265096202707324796972) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 134702523744288) (lf 3959857203) (lf 3959857203)) (lf 140752589553824) (lf 1008900880973791243)) (node (node (lf 10256524826167014998022) (lf 7822284278442500816950) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144299327646) (lf 6493992579054663139336) (lf 864796144299327646) (lf 864796144299327646)) (lf 663601) (lf 1116998270033264704)) (node (node (lf 10805829783) (lf 8412616123096857378880) (lf 10805829783) (lf 10805829783)) (node (lf 5436416071) (lf 8191246162823429537812) (lf 5436416071) (lf 5436416071)) (lf 3260685) (lf 1116976278525083672))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1117009264277127252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972254741) (lf 104465953390654) (lf 48933972254741) (lf 48933972254741)) (lf 3359103)) (node (node (lf 1302667) (lf 954863182198259764) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1103496269726875696) (lf 101717107957927) (lf 101717107957927)) (lf 1099004218327990436) (lf 123154362794036)) (node (node (lf 48930482233365) (lf 8412670160794827784246) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115557105825) (lf 7010555456314998652936) (lf 106115557105825) (lf 106115557105825)) (lf 8523817079) (lf 1035944471588290644)) (node (node (lf 10805829785) (lf 8486511185782886891584) (lf 10805829785) (lf 10805829785)) (node (lf 114912455598217) (lf 7674737329858134196246) (lf 114912455598217) (lf 114912455598217)) (lf 3178785) (lf 8486421091800106762264))) (node (node (node (lf 11074183301) (lf 136347495776296) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1117018060370149476) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287234073) (lf 936857580050448454) (lf 53332287234073) (lf 53332287234073)) (lf 954846692946640920)) (node (node (lf 9731940489) (lf 109958276907060) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1103512764146368586) (lf 136352328261814) (lf 136352328261814)) (lf 6913040457) (lf 1008906381149601846)) (node (node (lf 1269787) (lf 8265006138411358617658) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (lf 136905708437688) (lf 125353654730852)) (node (node (lf 12013838499) (lf 918844283602698312) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7305649331493499338784) (lf 44535388872717) (lf 44535388872717)) (lf 3309873) (lf 954857684640038952))) (node (node (node (lf 79791760605869320014209030) (lf 7379562415175108132908) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 1103472078054785036) (lf 1450033) (lf 1450033)) (lf 15101321375) (lf 116557292929064)) (node (node (lf 12013707411) (lf 1117015860944044084) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 6051207670890045292552) (lf 12953559227) (lf 12953559227)) (lf 1630361895557480490) (lf 1116994970222805003)) (node (node (lf 87971266199692) (lf 954865382698156090) (lf 87971266199692) (lf 87971266199692)) (node (lf 7822338331541218279556) (lf 7305703363693911605260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17248821441) (lf 1008889885857480728)) (node (node (lf 125905692565667) (lf 1117002666804592712) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 8781442902787499622436) (lf 5302214727) (lf 5302214727)) (lf 3408193) (lf 900819985864507432)))) (node (node (node (node (lf 1335429) (lf 1008916274136809512) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1008922871877861460) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556937) (lf 891806190613872682) (lf 123709085556937) (lf 123709085556937)) (lf 3457393)) (node (node (lf 81000834017446539126980612) (lf 9150539918246993887276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1103478676735262756) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 1116987274648551468)) (node (node (lf 12282175639) (lf 7527172402059630149686) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 738665111585325064) (lf 1581121) (lf 1581121)) (lf 1666396739890462770) (lf 1026930675263766600)) (node (node (lf 12819095707) (lf 900825487046672448) (lf 12819095707) (lf 12819095707)) (node (lf 4899528713) (lf 7305631311597431685142) (lf 4899528713) (lf 4899528713)) (lf 3244303) (lf 9150422813661565763608))) (node (node (node (lf 1409392645) (lf 116556688949288) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1026943868799320160) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966907031) (lf 114361558040656) (lf 14966907031) (lf 14966907031)) (lf 3473791)) (node (node (lf 1695903) (lf 954865381221548084) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 134703329247300) (lf 101717107859607) (lf 101717107859607)) (lf 7449927751) (lf 9329000500)) (node (node (lf 84122774184073) (lf 8412724203990356328502) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197630113) (lf 882806691161735176) (lf 141300197630113) (lf 141300197630113)) (lf 7986798647) (lf 1117009263874179083)) (node (node (lf 12953329817) (lf 8486529200181396406336) (lf 12953329817) (lf 12953329817)) (node (lf 114362699792520) (lf 8781587010278994346006) (lf 114362699792520) (lf 114362699792520)) (lf 3195173) (lf 9150539907251877609496))) (node (node (node (lf 73735) (lf 900814488306352172) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1103458883646619656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1818778) (lf 83571944275992)) (node (node (lf 10805715081) (lf 1008918473160097844) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261784) (lf 5903588682303826657288) (lf 136352328261784) (lf 136352328261784)) (lf 8121016361) (lf 1116992772475125814)) (node (node (lf 1302683) (lf 7822320309438543102010) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 936823495189987336) (lf 117111747289283) (lf 117111747289283)) (lf 2105533) (lf 136347495776267)) (node (node (lf 15235080355) (lf 954873080621727816) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 8781442900588476366880) (lf 114912724082829) (lf 114912724082829)) (lf 3473717) (lf 94566456066088))) (node (node (node (lf 7379382255801213173892) (lf 9150449846254446313516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477613) (lf 1103492968776024076) (lf 4362477613) (lf 4362477613)) (lf 6510338129) (lf 126452897726504)) (node (node (lf 46732801155093) (lf 1117018059967332404) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581245) (lf 7305586267904576503816) (lf 1581245) (lf 1581245)) (lf 7449960551) (lf 102263910547514)) (node (node (lf 103364831641740) (lf 8486511182484352008250) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630151028807) (lf 7453340366678639755276) (lf 56630151028807) (lf 56630151028807)) (lf 3318163) (lf 1116976278524985368)) (node (node (lf 125355399856260) (lf 8486457149184428113996) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 891802892078989348) (lf 7449862223) (lf 7449862223)) (lf 3547567) (lf 1026920777309929512)))) (node (node (node (node (lf 1335431) (lf 1117002666804314152) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 1026937270387376212) (lf 3288670217) (lf 3288670217)) (node (lf 8265082710607389065360) (lf 7305793455477668479024) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3375481)) (node (node (lf 13758472325) (lf 9150593961442522431532) (lf 13758472325) (lf 13758472325)) (node (lf 169328347856932) (lf 1103492970386636836) (lf 169328347856932) (lf 169328347856932)) (lf 1035953273856082082) (lf 94566456066059)) (node (node (lf 1253401) (lf 8486403093894271664182) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 7010510420318724866056) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2023651) (lf 109960223506504)) (node (node (lf 14966841503) (lf 9150503900445091135552) (lf 14966841503) (lf 14966841503)) (node (lf 4899512329) (lf 792716003695263766) (lf 4899512329) (lf 4899512329)) (lf 3211543) (lf 8265042148516679974936))) (node (node (node (lf 4630814725) (lf 1117015860944044072) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 1117015860944126048) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16510402710) (lf 8781541996272953114686) (lf 16510402710) (lf 16510402710)) (lf 83571943735320)) (node (node (lf 3288473613) (lf 954868679756480564) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1103490773108179006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407143526567) (lf 8456142859)) (node (node (lf 88520954912905) (lf 9150611981338590085174) (lf 88520954912905) (lf 88520954912905)) (node (lf 9445602263833815416992) (lf 1071957875511640072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023655) (lf 1035951068658057312)) (node (node (lf 15101075617) (lf 1116998268758081600) (lf 15101075617) (lf 15101075617)) (node (lf 13893214411) (lf 6494019610548032061466) (lf 13893214411) (lf 13893214411)) (lf 3309863) (lf 1026904285038542872))) (node (node (node (lf 1122439) (lf 94566456131628) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 134702523547656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 794701) (lf 1116976279800709144)) (node (node (lf 14027071633) (lf 1117004865827602484) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629402) (lf 6493884492663606050824) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8121000009) (lf 864793387331960843)) (node (node (lf 10805797013) (lf 9150485882748046737466) (lf 10805797013) (lf 10805797013)) (node (lf 125907840344261) (lf 8781343810401557757964) (lf 125907840344261) (lf 125907840344261)) (lf 140753864851644) (lf 774702701744554008)) (node (node (lf 1351717) (lf 9150593976835685220424) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 7453340377673756033056) (lf 114912724033677) (lf 114912724033677)) (lf 3424567) (lf 112155286732840))) (node (node (node (lf 1138699) (lf 8412616112101741101100) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 1103478675661520916) (lf 106114751766673) (lf 106114751766673)) (lf 53332287299617) (lf 8456044555)) (node (node (lf 14295408787) (lf 136347495776308) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244527) (lf 6051252706886319079432) (lf 35738356244527) (lf 35738356244527)) (lf 8523735087) (lf 1008911876090232843)) (node (node (lf 4228128799) (lf 9150611983537613340730) (lf 4228128799) (lf 4228128799)) (node (lf 15503794375) (lf 7305631310497920057364) (lf 15503794375) (lf 15503794375)) (lf 3178761) (lf 8412490000317058220056)) (node (node (lf 88858040197222780681601030) (lf 8412724216084984234060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 101166210547750) (lf 16040730831) (lf 16040730831)) (lf 3260743) (lf 954865381221548072))))) (node (node (node (node (node (lf 548869) (lf 954868679756480552) (lf 548869) (lf 548869)) (node (lf 126456052375686) (lf 8486529206778466173004) (lf 126456052375686) (lf 126456052375686)) (node (lf 1712209) (lf 8191246172719034187814) (lf 1712209) (lf 1712209)) (lf 3457381)) (node (node (lf 1155211) (lf 7822338316140471222316) (lf 1155211) (lf 1155211)) (node (lf 12886352016) (lf 1103490770423824406) (lf 12886352016) (lf 12886352016)) (lf 140752589668560) (lf 837764092583575563)) (node (node (lf 954846693886673028) (lf 8412553067204515938358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405471) (lf 720650713075810312) (lf 106115691405471) (lf 106115691405471)) (lf 16040902862) (lf 105560230330379)) (node (node (lf 4228112407) (lf 7527172407557188288576) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 855765298966937620) (lf 48933166964805) (lf 48933166964805)) (lf 3178765) (lf 1008889885857579032))) (node (node (node (lf 1335443) (lf 1035940071326973992) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 1035944470984310868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1744981) (lf 936845485422542896) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 1187975) (lf 1116987273641803820) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 134702523875376) (lf 34638307581975) (lf 34638307581975)) (lf 130307497435301) (lf 109960223064116)) (node (node (lf 48930482233367) (lf 8265060179407863906358) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744801) (lf 765686709349597192) (lf 141300197744801) (lf 141300197744801)) (lf 2007269) (lf 1008922873824018516)) (node (node (lf 10625756950164884619280) (lf 9150539929242110165056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912455614661) (lf 7305766419586253045782) (lf 114912455614661) (lf 114912455614661)) (lf 3244315) (lf 900803496814116888))) (node (node (node (lf 10000375941) (lf 126450951569448) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1035953267077333092) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 891820484265033796) (lf 66526426865737) (lf 66526426865737)) (lf 864774695634010123)) (node (node (lf 3288604689) (lf 1008916274136809524) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 1103503967784779846) (lf 136901614297241) (lf 136901614297241)) (lf 1108012517094375590) (lf 900819990092513334)) (node (node (lf 828750302635278484) (lf 1116992771602710582) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 206716307161176) (lf 1117018060974129252)) (node (node (lf 2886000675) (lf 8486421118188385828936) (lf 2886000675) (lf 2886000675)) (node (lf 5436448843) (lf 909828290133966874) (lf 5436448843) (lf 5436448843)) (lf 3457325) (lf 819749693805658152))) (node (node (node (lf 79791760533807327459983364) (lf 8264979109117012951084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1103496267042521096) (lf 4228243499) (lf 4228243499)) (lf 15101321423) (lf 105557411561483)) (node (node (lf 3422773267) (lf 116556688949300) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844221082) (lf 828743704423596040) (lf 855787295844221082) (lf 855787295844221082)) (lf 1630363545429098570) (lf 102261695397899)) (node (node (lf 10805747853) (lf 8265096210403906191418) (lf 10805747853) (lf 10805747853)) (node (lf 117111747289221) (lf 6494019602851450667020) (lf 117111747289221) (lf 117111747289221)) (lf 1720444884563509310) (lf 900803493189976088)) (node (node (lf 55528894341157) (lf 1026930674659786824) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 828753601907441700) (lf 5436465227) (lf 5436465227)) (lf 3522875) (lf 7113965608)))) (node (node (node (node (lf 1106053) (lf 1116998268757737512) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 1117004866230616140) (lf 2751782949) (lf 2751782949)) (node (lf 114912858317001) (lf 101166478983210) (lf 114912858317001) (lf 114912858317001)) (lf 3457387)) (node (node (lf 1155085) (lf 8412670155297269645356) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1103490771094913056) (lf 3959873587) (lf 3959873587)) (lf 1859683) (lf 1026915282369413164)) (node (node (lf 10256632915856606773254) (lf 8265006136212335362102) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935583414) (lf 828752500516749320) (lf 105565935583414) (lf 105565935583414)) (lf 202317522141232) (lf 105562176995392)) (node (node (lf 12819112095) (lf 8486403099391829803072) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 7305604289999667413014) (lf 44535120453641) (lf 44535120453641)) (lf 3293453) (lf 7379517368183718068248))) (node (node (node (lf 872488965) (lf 1035944469373550632) (lf 872488965) (lf 872488965)) (node (lf 102266058326154) (lf 8486529217773582450784) (lf 102266058326154) (lf 102266058326154)) (node (lf 16376307908) (lf 936857586492899398) (lf 16376307908) (lf 16376307908)) (lf 3383707)) (node (node (lf 1695883) (lf 1008906378532012084) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 134701986283568) (lf 101717107957911) (lf 101717107957911)) (lf 9003074083391570215076) (lf 125353386082356)) (node (node (lf 48929945329673) (lf 954863183674900534) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288670369) (lf 7305703361494888349704) (lf 106115288670369) (lf 106115288670369)) (lf 8121147447) (lf 116557293109332)) (node (node (lf 12953329823) (lf 1008911876761583680) (lf 12953329823) (lf 12953329823)) (node (lf 114362699792580) (lf 891795195497594902) (lf 114362699792580) (lf 114362699792580)) (lf 3211553) (lf 9150503878454858579992))) (node (node (node (lf 13221666949) (lf 136347898544168) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 1117019159479009382) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769369) (lf 8191291226307494019142) (lf 66526963769369) (lf 66526963769369)) (lf 1008889888475185176)) (node (node (lf 10805715085) (lf 1117002666804314164) (lf 10805715085) (lf 10805715085)) (node (lf 1116998273120780440) (lf 134704133767248) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 991335) (lf 1008906381418037302)) (node (node (lf 10404224882845061103626) (lf 8412580091001303466042) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 42336097181763) (lf 891787498916200456) (lf 42336097181763) (lf 42336097181763)) (lf 140754200461496) (lf 1117019160485757030)) (node (node (lf 15235063971) (lf 8265096218100487585864) (lf 15235063971) (lf 15235063971)) (node (lf 5436448781) (lf 7305658338692754096160) (lf 5436448781) (lf 5436448781)) (lf 3375413) (lf 1008900880973791272))) (node (node (node (lf 110511187370117) (lf 7822284272944942678060) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 1103478675124649996) (lf 4362477615) (lf 4362477615)) (lf 1827023) (lf 123154362794024)) (node (node (lf 10403111059) (lf 123153758814260) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 6124994647185017716744) (lf 12685107373) (lf 12685107373)) (lf 15906676941) (lf 1116994971498381370)) (node (node (lf 103364831690900) (lf 9150539925943575281722) (lf 103364831690900) (lf 103364831690900)) (node (lf 8412634141899923931268) (lf 855785093665898508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141303889002688) (lf 1026904284635398168)) (node (node (lf 125905692565637) (lf 109959619362888) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 101166076330020) (lf 6375989323) (lf 6375989323)) (lf 3440961) (lf 918834384642424872)))) (node (node (node (node (lf 1597573) (lf 1026930672914726952) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 9150593983432754987092) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724066449) (lf 101166881636400) (lf 114912724066449) (lf 114912724066449)) (lf 3482023)) (node (node (lf 11611021453) (lf 954857687458938924) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 134702523777060) (lf 12550824099) (lf 12550824099)) (lf 15369789603) (lf 1116987273641295883)) (node (node (lf 12282159251) (lf 7822320307239519846454) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 6272640657369000624136) (lf 35738356162593) (lf 35738356162593)) (lf 2023669) (lf 1026930675532202056)) (node (node (lf 14966579355) (lf 7822338327135587500096) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 720658409657204758) (lf 44535120437257) (lf 44535120437257)) (lf 3260687) (lf 7379562404179991855128))) (node (node (node (lf 2483134469) (lf 1026943867054456872) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1035951066711900256) (lf 24741897609229) (lf 24741897609229)) (node (lf 16510599366) (lf 130854232637528) (lf 16510599366) (lf 16510599366)) (lf 3539327)) (node (node (lf 927828394321723526) (lf 1008908577555300404) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 100617327796375) (lf 134703463465030) (lf 100617327796375) (lf 100617327796375)) (lf 7449927719) (lf 136348502523956)) (node (node (lf 101715094462613) (lf 9150593966940080570422) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445602264933595545776) (lf 891813890416492552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712130791) (lf 1117009265149542484)) (node (node (lf 15100813465) (lf 9150611986836148224064) (lf 15100813465) (lf 15100813465)) (node (lf 114362699776136) (lf 999881586957287446) (lf 114362699776136) (lf 114362699776136)) (lf 3162407) (lf 8412724187497681911832))) (node (node (node (lf 188423) (lf 954857684640104492) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1103469878763061256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14899822746) (lf 83572212711448)) (node (node (lf 11879456905) (lf 1026932871938015284) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 6051162634893771505672) (lf 1531963) (lf 1531963)) (lf 991333) (lf 100064618856502)) (node (node (lf 12550627475) (lf 8265042167208377647162) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 8781587002582412951560) (lf 125907840311491) (lf 125907840311491)) (lf 2007277) (lf 136348770959466)) (node (node (lf 12013887651) (lf 8412724213885960978504) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 855785095008075808) (lf 130305886871749) (lf 130305886871749)) (lf 3522869) (lf 100059182432296))) (node (node (node (lf 900799099506311300) (lf 7527172396562072010796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477609) (lf 1103496267310956556) (lf 4362477609) (lf 4362477609)) (lf 6510338081) (lf 136348502523944)) (node (node (lf 10182981044251920580612) (lf 125352782102580) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548461) (lf 675614716802023432) (lf 1548461) (lf 1548461)) (lf 8523735147) (lf 900825487919087680)) (node (node (lf 1302559) (lf 1008908578226700346) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 891789697939456012) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3449251) (lf 83571339755544)) (node (node (lf 1026915284114751620) (lf 954875278302806092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 828759099599880230) (lf 14027448523) (lf 14027448523)) (lf 3162439) (lf 1035927976698888232)))) (node (node (node (node (lf 1597575) (lf 109959619084328) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9150611997831264501844) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 882802289893998640) (lf 941365585509941392) (lf 941365585509941392)) (lf 3408249)) (node (node (lf 13758734477) (lf 1008900882987483180) (lf 13758734477) (lf 13758734477)) (node (lf 169328347856916) (lf 1103496268921569316) (lf 169328347856916) (lf 169328347856916)) (lf 1876069) (lf 100064618266676)) (node (node (lf 18143619768341) (lf 900819988146356278) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 7305658325498614562824) (lf 175926222913568) (lf 175926222913568)) (lf 2023603) (lf 1026932874287022156)) (node (node (lf 1318945) (lf 8265096213702441074752) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 855785094336987158) (lf 5973352521) (lf 5973352521)) (lf 3227927) (lf 8412616101106624823320))) (node (node (node (lf 9463472261) (lf 123153758814248) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 123153758896224) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 135254830006422) (lf 8781587032269226901566) (lf 135254830006422) (lf 135254830006422)) (lf 83565568262155)) (node (node (lf 5435957261) (lf 1008911876090232884) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 134702925807678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 127008828350631) (lf 837769595309211702)) (node (node (lf 101715631349909) (lf 1026920779055136822) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 7305766411889671651336) (lf 1597507) (lf 1597507)) (lf 16577781943) (lf 1117015861950873696)) (node (node (lf 123708011454617) (lf 1116998269160849472) (lf 123708011454617) (lf 123708011454617)) (node (lf 13758980291) (lf 828755800259641370) (lf 13758980291) (lf 13758980291)) (lf 3195179) (lf 9150611964845915668504))) (node (node (node (lf 1237127) (lf 7379517379178834346028) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1103486371437723656) (lf 3288719403) (lf 3288719403)) (lf 696397) (lf 94567060045864)) (node (node (lf 14027202705) (lf 1008922871206674484) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 828739306377019400) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8120999977) (lf 864793392365174842)) (node (node (lf 10805797005) (lf 900822188511789114) (lf 10805797005) (lf 10805797005)) (node (lf 125908377215173) (lf 6272613637970259607564) (lf 125908377215173) (lf 125908377215173)) (lf 69826975096895) (lf 83566373699608)) (node (node (lf 55528894275619) (lf 1008916276150272072) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323533) (lf 855771896036704288) (lf 130306155323533) (lf 130306155323533)) (lf 3359035) (lf 116553870114856))) (node (node (node (lf 106507) (lf 8486403088396713525292) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 134702523645972) (lf 105564995944592) (lf 105564995944592)) (lf 141302345490641) (lf 94561490010123)) (node (node (lf 10268876933) (lf 136347898544180) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956091) (lf 6125039683181291503624) (lf 69823350956091) (lf 69823350956091)) (lf 16040902862) (lf 1008911878976176192)) (node (node (lf 6375612447) (lf 1026922978078392378) (lf 6375612447) (lf 6375612447)) (node (lf 15503777987) (lf 828753600833699860) (lf 15503777987) (lf 15503777987)) (lf 3211529) (lf 9150359763266782461976)) (node (node (lf 88859811084653856798556166) (lf 8486511192379956658252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 7305766428382346068006) (lf 14966972619) (lf 14966972619)) (lf 3342667) (lf 1008908577555300392))))) (node (node (node (node (node (lf 286739) (lf 1008911876090232872) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 9150611993433217990732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 8781587019075087368230) (lf 5436448841) (lf 5436448841)) (lf 3359083)) (node (node (lf 1269899) (lf 8265060173910305767468) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1103472079396962336) (lf 1466419) (lf 1466419)) (lf 123709957996704) (lf 864785695515344940)) (node (node (lf 1237015) (lf 9150422830154240180278) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 6125057697579801018376) (lf 106115691372703) (lf 106115691372703)) (lf 909393) (lf 1116998269764829248)) (node (node (lf 6375596055) (lf 7822320312737077985344) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 7674737328758622568468) (lf 40136939708425) (lf 40136939708425)) (lf 3195149) (lf 1026904284635496472))) (node (node (node (lf 1597587) (lf 1117004865827602472) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 1117009263874359380) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933445) (lf 999895880608448560) (lf 5704933445) (lf 5704933445)) (lf 3219847)) (node (node (lf 1302673) (lf 1116987274044571692) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1103490772168654896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1099008066820260036) (lf 109960491499572)) (node (node (lf 48929945346057) (lf 9150503894947532996662) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171377) (lf 8781415865796572561416) (lf 106115557171377) (lf 106115557171377)) (lf 2007253) (lf 1026937272333533268)) (node (node (lf 10625756967207516225552) (lf 954868682575216704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 855766398478565398) (lf 110514274869385) (lf 110514274869385)) (lf 3277083) (lf 7822338305145354944536))) (node (node (node (lf 11074117765) (lf 1117019159478976552) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 1117018059967381604) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426865689) (lf 8191246189211708604484) (lf 66526426865689) (lf 66526426865689)) (lf 900803497418096664)) (node (node (lf 5436088337) (lf 1026930672914726964) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184537) (lf 1103496271471706186) (lf 136902151184537) (lf 136902151184537)) (lf 843877) (lf 900819990360948790)) (node (node (lf 828746454143238280) (lf 7379562422871689527354) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235326147) (lf 882780299661443080) (lf 15235326147) (lf 15235326147)) (lf 140754200477940) (lf 1117018059967332363)) (node (node (lf 11208532131) (lf 918844282260521032) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 101165405241370) (lf 44535388921869) (lf 44535388921869)) (lf 3178801) (lf 864785690750451752))) (node (node (node (lf 79791760605864921497911300) (lf 8412553061706957799468) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 134699301928968) (lf 4228243495) (lf 4228243495)) (lf 15101321375) (lf 109960223064104)) (node (node (lf 10134659219) (lf 1026943867054456884) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844155546) (lf 7305577260705321746440) (lf 855787295844155546) (lf 855787295844155546)) (lf 1630363545429098538) (lf 1116994970222804999)) (node (node (lf 12684894357) (lf 8412670162993851039802) (lf 12684894357) (lf 12684894357)) (node (lf 125907840311429) (lf 828755799320117260) (lf 125907840311429) (lf 125907840311429)) (lf 17249018081) (lf 918817891967893528)) (node (node (lf 55528894275589) (lf 9150620998433449492552) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465223) (lf 828759099465662500) (lf 5436465223) (lf 5436465223)) (lf 3350935) (lf 136347495333928)))) (node (node (node (node (lf 1138821) (lf 918844280247222312) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 8412724220483030745172) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573325) (lf 999900283755282474) (lf 123709085573325) (lf 123709085573325)) (lf 3539307)) (node (node (lf 9887652990688889487364) (lf 8486457131592242069548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 1103492970118201376) (lf 12550856883) (lf 12550856883)) (lf 7181475939) (lf 94567060553772)) (node (node (lf 10268893331) (lf 8412580088802280210486) (lf 10268893331) (lf 10268893331)) (node (lf 105565935583390) (lf 7305649318299359805448) (lf 105565935583390) (lf 105565935583390)) (lf 974947) (lf 105561572507659)) (node (node (lf 14966595743) (lf 900825485704495168) (lf 14966595743) (lf 14966595743)) (node (lf 5973286983) (lf 828750302432985110) (lf 5973286983) (lf 5973286983)) (lf 3162383) (lf 7379535382582227583000))) (node (node (node (lf 1409359877) (lf 116555346772008) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1026943867457142880) (lf 1417261) (lf 1417261)) (node (lf 16376307860) (lf 108863999901766) (lf 16376307860) (lf 16376307860)) (lf 3408255)) (node (node (lf 1302663) (lf 1026920777309929524) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 1103512762401538096) (lf 105015777091751) (lf 105015777091751)) (lf 1099008066820014244) (lf 125353654517812)) (node (node (lf 48930482233353) (lf 9150539923744552026166) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197695665) (lf 792708307113869320) (lf 141300197695665) (lf 141300197695665)) (lf 8523800679) (lf 116557561544788)) (node (node (lf 15100813471) (lf 9150593972437638709312) (lf 15100813471) (lf 15100813471)) (node (lf 936859236700815496) (lf 8191246163922941165590) (lf 936859236700815496) (lf 936859236700815496)) (lf 3244321) (lf 8412670144302153367576))) (node (node (node (lf 13221798021) (lf 819749693805723692) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1117019159881777254) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966939803) (lf 999907975236354118) (lf 14966939803) (lf 14966939803)) (lf 1026904286984699928)) (node (node (lf 11879456909) (lf 109959619084340) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 1103512764549021776) (lf 136351858475160) (lf 136351858475160)) (lf 843849) (lf 1116992772206690358)) (node (node (lf 1270031589404983306) (lf 9150449853951027707962) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111478853827) (lf 8191246156226359771144) (lf 117111478853827) (lf 117111478853827)) (lf 2105589) (lf 1117019160754192486)) (node (node (lf 11476983971) (lf 954873079279550536) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 8191120068630932701216) (lf 114912724082885) (lf 114912724082885)) (lf 3391797) (lf 1026915279751708712))) (node (node (node (lf 110511187435657) (lf 8265006130714777223212) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 134702523580428) (lf 35737416605737) (lf 35737416605737)) (lf 1826975) (lf 123151745089547)) (node (node (lf 1220629) (lf 1035953265466703924) (lf 1220629) (lf 1220629)) (node (lf 1548475) (lf 828744803935240200) (lf 1548475) (lf 1548475)) (lf 15906676909) (lf 102263642112058)) (node (node (lf 103364831690892) (lf 954865384040333370) (lf 103364831690892) (lf 103364831690892)) (node (lf 8412670170696942895236) (lf 891813890684928012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3195139) (lf 1035911484024356888)) (node (node (lf 94569074278532) (lf 1117002667207360584) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 7674701308757696561188) (lf 7449731147) (lf 7449731147)) (lf 3473729) (lf 954863182198259752)))) (node (node (node (node (lf 1138823) (lf 1035937872303685672) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 1008922873220038740) (lf 3288670245) (lf 3288670245)) (node (lf 123709085524113) (lf 7453340386469849055280) (lf 123709085524113) (lf 123709085524113)) (lf 3359091)) (node (node (lf 13758505101) (lf 8412724198492798189612) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 1103486373316771876) (lf 12550824083) (lf 12550824083)) (lf 15504007363) (lf 1116987274916986924)) (node (node (lf 12282224791) (lf 8265042165009354391606) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 6494001586253917896712) (lf 175926223028272) (lf 175926223028272)) (lf 2007267) (lf 1035937874518523976)) (node (node (lf 12819095703) (lf 8265060184905422045248) (lf 12819095703) (lf 12819095703)) (node (lf 5973286981) (lf 7305658333195195957270) (lf 5973286981) (lf 5973286981)) (lf 3195157) (lf 9150449835259330035736))) (node (node (node (lf 4630618117) (lf 1035951066443415592) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (node (lf 14899789974) (lf 7674737351848366751806) (lf 14899789974) (lf 14899789974)) (lf 83571943604235)) (node (node (lf 1140957193) (lf 1116994970222805044) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 134704134553680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6912794663) (lf 136347495333899)) (node (node (lf 101715631349911) (lf 1008906380545622070) (lf 101715631349911) (lf 101715631349911)) (node (lf 9445602264933595545760) (lf 936849886690279432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2040055) (lf 1026943869403299936)) (node (node (lf 12953329809) (lf 1026926276613275712) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 6272613645666841002010) (lf 1663051) (lf 1663051)) (lf 3211559) (lf 9150593950447406153752))) (node (node (node (lf 319495) (lf 1008900880973856812) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 1103472077786349576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1654938) (lf 1116976278524854279)) (node (node (lf 14026940553) (lf 1035940071326974004) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 6124949611188743929864) (lf 34638576050203) (lf 34638576050203)) (lf 827465) (lf 100064014286859)) (node (node (lf 1269907) (lf 8412616119798322495546) (lf 1269907) (lf 1269907)) (node (lf 125908377182403) (lf 6272586616372495335436) (lf 125908377182403) (lf 125908377182403)) (lf 2007229) (lf 136348502573176)) (node (node (lf 15235113123) (lf 8486511190180933402696) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 891813892027105312) (lf 112713566560397) (lf 112713566560397)) (lf 3359031) (lf 105557411659816))) (node (node (node (lf 900803497552822404) (lf 7822320301741961707564) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477585) (lf 1103512759985618956) (lf 4362477585) (lf 4362477585)) (lf 53332690018337) (lf 136347495235595)) (node (node (lf 10268876947) (lf 126450951569460) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (lf 8523735143) (lf 954868679756480523)) (node (node (lf 2214846491) (lf 9150593969139103825978) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 828744804740546580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3482023) (lf 774702702281457688)) (node (node (lf 125355869642884) (lf 9150539935839179931724) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448519) (lf 7010555472807673069606) (lf 14027448519) (lf 14027448519)) (lf 3211591) (lf 1116992771199516712)))) (node (node (node (node (lf 1204363) (lf 954875276826345512) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1026937271729553492) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 7674737344151785357360) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3424633)) (node (node (lf 7527046280383705464964) (lf 9150611975841031946284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 134701180977188) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6778560549) (lf 102258474123275)) (node (node (lf 13745439023113) (lf 9150485880549023481910) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421881) (lf 7674593206973476683784) (lf 106115691421881) (lf 106115691421881)) (lf 1859763) (lf 1035940073541779532)) (node (node (lf 53330676293663) (lf 8412670166292385923136) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852041) (lf 891813891356016662) (lf 48933703852041) (lf 48933703852041)) (lf 3277079) (lf 8486403077401597247512))) (node (node (node (lf 10000343173) (lf 1035953265466703912) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 1117015861346893920) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287332425) (lf 999903577189843006) (lf 53332287332425) (lf 53332287332425)) (lf 774702701744422923)) (node (node (lf 2214731785) (lf 1026926274868150324) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1103492972668338246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143297191) (lf 837769590141796363)) (node (node (lf 101715094446217) (lf 9150620988537844842550) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 855758701897170952) (lf 4765294659) (lf 4765294659)) (lf 2023607) (lf 1117015860944044043)) (node (node (lf 123708011454609) (lf 7822338331533634011208) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198019) (lf 7010528444612839030810) (lf 13893198019) (lf 13893198019)) (lf 3375405) (lf 9150620972045170425880))) (node (node (node (lf 1368199) (lf 8412535047308448284716) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1103489669972656136) (lf 3288719399) (lf 3288719399)) (lf 1826911) (lf 9328558120)) (node (node (lf 1543675923) (lf 1026937269984591924) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 7305541231908302716936) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 991305) (lf 954865384912748602)) (node (node (lf 12684894363) (lf 7822338323837052616762) (lf 12684894363) (lf 12684894363)) (node (lf 117111478853765) (lf 7305631306099873546252) (lf 117111478853765) (lf 117111478853765)) (lf 69826438225983) (lf 819738698689347608)) (node (node (lf 29140078370853) (lf 8486529204579442917448) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697804) (lf 7305793446681575456800) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3391803) (lf 123151745187880))) (node (node (node (lf 221195) (lf 900814490588217388) (lf 221195) (lf 221195)) (node (lf 12886352044) (lf 1103489670777962516) (lf 12886352044) (lf 12886352044)) (lf 123710025113761) (lf 94567328546860)) (node (node (lf 14295441557) (lf 7379535399074901999670) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 828750301493461000) (lf 69823350956087) (lf 69823350956087)) (lf 1958118) (lf 1026926277485690944)) (node (node (lf 2080595991) (lf 9150620990736868098106) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 8191120062033862934548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3227913) (lf 900803493190074392)) (node (node (lf 127005875298467) (lf 1008918473831350348) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 8781505954281794551846) (lf 16040714443) (lf 16040714443)) (lf 3277151) (lf 1026922976333217832))))))
set_option maxRecDepth 524288 in
private def p19226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322e0bf80e319ad0956019808e84a309542ac82508b3316640854c7d81a20f6c04f462d8b1218a62c98cd68c4f17c418c4625868e1482310c5d70b9904ee069813b007e332a30bc2f506ed0af629f82be856f0adc28e82bc826701f4099461582f23302308c07d1a1118362918c8a86f305e468e410b82f2042a003c179000d0886131822086ef012c0f7406780a6019a031c05300c501a6029806880cb014c032406b80a601aa049c07d0125053e03f814e80b301641bb408f80fa023a1bac05906e907f602c837880af015c0fe410980aa04221dcc0830771024603e80908c07148c63e407180ba01c22edc6210bb517ce31086028b8318a42e0458f8c4a163a2f8c5f30be117962f985e48bab17cc2ea46078c2a1832302c6150c09144e31685128b6718b430345b18c2216c2005c627001515be31385b28a27185c289400b8ade002a0c5c0bf00a6062a070c17701c132e6065803d199531de29b8cb88a9b148c2a64c758a4631d230cc52318ed027e042809e89531494254420180be08021e0c08b0781080e02f8202840b017c102422d811208b2113c089044d0896044822484570224115442f8a4e10ba1bfc06106fd046602e811880e7016c039407980b601e2253c525094d12be29284ae8957149425544ad8a4a12b2216c527085910c6293843080eb016c03a454b8a46152a2a4c5230a91081e02f82068b7313b42ad418b8c32018a098c18b00ba04c42dc40e180fe0382691c3db083934862e985c58c2a17122e7c0c10b9d31ce13080c5062a09e22fec03d00ba31ca0d1c0c50345179e2f385fc992301046484071807e01c268fc07d017608dc01a808e9a3b037c08e81089a37033c1424d19804e0dc268bc087032a344a2ffc0d5050916560e381f288c30dec21d40a18142165430885ff08c131960218c6499b316540504c73827233620a6c04118e50386070814c9a2b062c21c4d1381ba16161fc80b4826716140494071826601c20d1c315034534462fa857a821b038c0bf810c9a1f0f0c20e4cfd825e0692662c08901691806054828080070a9400145cb81520a122ddc3ff0a05042e02981230215168605382808b1f163c0504583824633f20fdc053041600c40314007824602fc107825f0007014c2c186010b7607ec00380031989160e02985830b42172a2d2c5930b4934360e482568b0b1614050459185ae02842c8814c9a17033c13e46198c32068a684c053016e023c0328d078afe1622682c193061d16f631485bc9a0709bc18e4d0185fa0c5a67fc62f0bbf18a42ef4cfd80a602fc0bc81a30212164c2d74cfb814e0a1267cc0d9050933a614582fd19d133de17e8cd499eb011c0b84cf3836605b2678c1b3066d33be29682a704220c5a654c275062d177665485dc8c3f188430f4ced85160a72675c28b05b533a616d8579862e15e42ee44fd896213f2673c28b05353396146830105b5338e1fd850299c3100c2814cdf87f602d266ec0a90a05336e059850299ab0a2c66a4cd9819601c230cc5af0aff18642bf45cf80ae083c2e74cd780aa042a086c0550219335614d8ca505b5330e31685dc990b00fc64245cf805e018a2dec5cf0535161e31385868443020402b81c5198608842db86270b79334e0dd833a99a3015c6614ccf814202442c2c58f0c4a16122fcc6190bf1330e0e281fc8b97018c00081088b3b0fd405a45718ae202822c9c6190b3915c62ca8c830211043605085930ae2167408645738ae6172a2ccc6250b31330602a8031017e048c03180a1198215ea2d3c6110b4d16d666185b4999b18942da4ccb80b601c22d1c6270b45332604481c9045917d631285f48b23168c31385908b57028466085aa998f02842c985710b3a042a2dcc0e70231167e2cf86110b71331608480630b32330e312857a8b2f189c2cb4229811208a2304c62f03ef18a430441f183e2004c0fb45c784f202842e38cc18c4a163a65fc05f038e080203bc05b00ed184e02f81c7040515de2bb8612997b005401481ee98cf010c6334cbb8a4e0d642164ca5994a177265cc5270a9107460e881d30a41108e17984228a8f148c2a34cb782260aea65ac61d196718a42e74cb18a72148c2b482c30a9132be63f802a8af315e42f4488d88b22232656c5310ac932ae0d08318995315e42f48318994f0c6415485e90baf18b42eb45d18a4e03fc21745758ba20c642ba85ec8c5718ac652c62d0b99328e144829c994306ec2454c9f85ca0b9c14a8226993b18842e84c9b812e06e40b74423836e025c0b74419883202a42114c998a4a10b264bc011004e0daa64ac1cb03920ba2649c2e9011207241134c9180b603540384c8f991e2d4c1c58b4c8a9b159c2a64c8f873a0e3c5a54c8d85da0ba2645c5370a953226178855a990f018429d837e990b016c069813b00e5320e308859e990302b4058802a98ff072c0e6852098fb14dc2a34c7b880602d263cc51b087131de2b4854c98eb14d42a54c7381a6016c0a0807098e3148c2a64c6f8906156a636c47d0ab531ae21c84370a7631a61fb8061074a0d0c1bf4c6780b6035c1d5807498cb016c06b83ab00e5318e296844d0a89318617a855a98bf0bcc2ad4225839e089262ec411082e02d262dc5630c363166316862a98af14b42a24c55851a0be416c4207839e081a629c2730475101e203840b1401) (ReplayFast.packedGroup 6 0x18402d8725088a2e2261bc0b1014a0e042108c3689b70d8c26d87369c0718746598ca2986f018402d8ae916952e2e1528c3683f30e0405880a508362e1c39d853f0a7607e25c4cae916992e1e030805f1806380c6004ae987420e8c6254ae795d2018402d8ae717162e1c1cf8b88971701845748b8b08c63822574c39315d138362b3854695d30e3c02d8ae8897311c4706840b070202c4052806100b612e42108b4a897338341c080b1014a108425c4b55892212a258fc51b087512e62058e010162017c02d8b1f16a61124707874d097214145aa4e0f8a761cea706c40b070202c4052806107260e8c705c421189538261c085fa96f7018402e8b93023e2dea703c52b0ac13816278809d07c516f62de861c9bdf0bbc6f746ed8dda07ca696c2891a59380e030805f00b60e241cf8b1c8e5711643954c278dc20a6a39dc06100ba10ea365cd49184d07e6365873b03f219b2700c06100ba14dc21d4dff967204945774dfd803200340824dfb815e029417981c09bf313dc2b04df785fe32b46fac3171be717c431a4df1801a006c27684f103e9368617a8da09bdf05640b64ded99660a726f5c211161537a605282849bcf0bac19c420b841e082c5f34de5892213122fdc0b1014a1082032c5810bf60e341ba800500c90bb617682e483a307441004de385de156a6f0c04d07660db26a7c3bb1a9d16960bf80e3023a16926efc0cb00e937762428db118b9376e0a583b708a9368e1758da29bb3017402d81bd0285375e175855a9bab14fc2904c898ad632226e9c03f00ed374629c85469b9f14fc21c4dcd8ab2372e0b7816d008a027a6e4c491094d363e25484a7009e363a6a9c53f0869346617a84f1013a095a653c35106c200aa606c0111a31180e2b48602978f12445b6c37b09891c2e209848a8dfb03cc37cc29d0baa188c2a246f38a4a1bb6277855a8dc318142e946dd810a021c0b846cd85e6021404386cc88c314ec23046d3993a339a32fc65f03be0794338465f8cbe078435746cd837605ba128c28504a11b2630385e28d43095c05182848cff0fac6a945ed8922148216bc00f004207ca09bc42107bd041e045808708ad007e350801f015604640838085010e04dc369867f0d920b5c2a985ec8d93007c0558119010a021c18582f3036605ba154c52d051a0a7431082a885af0b5c1798cf08cff021404385590bdb1b740b742d78ba20b5c2f682f50cfe1b84558855a8cff021404381b502dd17b616b85d101161b242f686f908820f2c37e45ed8a5a0a340428089010e0be436f8c0916da0aa40ce85d90bb605ac65985ed01de0c5c14e82330cfd1b262e8808b0d9211041e586cc8dc31b8422086f905f21b22370c6fd05f21b3216bc089010e2f1c60682d718551b7e296828d05f2329a369c01f0156046409b86a10dbe154c17a82f306161b4a09bc085010e04dc09a816a8da7022463886d30e161a5c17c8c09043e1d5236fc085010e1b0436ec13102e11b06042808702dd1a8600f80ab0232021404386df026a04c435086ed18e2154c0b746a18dbe04c4042808702de1b7c35086c10a5a0a24077810705e60a7436e85cd0bae1bcc15446df803e02ac08c85d10dbe0214043816b036a11643704dc78ad21522379c2ff0de5080e0e782029b8b012404f4dc38a9e37060ea81d70a4136fe29081d705d1364e17a8d9284fb0364196827c87db020c1f6858e9b7b02ec0628ad29b7701140678245013d36e629785629b6f063c05a4db180ba36c26dac48f094136ce66280b5010e0ba260ecc1d06e936c6030843696c3097412f8b609a7b012c0824cc7816e00b423f8d3d0835015602a8cc69b5f013c0154dad892e14f429043f187e212cc02c4dab8a1e15826d4c24f1b4f033c04f4da5993a17b26d1c303051e0b8a6d0c09d02e5367e6cf87e709b223ca6cfc4e109aa1f8269ac33b1a6a122a6cec5690ab5366e27a85629b33159c3014d978c0e35da6cac0d1083d364e068809e9b2301241eb8d8f868a0daa6c6c2fd05b9362e03e80810479362604e8d8782b205c26c2c1131b0714fc21e4d818ad612126bfc28905fe0aa26bec1b5090d35ee1b184ac9af3178464e8cec9aef13d42744d7583760cda6b9c2f705c935c61a5842c9adf12540154d6d8a4a16e26b5c103086135a624a84930055359e0ac84529acb0bb42ad4d63837206bc05a423d84e608f26b0c35d0859357e14582de9abb020c0408d5b891e13aa6acc01103dd355e02581f29aab086c6a9c3410726016468880668b0b063c06d85849aa314940f94c1d9a22019260dcc1d18420e6460d4c1d870e0e4460e4d4f88da11426a6c4f107c1062e09a8118830b0c540bd818a8213061415281088797118c2284037817a00dc1e580928b6b03741404591813a05ba132c03100cd01a604082650b21015e1c984b700d216d402b4d4b86463522195c3330656156a6a4c0dd0509351e02e81970169351623f81c09a870c9c2ad4d418332046269fc0d51a4b00fc6924d39861e0c441778d389a7b0f0c0484d3b81ba107269cc28f05d134de18280b49a6b066c6894c7b833631ea699c28b05b134c66738ca505b134be151830a9a5b0a6c65985eb062d16662cc857a9a570a8c1654d2980520db2693cc9503dd349609f8cca8b4b335c2d2814e9a3b006c0f74d0986860dfa660c0e70231)) (q (ReplayFast.packedGroup 6 0xc06481c300c20e0405880a5001a018c57480070836364c63741c3838603bc1c0806115d20a0c14283a3023e030405880a500c2017c0288c031892097c2e7857b0afa161c66381fb189d0a1600e800d079e093a141c3a316e9093e217836a83f7061c1f641c380c201741d18bac81eb002c064806101ea0696704817788fe36c2003c38100c22ba411a800681eb03d41cf8399188503d662283951895023e1968de880c72ba41ed800680170324001806102ee2f5c0d28bd10016382c1278061151a0a12005c06100ba2e4c06f805f179a03bc5bd802f0702014400e800d16be01f405b80630b12023c048822f07860b545e581fb038615f40058597069a03d45ef842506d5018e0308b5f016e017c5e680ef16f600bc2bf821300c5069600180c902ee0184077805f179a083c5bd805b00ba050c31d417782ee0a0c06480030252018402f805d05c230045d58c1f01be0692170c3a101910a0e06483a102ee0324001806100be01746168c011756037c6f4831306462e2c2c141a58b32173a0bbc0af00c201740d2817902ee05ec5cf8b8d174a0a0c18f82e1061d0a0e0d2817900ba01840be8baf150a000c07783811c1231b41c28172834b0e0405880a50842032400181a50b5e0a0c2bf812900c2017c02e830b172e037c314430b825203bc1c080b1014a173c20e80a500c236841ed828118350a0e00180ef02e603240018129017e00bc2d7857f0b5a161c1c080b1014a0a0c687809085ab003468e42838aae1564030805f16de2d8c2e7828316d5069623880c9000604a405f81a48193018402d8003166a03245a641c581020714005427d81720242070c4811b6103261c082d5084a0074006806100b610ac5a2836b0786136c222843f00ba2bcc09080df01de032456f803301c20c2c57b817102fe0bd466b859b0b0e024405d827c81c3016c0308adf01de2c0c0b980b901c10c2e02d806114c2057c2ad823300c2016c5a784811c021cf2064c381003a00341b584db00be018402d8b1d00ba2bcc5308d9107b62d245a5808307ca0a14596825f019201540bc817f1606057457b42d581de0b5213ec27d16590b56030805d085e10dc2318e0102131c94224873081c3016c030805d15e605e406f805f163a02bc02881a50b5e16b42c985a306f204241518b3d063e0c2c16a82e101c22bda1c2c0b1014a0f7420e437780c2017c29d84c485070a0c6a44093846e024a142cde905070cbc6a1425d864637a2124c4f705fe36e2121c391070a2cca001c0030467117c6d841f9996a0a720f4c0af0ad60c42099c061026606a60d48391071a30ca0d4cc2f073e30b201dc06100b60e4c647400787360e8c622400380760e4c01d806115d22b9c0fc803b046606a41c080af00c2017c02e847f04ba30bc5d68c0317c22b0c05f812302f20e6c1098c45046a156c0f48c2104be001c00182a318720c7c18841e980c2006c193824917e600c4030805f1806084c05280630af615f4666856f0506070c117824303d2304c265827984c63342124c24906ed09761d1803a846b02c40528e10846706a41c080b1014a01846278ac507320e7c6238c4d0912059c70941a980c215ac0d48233046a11f46a48c22846b01846f48c1f073e3082119c56b071a0e44119847d1bd23092119c6cb18a106a61c9806100be08cc0d48c0508fa2e1a119cc2f18620e7c23e8c2c835308cc2b3856b00c20e8c0d48d2b000d08ce030805d175a2ebc1cf847d175506a6627848117c100ee030805b0076323a099c06100b62cd459c8389166d00ee030805b00762cd41c78b3880770e0405880a5083a07e45738db1035200ec030805b14ce29841c28a5e807708d41e1847f08fa0e04052806100ba016c028801b050a2d3457a8b0516262d1c0bc803b04f2156c5c484f107ba2d44140822715c60fac597825d017208cc099427980b62c4c02f8b2104f22cbc10482f30cc609cc17a865c850b018402d838f072e2d1213cc3271a9108d6006801b1be20ddc6a882f518d906a60fc8ae71b620e041ec8e1518da06a400d8616835312e457381f91b620f0c1e783db07b20e0470a81a9014a08d4142806100b609e211ac1f91b620f641c08e1518da0bbc13584b915ce07e46d883c3079e0f6c1ec83811c2a06a411a8c6c835311fc23e8dd70ae606a400d8c8906ed15ce030805b18da0c9c13ccb2d071e2cba0d4c31304d606a4178825a83531a0c02d8dbd00c20174028801b045618e42e3825d04f22c3c5758b1315f62c440bc81a907d616aa13cc05f00ba016c01a80930b1616342d8857304f208245908afd15da06a609281790351097602f805b04be097458a45c780b636f4030805f00ba014456f8ad315aa2b8456b8ad116c205e410483eb0b8d1a0e02d801b045e08ac1198ad504622b62119c233046e2c2211ac0b100b6006c17a822b0a061a0c36c8adb161608d45914683815e0c3c02d86830d1e1a6434382fd09ea2d0a36cc05b04e61b643868703043e13d45934e15803a0034293852506dd384e2ad8e1187b21072705c0a5050130de0ac828f05c92e2605880a507a2107226dc01d001a0dbc276836a83f3016c0fc838100c217ec64741f9872612e4700873d070202c4052806100b607e426d8725088a2d3462283951c15136e21681f98972380439e81f9186e136c2028e010e7a) (q (ReplayFast.packedGroup 6 0x274e50b844913a51936138864c964b24d421f891e96470a2429682a6964315b45694b1d826231aa58ac51f092a1c0a587cb0f13392c4e17782e505ce0a541134afd820a2bf2588c26f062d2c3e2248986961724a4222891695ab02ac56a4137810a022c05180ad026d191e0018646802f021c00b8af69613006c05a4021810e00843814b0588b62362581c2ef0e0605b40b88013036e027a57ec2ef15d20b940c6816c95f7137c27087d895f3137c4624af785ca0b9c0448aea95eb028c05581c10d812bce1778aeb00562bb60aa870295d70a5414b802a95d305b40b880cd03812b9e6b3815908ae0ff4216836315c70d141e04ae189ea381a56fc525052a12542904add8ba21e9256dc44d089217443d041698a7e05a256ccdf50ac52b5e0ef829a8bdb129c2f684ae95ab066c64f439f89da0e7a569c52509da378a568c41b05fe37d2365c21d0d952a1627a84e50a1e158a52fc1df0b9d28962b48dd6928714ac29689429443135451749df86c610b23e9c3630f8f13b4253479d81fe10c2392c1e503c61f3238cc53d09321482386c1e503c61f42381c22705d11b8614486f88db303bc6f646cb85ee0b9a352c28f04651a1e64e85f3053e1a1c250469981de328a347c1df1069189e3138db48d0f0d2c341c0ef0861198e027804b08611976291828f0a721482326c1df047518ee17f8d2c8c7307940f187c68c6f078c3e9462d86123312314c4af09520d9c6b746278dc20a8230ccdf5083517b628f8c928b7b0a3c29e82ba8a2714fc2f64427891e0a2429885cf0ba617343028513084e36d22ccc59918ad102e0f282890b7a151204bc09702de102c0b846178a760dec21a4611837a12222fdc1e50b9f0a2414d43ff87fe02d22e3c2eb051e0c0c17245ad851216b21cdc2ff073516be1a4849a8b5b076c14d45ab87ea0f021d6c3ad00860eca2cdc6270c69166614485bc8b2f12442c9c53b0a4116361fa84208b0733b414e8289120915fe045842d085e0d1407d802a8ae71124226879c8ae302cc188436586ca35aa2b7c2f1067d136e0ad84888997000c38c44b98296357a23ec027002a041220ac415016910ae29185670ab5106e29882ff0ac506ae0d580b4881706c408243ed81de052c0b843e5994a34ca1eec349068a129a0ebc1d7039212a21ecc441088a27621cfc35b1b910e6e2ba8ca2873314bc6fc43978a6e10d21cac4f714410e4608c843c871300ac14b8520870f04546c1438599460de66d2831c86e700540f9434d803608b219fc5231b390ca66af8ca519cd0c7e2798a2486170bf44bd42e1809e0f8a16ace0318ad07e60fc8c56850b35dc27a86070c66158a141c1ed095909f627b8db884cf0d9c1f1426380061a9212fc5370a41097629b856c849f073c116424586023394121ccff0ac508d61f58d5480af084c02b406581860192049c0bf19f900d601a80928467149c6ea420f85de36220fdc02d0c2107a617f8cac807b00f46ef41c3858e18620c5c18b0386027a0e2c3c1068a10c20e1c013044d06a60ac8454834b01fc0408d5e831702a41138029078105de0f2823e82d30a3c15c4133804a00440f941298a3e1312063c4d7018d043626b84cf09be290a084c53d0922130206fc0df01c31334270881681bf206c26889e68193031c4f184e11029031e27184df1081023e26384d709aa279a034c9e3099a277a031c499005500de0e782268067039c156818a801714ec2604007867e0f9c01b85890bf20dd2001c05d0702001c019806307220e345d885fb00ba017c01980070006018c1c88b990702016c1c68bb1070e2ea40058b9b041e03bc1198bb508fe050c5ca81290c75018e02e805b071e2bd201dc0ef085d00ce04780070076000c01980ef00c605dc2178e01021210fc222873c80c70484077806100ba016c0a1843708c6193470084490cb100ce001800701de017402d806300d2050c019837300a3383c328403380c6016c00180ef00ba01a40a18637160a017c5908033000e014415182a5167e031c02d800301de01740a18b53081619340f4848a818f05e402f805b1642037c6a58b2f04be031402a40518c6e05e402d805f1642037c1c080a500a20de42cd80e10ae2031c05c80c516a62b8c59780c9168e0cfc01c81c5164a03d6122828081c3017c02d8b2104be099c597825d167d01a600381a50075018e02d800700060e0405780a5023604745828063168e0e0c5a9806902ee0702034c1bb0bf5018e02d8003023a2c1408d8a67006603bc05780a500c607046fd83310ab60e0407a40638702000c077803300b604745828a6700c60cc419480f50ab5018e1c0800700b6000c077811d160a018c5a9806901c203d621784da81c3016c53380e10ab501a61f3805f00b62c8406f80af00a2006c0b4815f05ea0bbc5718af9045601f405e817f164a098c034810d1a5e2cfa019c00300b600cc07a811f02422ce207ac00700ba016c5778391174500ce099805b011e001c0198243167100ce1c080b1014a108407a83c30006016c047838101922b74019805d15de037c0bb8aff02f218b413e40f5800603bc1c0801d001a093a064c0b1014a348a047c393000d002e11a8e15016202946a4842119120a02003c0c900c2001c00583810352018e0bb85fa800f002c0648061011e001c1d18c20800f0e0407a8e150016) (ReplayFast.packedGroup 6 0x3f600a8297168e23cc5848287051e0a5c00a8b47149603f417781591ace109c22b846d0c5e1b640e2430988b6281a14bc29706122d1c51d801514410c2626a8b47052e2dbc1478935050e123c3a088eb113628fc0f286870c620c22205c35308590a5e5b78297052a2d1c302840b0d6210bc21680ff0206112c56d844d069e194c32a8aea88971d543a887c10056112c1a789ea8d63102c3028b6f0d621acc35cc28f050e0bbc0ac8d6708ae0ff40e280ef12861be2359c605168e1d443aa840b16de0a5c14a82ef02b2359c22b846d038a040c015845b077a282a358cb6f0c0a1ac4359840b052e0a5417781591ace115c23681c5020600ac1de8b04881718145b780fd0816113422087b10e5e1cb422d815908ae2db44fa440b96de0a3c07e860512861ae422c892d0816224235cc5ed0c0b135439a80fd16de0a5c14a8287168e0bbc6b3815908ae11bc23681c501de040c35c81070c0a1a4c01583bd08b62222302c1e5053e174c3028d711b691ae635c8b8988b6236a39ac0fd16de0bbc2e88af5051e359c0ac8734838b10c40b883d703892c5629d852100c7125c0314a018a4e0bbc0ac8b150a7e2802576c15905c9025e57682ef02b2359c381845708de11b4009801b00520f0404b8db2970f309c6da4b6f89aa2c262118a0101fa149c177853f02b22c52500c2ef1ace05642378af288470bbc01084228e83135407ecb47002a03f45bd44279276291c184cd6708be158207ecb4701fa2e3451f8a3b113623ac18481e5051e109c49a430986122e345a3874116dd0c265c68b47135e2bb4475889b0e8228fc07e82ef02b22e1c1728703126a0c24009845d1402025c5c48b08971b116407e4b6f85de108e0ac870305de056401482e5060a359c23684571612108c1e046b98d6a1ae45b74b8b89ea139a5a6c3b708ad28560ac82ef051e359c083873588de2d32133c5c10bd503f65a38a1501fa099c497860982b2171a133ca271456123c17781590c120b9c10e8d6708be099a304c1590e621cd4182845b13ee108c6a780b484cf13d42b0860909cd03f65a38a2b142a238c4d2873111260bbc0ac845b13ee2e1c497828f15da099c17282e901fa0c2404b8cc517130eec22b4b8783ca2d4c22f8d6696f728c422c8a1c8017147c00544dd8992137441b4b75843a08ea30cc2ff09ea1862576c2ef004a2bb25b7c42301692db60ac82ef077a03f45754a3989ea28e25b5c45914352d1e3018b468c6f079431b4b6389b21f72472c45911c92d860a5816c8c6f18dc42d4b5f9b56139a5a9c1e90c5718ac2e74b4782b2148c1778537020e359c2378b15051e2d3258acdbf0e05285e1de8aea81fb03f404d81708ebb07843ae48e186ca0d4c57546ab99561aa66d2829c8bdb1164470441586b21e72133c2ef142e1c0a0e1c40d082904f60ac8456819b129c02781ee802b04f40ac80cd15ce1aa400a413d82b2033422c86ab002b17b413382ef02b22c545738d6715aa00545a3813c802b2b9c6b3826705de056458a85250a6e070c236852108ae0a5c00a4b5198b615125a7c4e10fd52c0e06d81c1139b02cc20f447984e609c440240cd95ce0bbc23c89cd0ad22b4c0ac8d67019a1c0c5818013004a070c08240cd82b20bbc28e829708ae371c1fe82c7002b0f0400a810501992d2e0668b49809205c24e6c26715ce0bbc0ac8d6715aa38042f68b4715e6147422b808b11ba27325a3c15905de099c58a865c968b329c2534afd89ea106a46ec5510a8d04f6579851d052e115c1fe83c1002a0d140668d27095a04142a888dd027a1522579c31105c9285e009802515f90d861b084aa9407285c22e8a02939b2c544e68b44947313cc51c45ed89da0bbc2f6835b06ce04dc57948d384de37da133c8d315ce099c23c88d188b2234246ec2ef15aa05bc0428c9f1a72062c22b48d188b62342469cae704ce11e43d3c8dd08ba234a23cc26715ce11e430fcb4b168d158627a85310ac111e623c8d6708be099c5a482ef02b2171c573845908b627d44fc892315c20a2431786311966187c14e8c6301de33cc3d34b499692056423c85c704ce11744ff8925051214b46b38a0308be13d4703862f0c6232cc30f829d085215125a4c15908f2171c1338ae705de2c5450989290512359c50b845f09ea381c3178cb3053a0a6c07781db09be03342558361137d11e623c8b4904ce2b9c5a5c45916952d361888c9e9697116c4fb4b4988f2099c5738b47942a1174500463387fa0f0223cc26715ce359c22f8b4708b2116c4fa888513f2265429584f504e6381c31886330c3e15dc2a284790a192d1e1778159169211744ff88871406265c27a82731c0e37dc31a8b4712492d2657382ef142e222c509899d09ea09cc7038df70c6a24a45a3c5f1051e35cc18b4b459b1e115a59ec491063927364e685ed052a0a5c6534b338a762db2597c37b07652cb624884aa863b0dec00542bd83420c72066c16d02e2033404f416982260af201bcda3006e0c0c0b44b21802600a41b549cd962a324c25445138a4a144a4dfc9bf08b62732579c2ef162a13b425384a906aa32545794b139036077c440426785de056458a84ed04ce0d6c2568d270136012c0b842679642056421182ef162a13b45698ae71a9e115c21082671a4e2c4c25683251b2205ba133c4ed0136099a593c5310ac5)))) (q (q (ReplayFast.packedGroup 6 0x301627684ae980702dc033457998aa0be42bc4bf59806085c1068bf498072f9c1088be497f7217c5fd8841098e211a600c8410fce07943e848af83be0784479485f89c21354266883e909f213c45781df10bd213e0f181e1109d2fee26c84d11485172610d806a834f069c2d885c897a337fc09781231745168e2d1814e970731fc6ab4b5785e605ba02cc34107d60162571c3f515c52bde2b5848a85b70a3416d47bb810201fc5ab41f5894607d2398c029004e1eea395c04103e607bc390c4ef094d073e0e782008e3f00fc08243cd879a090238ec27d04ea37d2319c2eb08a6115c1fe83451a6e2bda310c113029107d602781f48b3b125c1be84c48693114c22b83490c650f4e1e98d9488ef14c431042e585de0b9428c82e70112378c2788c9e8313062404380db0b390dd61f5834106e905f623b817d01250c8619283210ab5193e32785ea8e2f2fec1528c2a8e27030403342fb85f60c5a383c5370e0d1c460ac866b85de0b92327c5df19d51326264864e89a7052c67244cb89a619ac29b8255099632ec22d87208cd7134c29d8255000619ac38b8cbb08b61c7a335c4d3085a000c33582550e26116c388471380060d8c26487128cd7095465d842d06ba116c264871c89a714ec12a87310e561164269866a8e6314dc12a84590e611cf602f805d0a3e146c15d425584aa19b21c6c28d05f20a9a12ace0109c21cf2085c09d1a9902e62768d7a806b02ec01a406581720952004c4ef17a100060918065071a320c0858009000230721bcc37919d9273e13d80b48d5301341b544498d522e321ecc3d9139e1124509411f97062ce408f8ba297e708b412c4043808601da5f0c2fd15b12f7e042808b07c102ae08a843b06fe10e200bc2ef010e02240558d39002d2f5e2498357094d2bd629f843a9383066c18749bf937e116422e89c091e314f426245758aea23c207fc6dd01fe2bd25e8c49503d612a20ebc1d704592f360b9816f01d234f24a2c94513792f2e015815515ed2ed60c68af29763087c6c64baf843e08ea0afc463175a057c2444bad88c6114a437c28b10dd2dbe0ef8b6e975711743ed4ba984620c5a5d2c2fd16dd2e7e2a9817294070bf458849f993f2280a585c08b161521be17e82da90db21b422c886e932b116c4ca4169857205a41694b9b88be11425ccca171ba92e5e0ab8452972b013c25340cd8a3e072c06640ed832203b408c4b25804a3562585c3450055254e4a98955088a25924a9c44112a515d65858449164910062ba829a86ff10041bf4ad595aa229a5c9c5311afd25164c182f912892e3617e831896df2c446d28ce696a3055c5a88b6d8c66115a5a8c45108a60f040ab8c808c43173c3108d7e968f054c2294b25922a245c220891e87cb087c1f24a018a7a285c29047a98f522802587c2fd11fd082e0ef832884130824586820b17c9254e22489529613077c6734b05934a0bf44b64437833610da56dc2ad08752b56528821f13050e2e1c583a11669288643c844110ed285e1488a168e5f017c3974891809231f2104c2091121285e149802a8ccf000c3334a158a562d4239cc73915d128064a783011221159617e856519fe0b724fcc45908b627e2104c21504122c624e9c53f05261482470c02b01f610ba46ac8e111aa274a4d7c53f196d250e04e83de925b0bf412182dc91e32c94497443f91e226444d2843f135d23c6587844508822622470c9ef145610fc51f48d5888a11044ee489197ea082c59447bb853218923d8c04d02091ebe4a4830112151ea617f82fd120d1d0608b8d828363176c31840a9815202cc0e041ab836206aa39cc18f02d918ae16282b887cb339c17e83e4883718ac20d473784ea37da39ac2fd04f91cbe02e80af061e0ada396c09502dd1ca617c8d2c8e07084410d8b188c5b0b9c0cd8d38881f0bd404a827b04ad0086147801505de05640108c9b05d21c0c172840f003618b2010c1590e5200821e8c3d10ab51ca600a82ef15aa06bc24347278a76130a37ec43b1a8210d2358c36502b21ac236cc3b3075a332a35cc4f5114d1ace45181e511f11ac60838a1708ad1ab60da848a8cab123c2724653802604140b9460588be07a22b9c37b0761112e29e84c2884f0bfc18b4423802a0a5e2318d6683f315ac65041c58ace37420d4c2ef02a22b5207ecdf30ac5025e29a8e0c80430bbc010801502b21c0c64d801b016a0eec23281a8802b005414b80fd0e6e025c0ac81c5085e115c14a81030afd025e0fc8297002a03f439b8739168e28c4507844708ba1ed44fd815908ae2db404b41f9852e005407e87370e722d1c51882ef03f2108c143828f11ce24cc29686f901de10c44708159142a05b40b881b71b89108e0e281f9852e005407e87370e722d1c5188a0f1466117429589fb02b2025c143845711ce2db437e87b481fb0a5c5a3801501fa291c211845903f2286a211c441089a286c2e887ba83f300545a3829701fa291c47886b9038b108c50040fd852e005407e842708b6071422681f90ba210b42b983590f5107e622d84590e521c9c4f887af02b22db422b41c588b6109c07e8297002a112c147828705de05646b3810708ae11b40e280ef020607e429586f90d5a285c46a41f991ea07e449e444b88b203f414b8015143e359c295845f0a8a186c62c8ae0884f108c50a8a01012d) (ReplayFast.packedGroup 6 0x32fc42d853d0b2a274c4db4d2f892207ca42dc29310b534a60e3810903e5337e3e88273101931e628981f290b7329c0f947e99a5231e23e6c7cd08b21f2a31bc6370fd207840f1885a99af337c66b459b8a3a018421d433b8b3609f2158c56b06760ac40474d158a3a147c2614cef83b6339a2cfc14b0b3d177617c85dd1a292c8e2178c1f01f20d0c216464f961e2572302c49107d1167e327831885530b2c0a2428d85f20a34154829d0b9a32cc2eb8cc30bd62c8c6778319024a13342cf439b8736328c0ce85cd09123164302483390662134222881c9a5713540644d2986fe2c7a5a2c0091689348e17b894c89b7136c21749a788b2269a68ec45b0f6d20f641984591079345617c82da9a230bf438e4cf781e62e12269c5df09a62eb2645c51d0875243e0ed8cf6920b241448744db975a118c26d4c038a3a146421b459f85b60b64645859f04f104061808cac81f303e4080802a96a3149c2c945c981821722572c18f1a8900960128b5081870e8406146118ad6184233cc56b0cf11eee1628ae4892f14ec24b41f5839a07d22cec02d18050fd629d859c87a70fd41e940178046005a1c1c07d0f75001e1c1800697970bbc5e54d0f85e22fca5a8c01116a1057e2a9815e846b030411a4017801e005a38cc2910e3133c61a18430995f012c65740c38062086406148e9820603ec03148d9806631da465ccf500291f962ed82a68bdb23643f288e90bda232a46cc8d90fca116c4744c738b8a090247dc2f318e523de1af84308983124467084c08bdb32ec2f647e599e223ec3f2809711ed1f9626887e499fb15ac1798d350b5133ce2788c3096c303bc5b048cb99e6232a67ac4f11ac933ce27187e499e313843f24a25885e28942164cdf89ea13dc5264cd7949e13cc5284cd189da0ef41aa83e0999b0fec2104b478a7610ea58ec46f168d28962428b1d0911036606c81c0826b10ec07386fc8233148c5124033885e10b4026836d004e0d1c1a184350876066409a8119006608ca442c45b1109331e1628c70996f135c3b24cb592de11644bc497792da11644bb400187ce0002602c35b180931ce1608cf098270be41808992830b08540c2404582de01140b64bd9809633d2364c4e70d920b62086c10d098e133c40a410d902e135c41f4069821a01a25bbc467168d2bbe020807695cb14e42a5436189220d824a2c2f502d9125e24b837d09810ffe045805f07fd250e04583fd1b6d179e2a8855906690bae20983e282430bac19b411f823e04845bb812d15dd0486093812115c916a62b582f31ae9169e02f89b68b172f444a244cb847212b6690829a87d313bc25643c7843e304a1dcc0f71b41053e1778c1c817b13c44a1409189961cea047c2f3067100161f480bd078e053c2d485a70bce162c1dc8005012101a6047806881eb033c07a49b7838e26da1bac03100cf0dd40334b8f87260fc257fc0dd19bd10de6e0822c832f065c21b4ae380b6035405a49b78c4a36ba061c0c300cd25f61e78ae2929b35e467541a798e60c540bd81a6927b2c446d28ad686170c2c4da490f927a26dc17c897c920b241448783011299241617f82fd120925165ec8aff024e2e3a3d4c7a91289324e4868301129501c60388ab999262ae22cac5250b2929be29182d314dd19b602485250a4e0d143364c9f888220d264ac52305a629f2649c03d14f92a0601e8a80984b145c28a8c2497cb148c1698a5a961b2f94109820d16192f965f2821916312f8e17e82ff12052c5e08380b4960f2c5c5f18b06961f0bfc5874c8f926225bc17c89a68faf1f5c31c8808962f085c10c820d162d323606a807899070e94253457984e615e263ec4ed18f93206042808716ad31f61b18bde98c313c46304c6d843e15e2224c28b08912f8e109821b04322f8a635c52509de322209bc4ed026e0d6c5ef41298a3a04a2583cdeb160d316e301831098af0bac173462989da18a2628c36308610d3612c834d1989313e1dd846508a10a0e27783690505313624a81eb017103f617e80fd1719312e17e864f1719312626a84cd11dd30e606180c115551c9668881fc8d5b1f7c47381e110ad1a3e392868f112d0e9e1d3843a86eb34441ba4679837612220d5c54f035602d2336c3d706e113762358488876714540c78d14835711a46ee41438f1607943de403d8a4a30e41d98679088a1104223803d09aa1db201ec54f007a1ab407785570dba14943368813106a06ac26e403d81de145401e843b00ba050c07785570dba149429181ab17f5050e29284d5102900f629285570a9e31240da848902e610cc0a183a900793126409883506f6137233cc3b30a4a148c5fd852318721f9c07987730cea19e429281ab018e206a0d5c0ef0a2e14542ab837b087610d4260811103550ece26c83b298871efc07988f88767149429180c7187203bc29285170a2a155c29184e111e61d144f1874901e61ef4623843b086a066462284c10357100c62183b3035605ca1d9c0d101960eca623c37b188b14942918bfa9887017407785570dba02d261cc5250a46149c61c84d909c2287261cc5250a46149c41584d510610b7e145821f05bd30c62938c608447088c6464c27802634a2612c37b0981308e2778cbc984313bc254439788be0e5a60fc53f022610ea60ec5270ab5306e217804d0859304e180828d05b1)) (q (ReplayFast.packedGroup 6 0x2bfe1ab8afe96331d342488b1909512c8e2708802935f26bc3a68b1989da137c4df4aff89220da457f49af8e9a2d5424884a70a4a041c65e804f0afd12ee25d81ee82131d342488b19135e13bc591839f1906107c66e81089647124461081ed09de129c292810708322c7e1aa857e935f1d3458c89af073e107c66e837b02112c661fb83fb021126be20c84ed16aa12443e3804f03de007466e8ccc8f3b00441b489af17ae149408384a70a3627c21dac35d0f3901b608384a7076a01b432341c78a7a07bc0e38bc6815714fc0554b178ac208ca4d7c107095e12a41b486468fd3124c3f444bb838e26ba1fac52506d60fd425d849693e7116422d89f2962b0d3c2b74a0f88ba283a585c1ad066d208622c845d10412c1e60d802a95ff149c325485b90b60eba57acde1075d2bae15a843c95bb0bd412c4a178cea10ba07cc0f9085d12ee25f84bb168e0ad46ea4a0198360db421649f18d3a10c24ecc19b01691d3626a854117f6150425e837b0e9a118c6a94469820e0dec6c2846b08d202d4131806f165d0486181812091d3339c6d28d008b570b0433943bf88ca11446278d81077e16aa3a6c8e90e9923c60ff88f0939f0bdc12a495386ca03ec015494388b611644118415105523a62708541097a116422d882b1976208a470c45b08b227c23abc509062d1d4618380b48e9b138441a474589c220aa39dc26b0e751cf64ec845b138d1cee17b86ec8e5f328c2f6472d88c610e238bc71713b91c6e16786728e2f113456e470785ea1642381c30118b2330c656845f05b6052c229470188b6245a377c95508b62542376c56b0376023a374c4630cf11b7e3178d9a8dab2454223878c8ce706ec36686730cf11b3e32789090c9e304c4a3464f8c9e0be458789208d8b2e9c59f812317b917ce6e0822a8943123c2f085e30be6171430384a102ee0f2427546bd88b6270a35ac73106d91ac66e08060892b231422d88c280c30bd4030400380061252356c00316451a760018cae81f3000c07c469380062d1233ac00311d119ce0018cfc8ccf000c4a140638006018a32cc003162919460018afe8357000c0d5464b80062802323c0031ad118ce0018b168713000c1c446298006273a2dec0030c65062600181888b37000c5e5458580062c2a2bfc003173115be00188e08ac3000c50b44c980061ac20e1c0030385112e0018aea884b000c31443c1800615fa1c2c003194d0dde0018cc48577000c6b142b180061612157c00318f50a7e0018d168503000c68940b5800602d2131c00318b900ae001802a849b33d4211414988b22622058c317043a09ac68c40a592a6256a048c4f10add0186278809d04b1017e177815905cd01761778d8680b713b41f14051855e073a00ec1ff0895000e0488d99003a000c7078060803b000c33a401b8ad60bcc669400d88be19e2001c09100a20034052828100060bcc0dd82b10e7500360288003029215ac02f805d00b6003400d8c890a32145415f8323160d006e058801d09e20f041e5400d80060bc4006801b1aa21bb20a4c051000615ac02f805b001a006c126826305e2156c27781490e0d098e052805f00b6003400d828103de0822126c05f00ba146428a82ba8293017c02d824d1619014602884e10d9d014602882a30292117c1678611000505260a4862f09c21d5c2b087508293000c1518051059e376417980ef0ad632cc27086b505120a7c52f81e30d261bcc3a2405182920ddc13184cd00a10dde0a4865904c7000c02e805b0376162a12ac2ef186d059e2778c30828f2ffc25b8c3a815f0be45d48c5480c313343394003828e000a00cc2f5013a13c412d40039c020b2c001860d015e006403086590c96383c6b084c90ca101860a48090803302bc306801901de018402e86ad0cb22c7c1bb84cd0ca1052602e805b02910066057806100ba2c7c212805b08b2095400c8149836a052200cc06100be0064006810517022df41bb84b70ca102be3068701015e017402d82630d6a1d5c2c5811f17a203bc0b3815b08921ba41c2859b15e50e1602f805d056e16f417b833b0e99098e02e805b070a162c057805f00ba191c151831104c61c5c5d14263815e191c151831100ba016c08f815b02ce0674380806100be10ec28e8af304c6049c59882a51631191e057805d00b6047c0ad816701de067438080610c8e1a7436a84490d7a322c57946478e7a1a9439743858236017402d838484c7017436f8b9d05fe1bba001c003028f01740308af48007017402d80030292162c323400380061b14380805d00b606740a38647023e03bc1318ca3196617ac18c82ff0e350e166fe811e828f000c362819d00ba016c0a380ef0e02017c02d8263070a1c0c33345498a6a1522383c1f304111c06030805d163e1cec3838377099a1c020dbc1b70e592b7e0268b488e57147c28e81d109891ab602d805d028d12562928adf0711071e24a81c709511a3e34786ac897b34ac06380c909b2206a03ac05b0082071c2ca885b00ea0804051861316b212f43958343173132fe22e89c896b3071c1008af510b6071c100811315dd26de03e808316b125160da89448e5701040f984910e55216e309885b038e26dc25d872a936f26dc65f80411a52184a4dbc61310b6071c25e872a85d713c4175485b8082184c0e38d2f0082184c02d81c7020e) (q (ReplayFast.packedGroup 6 0x138426a800305aa0d8416a805b0a5a133426a8003019a0ed42a2861b18b20eb450d837b0a76043c22f8ae1143d0eb622c88e70b4e1ed216ac05b09c2135400183ad036a03342a087451b3e117416a882301de37bc0de82cb0c410eb602d84e109aa0eb21dacc491432169c3dc43ad8a821d146cf85a70ed90d864a188348497116441a40af9046104c057406d90be016e2ba800300da0e7c270805b038f2084414845b103d01b600184cd09c2016c41b846907ea0d741da89df0882185a02dc003019a016c1c8800300b601b4001805b073e124427080cd0a820b3c1b0824b038e076c610827f075a1f2c23c8c14875b11743b385a70fb5071e2cc8bab0d25016e27084cd0006016c6b081c680b711a42d389af00b61174412436189c213340018361075a071a036c5430a760dec2608d7c80b7104c1ad8c0509da016c04e8b2500d9185e34182d48bab14ec1bd8463021d0d8659e837b0a86337436c424b873e0bcc0dd801b04962d541b08da902e62d5c074810484972f34023824b1b4d16b62318616837b15ac0de870a8aeb3584001454399c62cf2295c4e109aa327c3a2444d89ea29121f1cb9d024e2cc21acc35907c5074628e81d11a29111e28c872a888b26a422c899e8883113422d87aa8853238450789fa875b111c3b743918ba20e2e29d837b026a10ba166c8d10f4d0a7614e892508ba24a214ec45b08b2248a088c9a71361043e58e8b9707210426088846081c30bbc2258aec815f041c1bd872b075a118408786588007000c07040a593ae116c4e24003800602942a08107097a13bc004879d17ae15ba001c0af09be150406684bd014a149c083853b0006174418686cf059a17cc0848c08815f029421384df014a03342208541097a0e2c24a8289002a17442148717085e03bc14e85cd0baa188c38180ae8883137c396443f89e23072001c4910a76306c2168357000510a601d82d4884f15ac26d438b89221f4a146c38b166e0e4c61640a589be109c2748491014a2bec26f8c2103b6033421f8b2309c21fac2cc8441102610a414682970ff110fe2748491014a2bec26f8c2103b6033427087eb0b3211043748812814b029426f842789c220421ecc2ff103902be4aa88ff18c61e3a052c0cd088a137c0578543014a17b442988b9115209cc46782ff084e37cc6cd40a5815e150c274844509be0334248845d0852138405283d905120a742e68cb318b217ac5a2843f10fe220c17f8d9a887f1504139842710650f6636a891308c60f2c3e383cf1af902962a0857507b210fc510801504e631b405240af95f613a422284df08ba1cb429685990dc215140ed80ef0c3a188c5968b550bbe17c42ac84ed169621d44c28159015e2542222c52b088a13a4396874d15f616b437c474d888a173466186e90e9920b629284ed03dd1d362a083d911aa288400a83c701491cb60668b4e8df311145aa84ed0dd226fa295c52b09d2124429284df0e5a1be425281ef08b22be237cc7c70df11cb60ed80cd0b322d3a295c4e916aa13b426f852b0df31174461452b89d22d5427684df019a11744df89c71396244c0dd84f50a560a2450a86f9060203bc6f789508d271f742cc87ee8c430c344828c2a8b4f14b414480f3088e1be2289c1bb002913a62a084bc89770d5c2b744ab85ea1bca0dfc3550f8d012e31481bf05e20ce2023c047009605ca1c3c525020e12444e9838688d3138458f438795fe124459684a7184627c21a8c45910250aae10f82df1bb613a20f7c56b18bd047e4f989fd08ba2842066c0cd0e9a14940838d6118360384216849106ae15fa084c4df09c21f2440c821f0ff1033627081090e9a150406681c7023e26bc22384ff10b60bdc0f78c3505a615ac37682f319421bcc2da41ef908a13d41c341c7899a20b208fc1090a7e044c39640cd8e9a14f42488351019a071c252811f095615ca0e3c0cd06a21d34248853d020e071c349837b022a10ea0e3cdc9009e071a08fc0cd08d20422066c3510e9a124408485250a82041c066811f05a607bc2ac84ef197a06ec5e680470c9507be08480cd0a82047c169856b06a21d3424884a7009e12ec59081ef05e21bca08fc74d0922047c3e38b46823f03345be835115de1d34248853d0a4a0aac1a1847d0c4a379415a811e8557041c59f40cd8e9a2d241a8874d092214f42928107094e013c06684bb192e0dac1a18de50556169a25dc74d06a21244253804f0a7a149408383550ac21482066c3510e9a1244253804f0a7a0424066800909760dac1a18de500ea188225dc04f0e9a041c1aa8b18819b1244253804f019a12ea1a8c74d020e2cb45ac836106a215842894b7d89be1d925acc74d16aa2d262768b4789be204422e880e968b137c5914621836a188258fc4cd0fc5130e277869282131d3408480e11ac2130a4d7c4cd0edd216e1c38a1509ea21162668844898704241fac4e1099a20dc22c882c870f133442440e189be0382084c74d02120e1c1fa44ab8082332c03a8cdd09850e1e248853d020e0dec6f281ff09560e1426083868957216c25543f5935e1d342488c2103da13bc292810707ea2f5c32543f5935e1d342488c2103da13bc2538525020e2c7c1fa4b198ac231e24d7c74d092214f4292810716322c9465e89af167e27c6292810713e12cfe027864a96331d340838b2d1632) (ReplayFast.packedGroup 6 0x1ace304897f19da3294067459d8a4e07ba2a9c0ef188613962178a22893b0bf4133424191f215ac5268ad312fe0a2c06785e1193a2b5c42340cf8516087c16f82d902960bdc2a9409f893a2fea022c6ed037615ac179804502de033c120897f09ca0b9404f45538dda06ec179816d01de05bc067808d008a09ac2b584e51146027c6b68a4303ca1fb415044e58ad612ac5fd424191f206ec179816d01de33b42e985c50dda05bc067804504d615ac12086f30993290c253c4d9108d090604688a3013e09046b686b314850f661ec87ea890b0fe44ec44479802111c457870d10b1111e42088af113d0f4622385928797066c1bb415f8796118c0af83d1090911ee13781ea878b078c34342a784e207aa121c50d078a1392109c3c70602090a108c2750c7501b6298806d054d07ae0ef8baf1a422c220b5c52b101209c4438412b93de264417e895a81af07b40f5802a81ab0b2429c82d2811f023c10d821317ed023e5958211163500fe306811b197206740478539007e34945cf8546807f023c65885390a46046c65c819d0146035406b85470aa2154c2b38b9f024a374c01f84a70b3a31fc12d812b034204745f7847b17e104ae3478bef0a162fa2092c17302de03a438f411d89921f5c45f81df10e1023e08d8cb9033a047469f82c90ad2023a08ec19d02360474076816a823b04ac08e8125170904ae5bc812b174d08a600a82288f9f021404583de8d8b24bc22c89348d0f09d447445b7813a33446288c4d12a5168e0f2828b091e052c16f86870bc10d6620983588b1b1df410f879286771634362426784de099a176cbb505d905fe401881706762072071c5b702fe038c2d1450587f614120a1c1430ef914ae13a82730f9d129e1ae852b094d0ee60df83b91109221e2778bf2910b002401581ed084921fe1b484ae90bf1174511485b997e27423f7c3630fdd215e1aa83670ac120ee27b8a488fbb289c22c8a3a8eef20ec22c883083c3127434784590fba07843bb47dd8f9a078c2ea4395872a10623bbc1e50fb91d763ae875b03c61dda42ac117031e360a0a2c25704b607240a2485190a21672429c10315be10c2428c10311ed211651f845914550c1e1798307161520ce51b845b141120a620583650add208e475845911c51d760f2875c9043227422c88948a7b239447644c9893a13221f0c4f50bd90dbe10f83e105bd07fe29e842f06f6040c33a84c503fe1672044c089010a095a007c00f00460dbc5ef459d962a10b2170ccb30bbe208204dc09b05c1115604e82f51b42208c0b743d79a0e16720c9c193033605bc1eb8454904703a43d8437399b619442dd80bc805300a41b9482199da2d8467544a18b9e17b212fc52304bd012e051804a870f14ec1c343e183ca1282123c6cd077e0f820a7c56b029e0c0c1238da282430b04090481f89aa13843e74807892230823f8c1070c9516162c2845081570d5c055843d86d20d5c367437d80560df421e44bb8a4a156a0a2c3030459044e089814485070a0c25d47ef87d214ae29584308f6b1ed422e8459110d1fb663985d2871314ec1c443238ad6156a113c22706460b8a3f4c0a713991e763ce8cde8fcb191c29047db89b21dca128c089010a028c12847cb9972324412b4247848e1bb23cec2750f39099e11d8267162108e613382388f73136444f47b5910a222a3d7c4d9104d1eae26c884a8f4f20c426c8a1c8f3b09c4439476f865a122e131848a86170c2c525474d8056039c21c474588b225c2396c94b08b22522395c45d12c91be63958be3192516362c6812f024a2bc22c6cb01024e2e421f0cb7701690e562c683e0863f0c7c22c8a390df20ed218fc31f09ea0e5225ac4b509662ff2395c97913620be449b47178a62158c3f28630863f0c7c514470b89ea28aa36ccc8f0f5e0bf417f8900880f101c36c43e387c630aa37cc4f714691136279844c8dc30ccc5ab444786fa111a06ec48b091203741fc841c83b308a40ec46d9939210244ed46d586c61062367c647162d02be217842d07962eb4231897d015d1a962cc834508ad1a866d680630c951a4e21b80608d07285c3524623997617443bf4487890e11743114659860209f231cc089010a1a82311c45913fd18864d1845913590966044808504b118761a582ea8c37186c22c845d132d186e4ca899c8c2f0be465445d590aa116442b45bd88b6257a2d3c8b308b222d22cccb6d08a515d60f185ce8a8b1fc422c87ee8a8712445a84541900e1164402452d99f2006205ccc51017214ae08180fb0c8d132631c87d703c22142249c4c90e21121e4fa845b1425038608380e088f312443f444698a3a2baa0dbc2f1036d000605f8000884b06fc212401d89320072013c0db15c900960138024837f124c0df444180fe26da0d3c1070b79061629b88d8830700c40c240c5818a069a002c18300090fd60268370876b28f422c8a28875b287c22c8a3286c324ac22c893285ab223444b415b804e0df437e410f8ce61744167406d8362366a02dc4cd09c2016c06687f5019a016c00184e100da35841cf87ef08ba1fb2036c05b09c2135406687f280b701b42e8805a815f056c243405b800601b402d80cd0716217a036c05b021e14ac02d84d50e8a016c27084cd09aa000c066845d05aa06d40368823015e153c38542d5819a17541da410f80b6))))) (q (q (q (ReplayFast.packedGroup 6 0x41c30481990022024458e86291a32093c3938bfa823f0094045809b0022024408f83ad09aa211208fc091023e135436285310fba05c44bb83010266052c67285e5037318d46cd417182b204ce083808b013600941798591036e114c33382b10179047e012808b01360044048805b16f503de3a289668137024402d809a8123024404580250ad2148c17985b905aa13643e6409181160244012408b804a1ed4179808b0ad21bcc0df84288117187c27081c6804b009407b808a821705c410e84b881ef016c30f802716f6016c06dc4d90eed033e17c80b08137224c22c889a804b0094045c86d0baa1f343da801501ee022c0ed81e105aa13b45aa810b1a222082045c01501ee1a1c41040258a460bd40128027020e022c0ac820f023e164429c852d005204cc34e408b804a041c04e81b9004e04cc01481cd0056013c0cc84f105ea011c04d80db072a0e045ec815303820104067808b063e31d416281fa8117046c0fd82c5011507360128027020e06e401480cf0a46004c0e6857f03f70d8426c854483af14e431541b98a4606e2067c025020e148c151811f019e06e629b8692819f0a8c083811f019e1be401382f503b600a409981d7037200ac5ec80470296067416d85e1193a177422285410aea22f20dcc1070546047c06781db03ae009c0e48d1904d607ec0dc844483f71ca40f6c7df09b2239a0ebc5a70e5a25e410887fc823f009c17a81590b2214b4176802917b2112a067c45905461b64067853d022202c44b740cf88b2033c08f85a70e5a1fec0f18210823f1164067811f037313642a0411f88b2033c15186d901622d8a067c02705ea11141d68967019e237a04cc90b08b2243202ec93108b224da012c1c7037e10a427780251b92134408f4025804a0a740df8429001227e408381c7013206e41c2805d068e097a04cc9f9004a0a740e3809903732e5c22f81b8813300940df84290012041c1c281d700bb0dac354809900ba07b20ebc51d0a460d1409e8730804b06fc2148009020e148c29c80250386075c28f829303da1c841668107001200ac4fc85850686117c61081db19ce173462c83990982047a0f6c2f5013207b444341d78a4614e4012800905ea07ec0ab820703ae1f92103c1ed0fc907ee29c8523069214820ebc099110d009617a8159051e00941a487e503da2b7c1f441c383861cac4b041c388b216f20dfc4d9038d06e639b861a8367063c06c419986e604de00c8cc91a31042e44c8459111d03de431845910c903ae139863a81af13b429c85231b92124442b8520814722ec22c88bc804f009c6d082f50b2203a404380a3084902b605e829f08a1028e0138da105ea16440748087037e035a013c1bf004e06d409b8885004e027417a80f702ae05c2045cb3b03f62dc2013c09d19a2009c17a84ef0a4a31bc04e84ef07be009c3e783bb037206bc17a84ef0a4a156c2408b971ace035c1a6402780221494013856d18c1009e0df8137004e004406b852c804f004404e82f50a4a055c5cb8171004e063c07585371c0a036429084a300310046045809d05ea13bc00481bf110a06640d980110fde343c25784bb0b360c9422a408b8116028c05686cd021506ce0df82f5110a06cc6d080e90b2106ce29284ef03660cac68c41b3837e07b400484ef0365042e05e810b06b610820d9c52503ae0c842cd419983660ee2022c19912fe070c00a8045038628dc1038459144615b467942079066070e0cc829712fd06660cc8a4e8163070c0778ced0b9a32cc66185eb016234ca0e1c09d05ea36840b8819d0b3d066647c804513720bf40cc8ce719aa32cc0a585eb03862eb451b4199854a01144dc819904e6228a0ccc04513720bf40cc8d33054a178464e8ced01de076c1358019048106660ed82a5043a08c445180610332282467680ef040d0a9602289b905fa0c5c47485eb1966177c6768d3301de08740ed824100c2228c10f8a4c84832824103c45d09c9070e02289b905fa32ac3df85d10b55066602289b905fa23e42e68cc319d6052c5d68832819f0bf404e80cf0bd632cc2ef8ced07da33aa067cb8d1a02067413585910032052c4874045838609044bf80cf05e213fc19180a7016605440d68045146e1644504841f081209044bf81c302a2315c1558207127e335c6038c3d054a2ecc0cc8d66864709044bf80cf0e9e05640db8d6708da02d20e1c24112fe033c155893f05ee0c145278531094e290c5268d9b0c5e07dc191821d050a2e2c246859d076e1d3c0e1802509850c8e120897f019e13bc3a7840f016a0c8c1fe8d668647090409e897e8387070c05e42418646288c067824109de14943a781ef0b6e20ca191c0cf048213bc29282f106461322120ca43149a0aac49f8a4f19ae14c418085630c5e177c0fb8655076e115c0a58ceb11f1084e1388a5f03be1fb2067c8f90426228c20a82410b9a330c10988a3149a108c067897e8483090452182ab0bf624fa20aca0910be084c155810e8427228c155893f149a00544bf8a4f19ae14c410942ab8556154c51b859d106610542d5c4591445167642384e313cd154e2d582ab8556288c37484c988b228da155c5530992228c304897f11f233b42e68cc318b2174c3038a4f149a335c10f82ab08be2d7a264c59d0e9e20cc2db84c88b3b154c5fd88f9149a1acc45184ef0b39) (ReplayFast.packedGroup 6 0x206400685a30f9101e6085852319ea207418087f8807f047c01f80e50ec900fe08f881302161f64334803f00f220442178cb101de200c35581a105161fe4341817e807f046c01f810b0a6e10e4076845280f3047c1a8403f807e066c62d810a807f046c08f810b026a010c6e98079007e10c406980f717b904d609a811b021614dc1f1833b05920cc42a341358236047c08585370fb210cc09a842f102203dc67b411f9b32042e02d881a81bf33b40ed80ef021503764c88273110100ee00687eb0076060406f80dd0ad2087a06fc7eb124200ec0c0890909da009c42e81df0d0e23fc08f84910482037a08fc6c7023e1f1a0c0c91308ba174448a403b8fd600ec06ec4e1123d00ee3f5803b01ba060410fc4ed0a4a375c47f802710ba0a9c48e41818fd600ec06e892112120b242a4891b0e3a2b4c58740dd8ace245c22c89df122900ee4898d990e01003600689190302262c658821e801b003406e845f118e27946b3845312ae052c180803b1299003600281811316003406ec24f13aa06044c581bb118e279412e82f70602255c40a80dd10f6084c046815916ad03760c0898b09d2278c2b4852303761bb467a80dc84bb093c4ea8181131606ec17988c713ca32b43178cb305c2255c34c8dee849f0a8c46389e508e209744ab81010c5e32cc127858284bf10bc002425d88e206044c584e913c615a429188cb0d7906060c089e51232205413a861913c1087e06689e2830306040668d9913c506061898181051e275438a800508b6149c4e18159027a0bbc465825d06ca0ef41748dc30add06064ea88c713ca255c14582fd08b6270c058887b026627820bbc7df09b2239c02d88eb09c6017446240bb860204ca01cc1e5091e0a2c10f8ce706522e1c2e985cd007217143038cc302ee2ebc27384eb1a6602ec1e4826907de0604667424b8b9634ea04cc24b04be02644b8425f89b21ff2127c03b0009092e3fe84e312a908c622b83d50d4908464e3895110ea0a9c4614207840e08443c542078a6e081c32082310f0e35843bf824b099e1e22125c52718ea12442a38c990ad20da41ab864b0591084626a87870422081e3c1820708ba1e02103c2070a4600142b3815e84830bbc2158014840f0f0c103878a8463090411887848483116c216878106c6188c26b8786846313543c5856709b508b621f80048423137c6b0877e840f1e0426f84cd09aa1dfc3c4839f0f0d07ee5ca84a883db087c24e41e18a5e2b620e6c3051bcd071e43488a705fa21ca0b4c53f02d1070e29285968383213c3ea87c503ca1fca0dfc637108622840ef88f48327111c54a40d78eba035a0abc40b160d04de27a8655076e04f208fc36706aa009c177801502b2112c07081b519360ba42b8819306ed042e17a809d02160182088c26f05fe2b6207bc81308862042072c5d10009035e3bd878703be1db2056c05b0147028c3dc87d0814709fc3ce81f1088e2f9c1658d9f014621044da8a4b0d0e05c44bd40a38f3a1364406884d11d2108c400409b8f522f5204ccd610009022e31c856080bb3584023cd990009009632384a8802306ec04e84f1037a0d6422a82ea800b00441178015000a169c008822f002a00140128289008e2b5c0564047804a0044023822f002a0014396808b0b9a316457e8cb4804b028c04d80a3002208bc00a8025013215145b782fd00b9026605180470131028e008822f002a0014056801102ae08bc00a810700b625dc26c80f701ae134408f40058022011c051883d0a820bf413983170bd617bc2f485c10bbe07dc2bb8c59026e087c27a8bb1150a036c11e8b5f0a1a039400240a38146044400883b505fa2dbc2f64111802209bc11780150022087c08884f505fa036c2888ad8814700440df82a7014506fe02386208223011c00883b5022220f429e847b196906e62f58a02823f00441178015023d028e02380a282af00440e3815703be0b320abc2cd0022011c30d81c704de055c14e8171038623a44fc417185de0a3c0ac825505d20bdc10e826682af0044023861b038e09bc52f87291a5a174c0e182f70b8a0bbc0ac8b7505cd051629982ff09ee2b62023c05b008d04ce10f80da808f011c4118047059a0bcc19f84ed008e04cc22c81ec82672d8c46f409b915a1164455404785e6004411780470a4a026c09985690b7200540e14133802208bc00a89768137011c04d87dd0022011c04d82a70eed026e29282f3002215a42dc8487054e071a023c0470135036e27a82d90d92179428781b88137026c008822f002a03dc153824b1055026e5b58a2e808f0bcc023833f01b5011e06d801103ca08bc00a81330516051410f804705ee34c2023c011043e08bc00a81e5013609ac2f380470652174c0a58607169a356a0a2c4d9026f20e422c882e82671364056411f92d211644b940ad8ffa11643fd409b851600440f284ad175d02465d786d30b85022e008822f002a25ac22c8974808f00440f282c319ce17ec012c90108b2240a008c11f004a1824045809b020e00442a78047058204dc04e84f105e609ec1968591179a054c05683bb0699011e04e84f105e60c1c0238d4f0c51011e0a283348023041c08f80250c12022c04d809d09e20044179855b0122147c28d869318fe08b468c86e1065602b40ab80470d4216ba048c08b1a9e009404d808b023e)) (q (ReplayFast.packedGroup 6 0x4a62f185c50479021e30187530d6e04a417b80830102021c3a38d5d0c1e17940d286eb06061d6436885310509021e0a78c6b010d053e34a87530cee1adc03e808103be053c2df823e829f020c04085b31aee1d62094c6b7010e04a4635867709b21d1a094c1290dd6021c376826b00fa020434a867703be132c1438710825306942f18607022f02043ac80831aee1d4a076c1a50d6d026e6bc81a4810f180c03bc08301021d6435b875300ee1bac0d28d970bc501de3a9873f002a05643ac807f00fa13d422d8723013a04f42dd8b5a80e700ac002406398aa0e3430b822080c3116c3d6402b885e018417a80af0ba2018c42980730116002c01582d100b60c343d48b31185601dc1d1807880ef0c343d48c2b16620f8c0978131013500ae21680af011600ac1ab84bc80570bd4031885301f6041c015842d015e021c0d6870700ed021e17a806310a603ec083802b085a16646a78231013a18a405440778012309a030c42d01f60bd403188530ba2002c03081b7034d018617a801700c20d0c37e851d0cd6065c5794073990a01cc065816e80c717440058527010e03b4217810301f605840318537085a10ec1a1811700561a742a8807680c710bc0b080fb0206021c057800b0a4e04a429d806316a2053c14c81cb1b821a4c56e84ef0d6a10b20a7c087020614ec2e8815b089504a621680af00d2174400580ed010e02bc23c80090505049e68e87ac822f0bd421f80af0de6061207fcba1166e049c61940af801617441c5808b015710b41ae8bfa8153343412d409b861a026a045c5d10016022630180858a6e0b242a540618056112c111400b8a4e14fc0058c7f00c2198c0f9400b801601840198bfa8017021423081150016149c0838c1b0d4102162178089010a13c4030800b0a4e36b4500408980c200cc0344085810a10b417a8259001614fc21d8dcf06860dfc33a8232810b0bd412c8061001614fc2938115085a0134312836d0d6200aa03bcdc115b900ce019806189de10b400582f50466070c2518259015500ce29f88dd0a4e14fc2178b83085a306c00586250c0609442b78dc100c22b740b086a480472e240bb400b885a306c14882930046021401583430a7e002c21d82ad0c19002e60d82910526008c042802b087a0d3c1a1800b00d1008e057853f18360a44149802300560d0c21d82ad056a0a3c019834f0832307c044808b005201dc104828d007d022e29f8c1b05220a4c011802b068610ec15682b5051e00cc1a78419183e02240148c8d051a2c3401f402380460bd4360408980460a4c17a84ef087a320431c403385ea13c40ab8c7d05ae2fca011cc1b0045002e094800b19c211a2011c02309b60a44083803301121ab442884ef05ea008c21f808b030a0b4a045c02318ee00cc0448291020e1ab442880a909de140c03482910526125c0154089804630c2019c0331962041c1488851097900ce0b3802385ea1544011842d0ad612046a983430115008e2a882f500461584044833301fd008e21785270aa2008c195828f0a7e0bd40b2843704ad008e14880230d5a00cc2a88293051e0bd412681fb02ca07ac08b818f031a0adc0a7861283f70a4401186ad0aa20a3c17a8cf103f621540ae81eb81b207aa126c29100461ab42a8828f05ea0932019c29305220bd419880ff006600aa126cbf302ca057467881fa80670a440118851052614fc2168353087a00ca120c1a10801089e006821f89b200fa0fdc7390e822ba20f5cc0304ad058e53e855a827732e409d81248087010c0b141d9855e0ce201bc28f023e00da0b1cdd3086103562b3854701aa31c208cc119044e1e4208cc15f0222138c02e807882231e4c270815e80f31e840af80790ef204640b1878d03b21e5408887a483b3057c26c800d02c61e3408c80790ef209c40ec85230ad2081c0ef81eb14be1e3c2e98dd70b8a15dc276850d079a1e620b1c20703b232c43ca815f00f21de423d878f03f636643cd407983b209046588079023313d43d2407980f204643d24079843e081c0af86490c5e32cc268879f00f2201c677878e82331e34120821f09de07640b181190f1d087e10f815e8483057c12084d10f3d09060af821f0f2a1e94103880703b6057c13a864911d201e43c7422789b2057a10fc4d9001907ee238801483b3016c3d141a382b2068a0b1c301164d03a6217842d0d4a05642b381630a4e156c0748c1b020e059c1ab8647094a15bc706851d0a6a14e410281d882bf1dd4113815f03f61d9a0afc21f02be1db465d8cb6843f1dc4103876908ba1d9c0af82270a4600142b3824d0ec20a2c63080d705361734661875b07ca0f1c3b18cb10ebd057e10f815f048236643b942419ac2137c01f415f82be089e02d877282bf087c2b387690a4a11740af8766843f00143b589df08b61d9a0fdc45b1b321daa0d1c231085904462988110830305ec0d14113858a044a025c56b009505fe24c88f0829f14ec1be4135865e1dba055c35d0155047e193822681ef149c3f8404b814e012a072c1bb0606053c37685b515ed034e163867280f3124429284ef001207ec1c48593051e0f4201fc0d3100601e401f82f7103a0bf412a87f881a701e4658810a80f31fac01f807907b2200a03cc03f0fb2042c291856905e6047c409800508b610b440788cb13be01e460e82310ff2) (q (ReplayFast.packedGroup 6 0xac00a4013821613844668037002600ac42d4013806e004c077842f10b5004e00980dd11022c4c15085d3196617142f5823b010204ac10e82f700bd00de01b895b002626444f780a1001a028c0ac820f0e0e27ac077819d026e182c3078c9d0be2328c18c89cf123d028e05080130145028601b895b00262b4c14b856c806f27bc009899105fa02c406c88808027004c01b895b002a02846b340378026276c466803f006e12f4013845b139100de44082a713d5004e466801312b615ac4f58037054e042a076c53106020b8436f40138ad6004c01bc0ed1101004e009891f03760bcc466810b042602340ac816e802706ec2b582f31b460c0c2e381210dda055407280f502e60414009803701db12ac25e40d996de042a050c46d08de05640db8632801f003c20987ce812f12d40a34055830e015201dc03b11510176248865c808f01744c3804709be269202ec0a1134a017404b40a189c2201204bc99f012e13544d240978142268404b80048143131c4cf409b82f609840c085b1013501de03b80a080ab01dc02a409b80ee336204cc0770b1d021e03b86148107142c55b4081862e264203fc1e3007d01f614482731a5a1b2c2568c5280f70bfc421406185e60c140a881cd02da05bc1728dbb18ad00e62988244802300443db806100721f6c3de403980221f0410380270efa005403f401180221eb403e87970ad600e4255807b01021a942164081840e1df43e0814b02b204642c682df0bc617143268772807300e407787bd00fa1e5c00887ad0f82081c32d83bf16ee2eb40a5815902320dbc3be86291a461bb201cc0110f5a00e4015807a807301f43cb82f3037605b40a587c10f7a00443d682070efa0dbc6f78110802301dc03e87970f82081c32b80110efa020c3de8081084600e2041c07d105a1e5a040c20700fa1e5c008877d0f82050c21182a1023216342e985cd051617146618baf0e760b62008c027002212f201cc039023101fe08c82a70ee501f63e1807d02220a5c03e811105de0c4c2b68127045a005203ec77305fa081c145893d0efa01f405887ac80fb081c17e828b127a1df4343871d078a076c02287bd08ba18143d9835d09c601e203dc45d0f6501de02d80770b7e16cc040811680ef020403b8695010e362c3844077810201fc03e808302b21d643a98077088216ec27a8b5a80ef020c03b807b012a359c045c46508ce02d2041c0810dd603b42f1860701061c8c01387471aba1d4a041c08100561174399407780ee02060438d99011600540b080d90136022c03f80810132020c16281011b1a0bf42ef85eb062e2e34089826f0d16068431f41138cde32ac31e410180fe02040e5869a810701fc0418bc51a0a30a417e814e8133036429c809b0116020c04080990d0a040417b8113181608940cb82b8822701f404082c502321a7c33081a104de077c11c8d02820301fc041811317922f14187818d058a04045dc41139a0a020c03e8b73185205741628bdb0203068408c40d98136022c041807d061a036408086850de21afc17f8b7304e6342c60b41018116026c06c807f00fa0204080869b0dae0be409482da8203022c04d80d900fe01f40408d8d0bc617145cd823d0225036603f86db0e1e1b0c1808ce50bca18d45cd8cac813701fc06c845f03e6026c0a986db0d86339467f810082a7022c06c845f03e6026c089818502b5044e03f808102ce1a1204dc1f301b2117c045807f02c2044c342867d1896026c0ce80ef02a5058604586890db601fc0408160822707cc03f8081022602646c685df037219ba089c1f30116044c112818f0bd606141398317057a0bdc32181d7032f0754115418f80fa02042e0823c8227022c0f5808b00fe0204089868902c21b6a089c0d9089e022c03f8081034e044c342818f061a1afc17f8bbe831f01fc0408bbd058a046433081a104de2edc0d98bba822701fc04082fd13822efa06cc08b032e022c0a78081038603640d2807d16d205745e781130db60684321818f061a1afc17f8c10831f0b1460741618d460ca40ef86648227020406c81c3034a01f45b4816116fe05740c7842f0dee044c18686c306023042089c1130d4603cc322418f811603640d2807d0102070c5b4816102ba2f3c0a9818585fa063a0a9c07f01021a2c34486850d3606842b2863f0a62044c34040d9811601fc04080d902a6061434486851b1a178c3038083010235dc3484185811603640a9808300fa02040c286db047a16fc62c85b3150a1b920c2c08b032e022c06c815300fe020416e85df0bd6178c3038184831f01fc04082dd0bc6171403e823c830b020c0408475063235dc382415380fe01f4040870f0d361bc409482dc81b3070c0d281f30aba063c045855f030a054c06c868905fa1a120c2c2ff06021b6a0a9c6c305fa1afa06cc08b032e061406c866505fa198206cc07d010207ec36d811904de054c0d08b6501b22d720fdc07f010224b410586a283e7022c0f5c69b0de201fc04081cb8d76082c33d414f80fa0204387869b0de2053c35d41c38116148c29b85f2834b022c11481a4834f022c0cb41a580fe02041c18bc307a62f040458473032f01fc03e80810df61d0c04c868b025236320c7c16104bd061603e8081058a2d9a045c08b0009059e34085310ac9056e36d86bf0de2234c330414f834a) (ReplayFast.packedGroup 6 0x1c2ab8031027e01bc0b686dd032a02d2018c0070aae149c032402f8076153c244402d80760004552808300ba041c01f82628053067c04c4007988a001c292852317f600040168a5900522aac1d0800d0962141c55784bf154e0ebc1d0800100622a4c06183e70e4900b62588029005a14242858acf097e2b041c9800d075e00bc018c04f0b2900be10d8001187214942ab85230aaa2a74018867f158e19b453a825b046e207c223402d8052142c532402980ba00a462383b0805300b40178029159100be33683cf00e100a602e802d14ce00045568029153e00c41d28079158500b602e83a500020164024802d00ce02fc0508a88805b00a4016805d074a14942938035181a012402c8381020e00bc01880b700f216042d88a8101a2149c3d8816502362a340c1817d15761214562402f8182034402983a50702041c2938a9907d601e40178a790f62059408d8a870b92026c2c08a970b6212140be8aa0805b012402c802900ba0e9403f806701022a64535802d00f102061c08031016e15f42c380791a3e29c203cc5250a4601e411a4067805200042928523154e2a4c10c803100f219fa01ac04900b200a402e83a5070200041e1840d07b601fc01a8aa7152608641ba403580fe086c01a8a9914d600b40334035806202dc2be8587006a29c411a84b10966140453b404980b201741c08029000201241e183cf07b62a6c554808114e5012602c802900ba0e941c081070002149429380b301a219b40248abf15362aa41b88031016e0cf42bd85810bea16c45c78acb07f6107c05a8471057605d40498a8e81670164014805d070201fc000807115362aa4539821704ca341c68f40718a4a155c293834500e1016629285570a4e016453183450cda0f3c038c07107ea2b7c0c4817280b302f40008a590052295c10b805d074a02cc083854f00b20344448841f016a08bc23882bb14aa1224062819b14b9016602e83a514c200a452b800114b20e04292852314a6347c2c485f900f2016205ec05d074a29841a080b30052295c0008a5907020f0c1ed8a53006a16242fc83f100b213f453440b7842a1c4a059c51507f210d2052c70b144d028600080c100fe059401e8a7a810308541eb803480ff000406080b714d900a601485250a462fec2b9805c80fb12dc022407989622fea038c5250a4e0d141e783708053013c00085250aae149c2aa81f1005235441b883db0151019665c812480bf033416740018002001c62240018a46017c00082b3188a149423084bc8003311402f80010a4a145c2ab854f0a46149c2aa8107019a019413d8d9f097a1e9c1bd831d183e0044079816308fa0c1c1ff8651017a04ec57a40658a4a148c0f8819280bf041c02f85a10c022b8c02f8c450a4a148c25e85b5165d017e0008c450aae148c293827b00ba017c03282cf02762ae2032c461027201c202fc05d000209ec083852700be02cc0d5800480bf017402d800104f6041c62285570a9e148c3148109059e004452d81ad066e2a2c6a381231505001e29285170a462ccc25e40018002001c2aa85570c7233ec2a7852719f20014245805c800f33ec29182cb0a4a07c454a811d03820c440df82ff1561000667c8c450a4a148c0568d491a3617fc11784bd0962148c293838106f6307c1698be514de2a2c55b8ab507ce001c00081fd15662a0c2fb81150b0e1ec40328c9480bb148c29284bc807f153c1d984dc8077149c002403789e620ea019c44d1481004e2238a78801b01f40068037000a020446480130a461c6435388290929003601b8081002600340198cb1131900ce02f80130a4600dc38c8005001a1bd403f845b10522612006c0370102003401d8959000a004c01980148077001401d8036801b00fc03c81db000a00dc040805d0026078c0ef800d16aa00cc43e4079807e339c65985eb00fe001413a82bd0ba201e203fc0370102275c002803b80ba087c0068dc909220da41ab80f6806f017c01d898900fe011c01b800d13be116c4c24037807601fc02388b91212264c01b89470e0617342fd802b10d500de01d807f006e011a03fc149007700ec467892113ba029403f85cf196600142f585d100f232ac17b84930c9d01fe01d88cf014201fc00640a58076277422d89ca814300ec4ee80a10922001422d87d3139500ee01d80a1007e0bfc02e8275195218642f58cb309b200345aa81db094100ee10f803a814302044f4891b13ae0284006805f131a001401582ff010221f446485d10512079412080788143020400289df014902461398be08103134401f405d844e0174276849500fb3664009405d80be15642a8821f001a1bcc02e886b131e01f4040894680fb087c00684ed00be01744c2845d0346011a02ec5590026087c00684ed0aa21bcc02e845b08ba01f443c80e910ed01f601f85590026087c006805d08b601f427685510de6017c0ef80a101d600ec66380d480bb01f42ac8551043e0034379801309da271c43a82730c3200ec01f821109a201744e24081854e00fa03ec559043e00342a886f3110601f40ef803e80fb02042ac821f001a1544379888304e627b4048895d02b201f2040c559043e00342a886f3110600ec01f81df02e20202050c8790e7a26240f680a081472bf40d88b9281430054377408193da233c4ae82a71105017e3018012806f)))) (q (q (ReplayFast.packedGroup 6 0xbfc20d8ad1000e1c5c6208c3b168607740f3826d194604b402b407b8c06266422d89aa8093180c1518cbb0fd20c4409a8505054635241028049148a20fc17f808e8093134403d80968007000c1ae80e90092043c095413593661344404412b91de13443f0410f89b2131c3f1404997f638342948049085e03bc3018567021e04ac2e68ca2825713443018c5910860924404410f93660e6c5224049885e03bc30184d9098e0122074c00306ba2fec7068539005e1fd426c8938805f134426387f28007000c3018e0d085e14a429c80ef01d200bc07187f481d300bc07180498fc6202c4248ca305fe001a006cc65020e153400880e91672003461783f706863424643842f021e162c21980e7091201242a88bed16aa00ac09340e998ca041c2a6801101ca03a459a83f706863424643810f0b1610cc4be8450821f306c217847f09062894020874c80ff00dc03f406b870201aa006c3930019042e1ce800c81d30e3c00640e587460032071c4e300190386301810e80c306b403040d183fe0e4200ec01d013d031e6cf8027022200ac052c45d01e901fe05280a10042040407a80bd020a01fc26c845d002604442768035000902960108101014202f40828427014902f604882fd0a2204ca052c17708b6044465d800d13be031a040c86703be1ffa03ac28b051202d2038c0c508ba0302027ccb30bbe013a010c021005601d400684e300e101d603a80131ac2008203ac081014a01d407480d104e60c5c2f48c5904fa01142f58cb30042038426b800d10a210bc02080ef0e5e038a052c07501d2020417b82fd05fe02f412a80e2804301d4074812b01a2008407180a5017a0014072826f00e10396040807501d20bfc18b84d30bd5008609580d101ca01d4074808108ba042c01080bd05fa01d407485ed16de01c2095c0e5014a17b4040807501d202f417e80b108ba042a052c2970009016e02d80a48027016c009401180b60042011c05b004504a602d81c6808b016c022412780b6111a092c05b080d048e02d879c8243016c3d4411f80b62c1208dc05b15a9046602d894e822f016c4fb411580b6249a089c05b1111044602d88da8217016c505410980b6266a082c05b1181040602d88b681ef016c45840f580b6238a074c05b1375039602d8a2681c7016c4a040e180b61d5206fc05b1221037602d892e81b3016c42640d580b6224a069c05b10e5034602d88a4819b016c45340cb80b61a5a064c05b1379031602d8a0c8187016c4c140c180b628aa05ec05b130102ee02d8962816f016c43440b580b6241a059c05b12d902a602d86e68143016c47e409b80b6218204cc05b1001024e02d8826811b016c42c408380b61f42040c05b14a101fe02d87e680fb016c406407980b61fda03bc05b106101d602d80750f56004a03ac05b00ea15ac179884b1ada282c22e84e3144e3584006407580b628ec002845b13be282a038c05b109501be02d86b9114900de02d83e111f900ce01b803280cf002c056406585de2f64693405981c609e2025c26d05f5006e63580650dda01bc02c86030096006c36681f907f2105c033406f80b20194301804b0dda006c3668d81082e1044033c751059d019602c86cd0ce619e4235813480b3180c25e404b98d6012c06984bc809731ac06981bd0ba2016c3d3801308ba1eba009c05911e6004c4da8a4b00be25ec18580b10095017e14b805c8097227c00989b511e60bf4145893d1081004e009804b00bd004e025889f0626004c0dd8a4b127623cc1448a47017625ec0ac8b5710820234109404b809601ca02fc05f002a25ea02fc89f11e60194523404b837615ac02f80610e92122c0644013936a012c4da889f11e6291c009897b00cb0a9c420405f92f6292c52382f3037623cc076893b00971d242318d81077e017c025824680bf1d4420b80c880b30c24503845d00b2287202ec073002901665188a4b085e10b460d80ef11e601642e68ced12f60bbc0ac8d67027a0ff41e08345052a166407082e919360f2a02cc8f319860a5c5d6846312f6052c33c886f1369014627a831715b217ac2f7850f03ee15dc121404f81be339a000c00103a10126000869c8083000438c403f8002156a01ec0010a4100ee000853f15b6148201ac00103dd000e001800c8063135c006402f899e0032016c3f300ed004e18180150b5215ac376851305de0a3c6d185c711f6047c07a815501ca194a003c5cd196631642f587570ac5000e26784df00890006292852317f60004612805c8003001c2aa8557005a000c29281f10082354400080a90bfa145421c8007005a15542ab80030a4a07c40208d5103921f2c09f8001015217f406582d7029a01d402e85150a320abc15f802e8007004c001802d000e000429285570a46149c2aa803b007a2ab454f8035042e20c43f3844701e6094c00881cf00a205041608031101900f601e80128077004c02e8007075200f40008aad0a162b3201acaa30a2e14542918ac3098a01f2009c0070aae149c01a813b0aaa00042ab803b04b6000c2928523002500ee01a8cb9000d00d602e8003005a001c00085250a2a148c09c813f14f229ec10b8841093e0e9c53f4003805a001c00181410a46017a018c001157a2ab418a8a90805f001c037802d027200042ab854f0a460aa408381d88007000c0178403005a) (ReplayFast.packedGroup 5 0x2b9c008800b061a0b440908dd307c50056005801f13be00ac2e880091982006c00a401f803e00a42ac887e803f002c0148559003e039c0124029885a0d8c00580290ba23302014c00b0262029c0c8802b1b95008e00583910156005e2e88603010a002e00b81030016005c1b48430802f10bc07d800b085a0d5c08386ce8017002c0118603005200bc357868d0dfe1d2c00b86710cbe2e94371402f805210bc011842d0f76013430180ef001600bc6cc867503ea0d1c24d801504fe05ac27f803303a62fac5fc8035041a1f8201ac16b023a1a3c06b81a106f20202017c53f020e183401e803b06861582014c02f020e136401884c701a200a2017c1c50047019c2168107085e03ec009802302ae010404f4023885e1ba4077834b001600840098023024e189a00dc0a7035e05446e6400d801a00d40898083005e02b400d803f873e038a00dc00d05de00bc06680d30246020c022871d028a0bdc00d809a806b0034041802f04fe00d4165815905de019401f829504022fd201fc2e9039e2fd201ac28f001a00bc069808304ea033401082ef00a20bdc576402f80ba07e400680cb00ba15ac030826301c6020a00dc28f05c6080c0b4400982b2115c02e802f006a0bbc01f800d08a606a4240816f00120bbc0c58c9b06ed00360ac80730036005c177800d02de0aec017c46508a50036039801b002e0254045845280130bbc3164007821209d4049400381ea03540ef80768003000c003800d020e000429a8e0d0012158450b803c801b00042e8808880130d3c1a98418800f0134217400180020d7c1b484bc800300bc1ae83630012001c024800d0c220fe420e800309222d4466e8000801b001c167800c80930e1c0014009800600bc1ab810700120b2c2b08542801300bc1ae83630496319c1ab8007020e003407c8009024630540728b28805f004c0038003020e00c41a783a5005e004c0578030805f15bc0bf80e10159001e01784bd0006041c0684003800e000c024835d000e2fea024c069005f0d7436a40078006001c01884d9098e00a665d882508b620da003c007000600a465d835d0a0a0124268802f1976180c3dd88091a9220d4421815f160613dc0d08bd3015e14aa024ca0508b628b2014c0030051001e00180070053038c20c83630219001e0018c6907560d7402484d9098e212426384d90c060a8c65d87e90622041c00384f90a1213ec40582ff072e07a431886350bb617c402b807b063600a431d8087172500a602980bf025e01ac2bd802902ed01ee60c8281187d015e5a082811655001e263860305461fa41888505000e05dc22d88d6800f14c4263828900f6)) (q (ReplayFast.packedGroup 4 0x30402380dd0a62000c17a802100b603b40ce80fc8007035400180ea8023005c03a80190242004400f8023013624f403c402380ea048400f8023019a046c2bc40238052008c1398275171a0094010806f0146036c03680590071009632c84f70c5e18c401c8cb30bb6328c2d28b92803f03240698133004100460908019002e004406f80c9001214c4027862f003d00460908019002e004422e80b10229004617a80cf000a1174062802501de03cc0788011036a2514170814b0bb217ac3178ce900722e4c02581e904ee13e402a40258a620bd41178ced08921734659819d18b2175c66185eb01da1cd40314019802e02cc08c80b5015201d409080c308b2117405d8025016e00a4135826d04ee00640ed840116a611dc20d8179005900a630c8020804b24f404c4017802e017c08040238a6217a462c801f9b36008200dc07708ba024a00bc10501ee031c0508037011a14c404840078212177c2f580071a010056268809880170294088400988ba0422000c0170002008c25e4001885e277c21680170ba20054011800b094a002400d80011ba60b3c59b80e51865006e00b80230016101409281f905a20c34090810b1855005600b80230036002c08380b9024a10642e880150022010c16780fe8037174400b800b0e36005c01180150ba2) (q (ReplayFast.packedGroup 3 0xc0388021000e004c00280310b5a027a003c009001600340018007022e047c02882750035001e004800b001a000c22e81110176044c003886f029613bc2cc83dd08ad002e0058009808e000c004400b8006002c02f800f05fa2dbc00d400f8166117405d400b8016000e008805f0006008400a80c705ea13c4013809d0516004c002800f0332005c0ed801d17e5005e5c3861d00610056010801100be048c00a8017019a034c094806f03c2001407185ad0089005e01082a700fd005603e80d9010613d405e401180be004400b804500be005200bc099007e02b2008c0270026017c26c80988007017c00b80190022) (ReplayFast.packedGroup 0 0x40028d990002000c37480048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19226 : (runProg 6 (evenMask 217) (s19226,get4 s19226 0) p19226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h84 h87 h90 h107 h108 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5113 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5736,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z7613,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3756⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5256,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6142,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2490,Z4195⟩,⟨⟨Z481,Z5421,Z481,Z481⟩,⟨Z1566,Z6784,Z1566,Z1566⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),Z4450⟩,⟨⟨(R u7 Z719 7),(R Z5582 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z7130 u28 28),Z1818,Z1818⟩,Z3355,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5141 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5779 u117 117),Z1046,Z1046⟩,⟨(R Z2081 u120 120),(R Z7714 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3861⟩,⟨⟨(R u7 Z317 7),(R Z5302 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6390,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),(R Z4260 u90 90)⟩,⟨⟨Z550,(R Z5453 u127 127),Z550,Z550⟩,⟨Z1635,(R Z6814 u108 108),Z1635,Z1635⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),Z4546⟩,⟨⟨Z777,Z5612,Z777,Z777⟩,⟨(R u52 Z1837 52),(R Z7252 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3428,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5181 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5853 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2254,(R Z7793 u108 108),Z2254,Z2254⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z340 7),(R Z5350 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1426,Z6634,Z1426,Z1426⟩,(R Z2660 u116 116),Z4316⟩,⟨⟨Z589,(R Z5504 u117 117),Z589,Z589⟩,⟨(R u1 Z1672 1),Z6853,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3071,Z4668⟩,⟨⟨Z809,Z5656,Z809,Z809⟩,⟨(R Z1920 u117 117),Z7338,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3528,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5220,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z6002,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2423 u43 43) u45 45),(R Z4135 u84 84)⟩,⟨⟨(R u1 Z392 1),(R (R Z5378 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,Z6725,Z1476,Z1476⟩,(R u56 (R u52 Z2684 52) 56),Z4396⟩,⟨⟨(R u78 Z683 78),Z5535,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1754,Z6959,Z1754,Z1754⟩,(R (R Z3232 u61 61) u64 64),(R Z4754 u84 84)⟩,⟨⟨Z877,(R Z5694 u117 117),Z877,Z877⟩,⟨(R Z1975 u110 110),(R Z7470 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3593,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5121 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z5745,Z971,Z971⟩,⟨(R u56 Z2044 56),(R Z7643 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3803⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5266,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),Z6306,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2503 u108 108) u110 110),Z4203⟩,⟨⟨Z514,Z5431,Z514,Z514⟩,⟨Z1591,Z6794,Z1591,Z1591⟩,(R u56 (R u52 Z2885 52) 56),Z4463⟩,⟨⟨(R u71 Z733 71),Z5591,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z7154 u108 108),Z1823,Z1823⟩,Z3375,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5150 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u46 Z2149 46),(R Z7735 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3875⟩,⟨⟨(R u71 Z322 71),(R Z5315 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z6510,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2608 u116 116),(R Z4274 u90 90)⟩,⟨⟨Z557,Z5466,Z557,Z557⟩,⟨Z1644,(R Z6829 u28 28),Z1644,Z1644⟩,Z3018,Z4568⟩,⟨⟨Z783,Z5632,Z783,Z783⟩,⟨Z1851,(R Z7268 u108 108),Z1851,Z1851⟩,Z3449,Z4853⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5186 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z5859 u117 117) u127 127),Z1113,Z1113⟩,⟨Z2259,(R Z7819 u108 108),Z2259,Z2259⟩,Z4004⟩,⟨⟨(R u7 Z344 7),(R Z5358 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6658 u108 108),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u52 Z2668 52),Z4332⟩,⟨⟨(R Z597 u108 108),Z5511,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1704 65),Z6863,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z3120 u108 108),Z4688⟩,⟨⟨(R u65 Z843 65),Z5661,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7364,Z1931,Z1931⟩,Z3548,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z165,Z5233,Z165,Z165⟩,⟨(R u7 Z1149 7),Z6026,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2432 107),(R Z4144 u84 84)⟩,⟨⟨(R u65 Z418 65),(R (R Z5399 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R Z6744 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z4414⟩,⟨⟨(R u78 Z692 78),Z5546,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1758,Z6979,Z1758,Z1758⟩,(R u126 Z3303 126),(R Z4758 u84 84)⟩,⟨⟨Z887,(R Z5701 u127 127),Z887,Z887⟩,⟨(R u7 Z1986 7),Z7513,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3614,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5128 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z977 52),Z5769,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2061,Z7657,Z2061,Z2061⟩,Z3823⟩,⟨⟨(R Z269 u14 14),(R Z5273 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1276 121),(R Z6334 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2535 121),(R Z4239 u117 117)⟩,⟨⟨(R u107 Z526 107),Z5441,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6800,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u57 Z2941 57),Z4470⟩,⟨⟨(R u71 Z742 71),Z5596,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z7193,Z1827,Z1827⟩,Z3384,Z4820⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5155 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5841,Z1077,Z1077⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z7751 u28 28),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3883⟩,⟨⟨(R u71 Z329 71),(R Z5325 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1374,(R Z6534 u28 28),Z1374,Z1374⟩,Z2613,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z573,(R Z5472 u127 127),Z573,Z573⟩,⟨Z1651,(R Z6839 u28 28),Z1651,Z1651⟩,(R u57 Z3031 57),Z4582⟩,⟨⟨(R u78 Z795 78),(R Z5637 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7283 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3472,(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5195 u90 90),Z88,Z88⟩,⟨Z1123,(R (R Z5871 u117 117) u127 127),Z1123,Z1123⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7843 u108 108),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z4030⟩,⟨⟨(R u71 Z364 71),(R Z5363 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1445 u84 84),Z6714,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u56 (R u52 Z2673 52) 56),Z4363⟩,⟨⟨(R u78 Z628 78),Z5521,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1741,(R Z6870 u108 108),Z1741,Z1741⟩,(R u126 Z3201 126),(R Z4714 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5670,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1953,Z7437,Z1953,Z1953⟩,Z3566,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5241,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u56 Z1195 56),Z6074,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2454,(R Z4168 u84 84)⟩,⟨⟨Z450,(R (R Z5404 u90 90) u117 117),Z450,Z450⟩,⟨(R u126 Z1541 126),Z6755,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2818 126),(R Z4419 u127 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5566,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1763,(R Z7000 u28 28),Z1763,Z1763⟩,Z3322,(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5711,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z7535 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3619,(R Z5095 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5134 u84 84) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z986 52),Z5774,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2077 u120 120),(R Z7701 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3854⟩,⟨⟨(R u78 Z290 78),Z5293,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1282 u90 90),Z6374,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2548 121),(R Z4250 u127 127)⟩,⟨⟨Z540,Z5448,Z540,Z540⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6808 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2953 121),Z4506⟩,⟨⟨(R u71 Z749 71),Z5603,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z7223 u108 108),Z1833,Z1833⟩,Z3422,Z4838⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5174 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1097 u30 30),(R Z5846 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z7778 u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3907⟩,⟨⟨(R u7 Z336 7),(R Z5340 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R (R Z6554 u28 28) u108 108),Z1389,Z1389⟩,Z2632,(R Z4308 u90 90)⟩,⟨⟨Z580,Z5494,Z580,Z580⟩,⟨Z1656,(R (R Z6844 u28 28) u108 108),Z1656,Z1656⟩,(R u121 Z3048 121),Z4652⟩,⟨⟨(R u78 Z799 78),Z5645,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1893 u45 45),Z7301,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3503,Z4889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,Z5986,Z1127,Z1127⟩,(R u62 (R u46 Z2360 46) 62),Z4042⟩,⟨⟨(R u71 Z368 71),(R (R Z5369 u90 90) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6719,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u56 (R u52 Z2679 52) 56),Z4370⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z5527,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨Z1749,Z6926,Z1749,Z1749⟩,(R u126 Z3208 126),(R Z4731 u127 127)⟩,⟨⟨Z859,(R Z5689 u117 117),Z859,Z859⟩,⟨Z1962,(R (R Z7449 u28 28) u108 108),Z1962,Z1962⟩,Z3574,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5251,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1203,Z6114,Z1203,Z1203⟩,(R u46 Z2465 46),(R Z4184 u84 84)⟩,⟨⟨Z470,(R Z5410 u90 90),Z470,Z470⟩,⟨Z1554,(R Z6775 u108 108),Z1554,Z1554⟩,(R u56 Z2833 56),Z4432⟩,⟨⟨(R u7 Z710 7),(R Z5571 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u43 43),Z7044,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3341,Z4772⟩,⟨⟨Z926,(R Z5716 u127 127),Z926,Z926⟩,⟨(R u71 Z2012 71),Z7587,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3645,(R Z5103 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5115 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5737 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),(R Z7614 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3778⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5257 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z6194 u28 28),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,Z2500,Z4198⟩,⟨⟨(R u78 Z484 78),Z5424,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1580,Z6786,Z1580,Z1580⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z4454 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5586 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z7133 u28 28) u108 108),Z1819,Z1819⟩,Z3357,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5142 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,Z5781,Z1054,Z1054⟩,⟨(R Z2082 u120 120),Z7715,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3864⟩,⟨⟨(R u71 Z318 71),Z5305,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z6434 u108 108),Z1341,Z1341⟩,Z2596,(R Z4263 u90 90)⟩,⟨⟨Z551,Z5454,Z551,Z551⟩,⟨Z1637,Z6818,Z1637,Z1637⟩,(R u126 (R u121 Z2992 121) 126),Z4547⟩,⟨⟨(R Z779 u14 14),(R Z5613 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u52 Z1838 52),(R (R Z7253 u28 28) u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3443,Z4847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5182 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,Z5855,Z1104,Z1104⟩,⟨Z2255,Z7798,Z2255,Z2255⟩,Z3995⟩,⟨⟨(R u7 Z341 7),(R Z5352 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,(R Z6638 u108 108),Z1427,Z1427⟩,(R Z2661 u116 116),Z4319⟩,⟨⟨(R Z594 u108 108),(R (R Z5505 u117 117) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1689 65),Z6855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z3079 52),(R Z4671 u127 127)⟩,⟨⟨(R u1 Z814 1),Z5657,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7340,Z1924,Z1924⟩,Z3530,(R Z4903 u127 127)⟩⟩,⟨⟨⟨Z162,Z5225,Z162,Z162⟩,⟨(R u7 Z1141 7),Z6006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u109 (R u107 Z2428 107) 109),(R Z4138 u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5380 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R Z6727 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u56 (R u52 Z2685 52) 56),Z4400⟩,⟨⟨(R u78 Z684 78),Z5540,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1755,Z6964,Z1755,Z1755⟩,(R (R Z3233 u61 61) u64 64),(R Z4755 u84 84)⟩,⟨⟨Z879,Z5696,Z879,Z879⟩,⟨(R Z1976 u110 110),Z7490,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3594,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5122 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5748 u117 117),Z973,Z973⟩,⟨(R u56 Z2047 56),(R Z7646 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3805⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5270,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z6310 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2506 u108 108) u110 110),Z4227⟩,⟨⟨(R Z515 u43 43),Z5433,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1600 u87 87),Z6795,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u56 (R u52 Z2897 52) 56),Z4464⟩,⟨⟨(R u71 Z736 71),Z5592,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u52 Z1824 52),Z7155,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z3376,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5151 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R Z5788 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2151,(R (R Z7737 u28 28) u108 108),Z2151,Z2151⟩,Z3880⟩,⟨⟨(R u71 Z324 71),(R Z5317 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z6514,Z1369,Z1369⟩,(R Z2610 u116 116),(R Z4286 u90 90)⟩,⟨⟨Z559,Z5467,Z559,Z559⟩,⟨Z1646,Z6830,Z1646,Z1646⟩,(R u57 Z3019 57),Z4570⟩,⟨⟨(R u78 Z785 78),Z5633,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1857,Z7273,Z1857,Z1857⟩,Z3469,Z4854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5188 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5862 u127 127),Z1114,Z1114⟩,⟨Z2260,(R Z7823 u108 108),Z2260,Z2260⟩,Z4010⟩,⟨⟨(R u71 Z361 71),(R (R Z5359 u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6670,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u52 Z2669 52),Z4342⟩,⟨⟨Z599,Z5514,Z599,Z599⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,(R (R Z3121 u108 108) u116 116),(R Z4692 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5662 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z7404,Z1937,Z1937⟩,Z3550,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z166,Z5235,Z166,Z166⟩,⟨Z1182,Z6046,Z1182,Z1182⟩,(R u107 Z2434 107),(R Z4150 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5401 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),Z6750,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2744 u54 54) u61 61),Z4415⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5547 u117 117),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1760,Z6985,Z1760,Z1760⟩,(R u126 Z3306 126),(R Z4761 u84 84)⟩,⟨⟨Z897,(R Z5703 u117 117),Z897,Z897⟩,⟨(R u7 Z1990 7),Z7521,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3615,(R Z5090 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5131 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z980 52),(R Z5770 u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2067,(R Z7669 u108 108),Z2067,Z2067⟩,Z3829⟩,⟨⟨Z270,Z5275,Z270,Z270⟩,⟨(R u121 Z1277 121),Z6358,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),Z4246⟩,⟨⟨(R u107 Z529 107),Z5443,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1606,(R Z6802 u108 108),Z1606,Z1606⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4490⟩,⟨⟨(R u71 Z745 71),(R Z5597 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1828 52),Z7195,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3385,Z4824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5156 u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5842 u127 127),Z1079,Z1079⟩,⟨(R u107 Z2233 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3884⟩,⟨⟨(R u71 Z331 71),(R Z5330 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z6538 u28 28),Z1375,Z1375⟩,(R u52 Z2619 52),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z574,Z5488,Z574,Z574⟩,⟨Z1652,(R Z6840 u28 28),Z1652,Z1652⟩,(R u57 Z3033 57),Z4583⟩,⟨⟨(R u78 Z796 78),Z5638,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7286,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3489,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5196 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,Z5954,Z1124,Z1124⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z4034 u117 117)⟩,⟨⟨(R u71 Z365 71),(R Z5366 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6716,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u52 Z2675 52),Z4364⟩,⟨⟨(R u109 (R u78 Z629 78) 109),Z5522,(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1743,(R Z6874 u108 108),Z1743,Z1743⟩,(R u126 Z3203 126),(R Z4715 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5671 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z7443,Z1954,Z1954⟩,Z3568,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨Z189,Z5245,Z189,Z189⟩,⟨(R u56 Z1197 56),Z6078,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u46 Z2456 46),(R Z4170 u84 84)⟩,⟨⟨Z456,(R Z5406 u90 90),Z456,Z456⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6757,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u56 Z2826 56),(R Z4420 u127 127)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5567,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1771,Z7003,Z1771,Z1771⟩,Z3326,(R Z4766 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5712,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z7548 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3620,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5136 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z989 52),(R Z5775 u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2078,Z7705,Z2078,Z2078⟩,Z3858⟩,⟨⟨(R u78 Z291 78),Z5296,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6378,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2556 u117 117),(R Z4251 u127 127)⟩,⟨⟨Z546,Z5449,Z546,Z546⟩,⟨(R (R Z1631 u28 28) u64 64),Z6809,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2955 121),(R Z4510 u127 127)⟩,⟨⟨(R u71 Z751 71),Z5606,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1834 52),(R Z7244 u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3424,Z4842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5176 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5848 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z7781,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z337 7),(R Z5342 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,Z6574,Z1391,Z1391⟩,Z2652,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z583,Z5497,Z583,Z583⟩,⟨Z1658,(R Z6847 u28 28),Z1658,Z1658⟩,(R u121 (R u107 Z3058 107) 121),Z4654⟩,⟨⟨(R u78 Z800 78),(R Z5648 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u109 Z1899 109),Z7332,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3505,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5207 u90 90) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R Z5990 u28 28),Z1128,Z1128⟩,(R u62 (R u46 Z2362 46) 62),Z4044⟩,⟨⟨(R u71 Z369 71),(R Z5371 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6720,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u52 Z2680 52),Z4371⟩,⟨⟨(R u78 Z679 78),Z5530,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1750,Z6931,Z1750,Z1750⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z4751 u84 84)⟩,⟨⟨Z864,Z5691,Z864,Z864⟩,⟨Z1963,Z7455,Z1963,Z1963⟩,Z3575,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨Z194,Z5252,Z194,Z194⟩,⟨Z1222,Z6126,Z1222,Z1222⟩,Z2472,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u78 Z473 78),(R (R Z5413 u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1555,Z6779,Z1555,Z1555⟩,(R u56 Z2834 56),Z4443⟩,⟨⟨(R u7 Z713 7),Z5575,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1799 107),Z7075,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z3351,Z4778⟩,⟨⟨Z938,Z5732,Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R Z7593 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3647,(R Z5105 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5117 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5738,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2030,Z7615,Z2030,Z2030⟩,Z3780⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5258,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6206,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R (R Z2501 u108 108) u110 110),Z4199⟩,⟨⟨(R Z490 u90 90),Z5425,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1582,(R Z6789 u108 108),Z1582,Z1582⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4455 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5587,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z7141 u108 108),Z1820,Z1820⟩,Z3372,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5143 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),(R Z5782 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2136,(R Z7723 u108 108),Z2136,Z2136⟩,Z3866⟩,⟨⟨(R u71 Z319 71),(R Z5308 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z6494 u28 28),Z1358,Z1358⟩,Z2605,(R Z4266 u90 90)⟩,⟨⟨Z553,Z5457,Z553,Z553⟩,⟨Z1642,(R Z6825 u108 108),Z1642,Z1642⟩,(R u126 (R u121 Z2996 121) 126),Z4562⟩,⟨⟨(R Z780 u14 14),Z5615,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1845,Z7258,Z1845,Z1845⟩,Z3445,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5183 u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5856 u127 127),Z1105,Z1105⟩,⟨Z2256,(R Z7799 u108 108),Z2256,Z2256⟩,Z3999⟩,⟨⟨(R u7 Z342 7),(R Z5356 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1430,Z6642,Z1430,Z1430⟩,(R Z2663 u116 116),Z4322⟩,⟨⟨(R Z595 u108 108),(R Z5508 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4686⟩,⟨⟨(R u1 Z823 1),Z5658,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u46 Z1926 46),(R Z7356 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3531,(R Z5058 u84 84)⟩⟩,⟨⟨⟨Z163,Z5228,Z163,Z163⟩,⟨(R u7 Z1143 7),Z6010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u109 Z2429 109),(R Z4139 u84 84)⟩,⟨⟨(R u1 Z404 1),(R (R Z5381 u90 90) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1496 u125 125),(R Z6738 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2740 u54 54) u61 61),(R Z4407 u117 117)⟩,⟨⟨(R u78 Z689 78),Z5544,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1756,Z6971,Z1756,Z1756⟩,(R (R Z3234 u61 61) u64 64),(R Z4756 u84 84)⟩,⟨⟨Z882,(R Z5697 u127 127),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z7491 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3596,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5125 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z974 52),(R Z5752 u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2057,(R (R Z7648 u28 28) u108 108),Z2057,Z2057⟩,Z3806⟩,⟨⟨Z247,Z5271,Z247,Z247⟩,⟨(R u57 Z1248 57),Z6322,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2507,Z4232⟩,⟨⟨(R Z519 u43 43),Z5436,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6796 u28 28),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4466 u127 127)⟩,⟨⟨(R u71 Z739 71),Z5593,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z7181,Z1825,Z1825⟩,Z3378,Z4801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5152 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5838,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z7749 u28 28),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3881⟩,⟨⟨(R u71 Z326 71),(R Z5320 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z6518 u108 108),Z1370,Z1370⟩,Z2611,(R Z4290 u90 90)⟩,⟨⟨Z561,(R Z5469 u117 117),Z561,Z561⟩,⟨Z1649,Z6832,Z1649,Z1649⟩,(R u57 Z3022 57),(R Z4574 u117 117)⟩,⟨⟨(R u78 Z787 78),(R Z5634 u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7274 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3470,Z4857⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5192 u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z5864 u117 117),Z1115,Z1115⟩,⟨Z2261,Z7824,Z2261,Z2261⟩,Z4022⟩,⟨⟨(R u71 Z362 71),(R Z5361 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1443 u90 90),(R Z6674 u108 108),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u56 (R u52 Z2671 52) 56),Z4344⟩,⟨⟨(R Z620 u14 14),Z5515,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1713,(R Z6865 u108 108),Z1713,Z1713⟩,(R (R Z3123 u108 108) u116 116),Z4702⟩,⟨⟨(R u65 Z847 65),Z5665,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u46 Z1939 46),Z7416,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3563,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z182,Z5237,Z182,Z182⟩,⟨(R u56 Z1191 56),Z6058,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u109 (R u107 Z2438 107) 109),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z5402 u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),Z6751,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2815 126),Z4416⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5549,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1761,(R Z6992 u28 28),Z1761,Z1761⟩,(R (R Z3315 u120 120) u127 127),(R Z4762 u84 84)⟩,⟨⟨Z909,(R (R Z5704 u117 117) u127 127),Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z7527 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3616,(R Z5091 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5132 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z5772,Z982,Z982⟩,⟨Z2069,(R (R Z7693 u28 28) u108 108),Z2069,Z2069⟩,Z3830⟩,⟨⟨(R u78 Z287 78),(R Z5276 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 Z1279 121),(R Z6362 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2542 121),Z4247⟩,⟨⟨(R u107 Z535 107),Z5444,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,Z6806,Z1614,Z1614⟩,(R u121 Z2949 121),Z4492⟩,⟨⟨(R u71 Z746 71),Z5598,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z7198 u108 108),Z1831,Z1831⟩,Z3386,Z4826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5172 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5843 u117 117),Z1082,Z1082⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R Z7765 u28 28) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3886⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5333 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1381,(R Z6542 u28 28),Z1381,Z1381⟩,(R u52 Z2620 52),(R Z4306 u90 90)⟩,⟨⟨Z575,Z5492,Z575,Z575⟩,⟨Z1654,(R Z6841 u28 28),Z1654,Z1654⟩,(R u121 Z3046 121),Z4584⟩,⟨⟨(R u78 Z797 78),Z5641,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7287 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3498,Z4883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5198 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,Z5970,Z1125,Z1125⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4036 u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z5367 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z6717,Z1447,Z1447⟩,(R u56 (R u52 Z2677 52) 56),(R Z4366 u127 127)⟩,⟨⟨(R u78 Z631 78),Z5525,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,Z6877,Z1744,Z1744⟩,(R u126 Z3204 126),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5687,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R Z7444 u28 28),Z1956,Z1956⟩,Z3570,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5247,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1200 56),Z6082,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u46 Z2458 46),(R Z4182 u84 84)⟩,⟨⟨(R Z462 u14 14),(R (R Z5407 u90 90) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6760 u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u56 Z2827 56),Z4424⟩,⟨⟨Z705,(R Z5568 u117 117),Z705,Z705⟩,⟨(R Z1787 u43 43),(R Z7018 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3333,(R (R Z4767 u84 84) u127 127)⟩,⟨⟨(R Z915 u90 90),(R Z5713 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2007 71),(R Z7578 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3642,(R Z5097 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5137 u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5777,Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R Z7708 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3859⟩,⟨⟨(R u78 Z293 78),(R Z5297 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6382,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2560,(R Z4254 u90 90)⟩,⟨⟨Z547,(R Z5450 u117 117),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6811,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),Z4530⟩,⟨⟨Z758,Z5610,Z758,Z758⟩,⟨(R u52 Z1835 52),(R Z7248 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z3425,Z4843⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5177 u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5849 u117 117) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7790,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u7 Z338 7),(R Z5345 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R Z6586 u108 108),Z1392,Z1392⟩,Z2655,Z4314⟩,⟨⟨Z584,(R Z5498 u127 127),Z584,Z584⟩,⟨Z1659,Z6849,Z1659,Z1659⟩,(R u121 Z3059 121),Z4666⟩,⟨⟨Z803,(R Z5652 u127 127),Z803,Z803⟩,⟨(R u109 Z1902 109),(R Z7333 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3519,Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5210,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5994,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u46 Z2365 46) 62),(R Z4122 u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z5375 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6721 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u52 Z2681 52),Z4372⟩,⟨⟨(R u78 Z680 78),(R Z5531 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1752,Z6934,Z1752,Z1752⟩,Z3230,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z873,(R Z5692 u127 127),Z873,Z873⟩,⟨Z1966,(R Z7457 u108 108),Z1966,Z1966⟩,Z3589,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5253,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6130 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2488,(R Z4191 u90 90)⟩,⟨⟨(R u78 Z477 78),(R (R Z5417 u90 90) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1557,Z6780,Z1557,Z1557⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4444⟩,⟨⟨(R u7 Z714 7),(R Z5576 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1805 107),(R Z7097 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3352,Z4782⟩,⟨⟨Z940,Z5733,Z940,Z940⟩,⟨(R u71 Z2018 71),Z7598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3670,(R Z5108 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5120 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u87 87),Z5741,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u56 Z2042 56),Z7626,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3801⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5261,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z6294,Z1235,Z1235⟩,(R (R Z2502 u108 108) u110 110),Z4202⟩,⟨⟨Z493,Z5429,Z493,Z493⟩,⟨Z1585,Z6793,Z1585,Z1585⟩,(R u56 (R u52 Z2884 52) 56),Z4462⟩,⟨⟨(R u7 Z723 7),Z5588,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z7153,Z1822,Z1822⟩,Z3373,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5146 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5784 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z2141 46),(R Z7727 u108 108),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3868⟩,⟨⟨(R u71 Z320 71),(R Z5312 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z6506,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2607 u116 116),(R Z4268 u90 90)⟩,⟨⟨Z555,Z5462,Z555,Z555⟩,⟨Z1643,Z6828,Z1643,Z1643⟩,(R u126 (R u121 Z2997 121) 126),Z4566⟩,⟨⟨(R Z782 u14 14),(R Z5616 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1848,(R Z7261 u108 108),Z1848,Z1848⟩,Z3446,Z4849⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5185 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z5858 u117 117),Z1106,Z1106⟩,⟨Z2258,Z7800,Z2258,Z2258⟩,Z4002⟩,⟨⟨(R u7 Z343 7),(R Z5357 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1439,Z6654,Z1439,Z1439⟩,(R u56 (R u52 Z2667 52) 56),Z4324⟩,⟨⟨(R Z596 u108 108),Z5509,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1695 65),(R Z6859 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3118 u108 108) u116 116),Z4687⟩,⟨⟨(R u65 Z840 65),(R Z5659 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R (R Z7358 u28 28) u108 108),Z1928,Z1928⟩,Z3545,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z164,Z5229,Z164,Z164⟩,⟨(R u7 Z1146 7),(R Z6014 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u109 Z2431 109),(R Z4142 u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z5397 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u125 125),Z6741,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z4413⟩,⟨⟨(R u78 Z690 78),Z5545,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1757,(R Z6972 u28 28),Z1757,Z1757⟩,(R u126 Z3302 126),(R Z4757 u84 84)⟩,⟨⟨Z884,Z5700,Z884,Z884⟩,⟨(R u7 Z1984 7),(R Z7512 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3613,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5127 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5768,Z976,Z976⟩,⟨Z2058,(R Z7649 u28 28),Z2058,Z2058⟩,Z3809⟩,⟨⟨(R Z268 u14 14),Z5272,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1274 121),Z6326,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2512 57),(R Z4238 u117 117)⟩,⟨⟨(R u107 Z523 107),Z5437,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6799,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u57 Z2939 57),(R Z4467 u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5594 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 Z1826 52),(R Z7192 u28 28),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3382,Z4814⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5153 u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5839 u117 117),Z1076,Z1076⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R Z7750 u28 28) u108 108),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3882⟩,⟨⟨(R u71 Z327 71),(R Z5321 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z6530,Z1372,Z1372⟩,(R Z2612 u116 116),(R Z4292 u90 90)⟩,⟨⟨Z564,Z5471,Z564,Z564⟩,⟨Z1650,(R Z6835 u108 108),Z1650,Z1650⟩,(R u57 Z3029 57),(R Z4576 u117 117)⟩,⟨⟨(R u78 Z788 78),Z5636,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1867 u116 116),Z7275,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3471,Z4862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5193 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5868 u127 127),Z1118,Z1118⟩,⟨(R u109 Z2336 109),(R Z7827 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z4026⟩,⟨⟨(R u71 Z363 71),(R (R Z5362 u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6686,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u56 (R u52 Z2672 52) 56),Z4362⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5519,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1740,Z6866,Z1740,Z1740⟩,(R u126 Z3200 126),Z4704⟩,⟨⟨(R u65 Z849 65),(R Z5668 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z7431,Z1951,Z1951⟩,Z3564,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z185,Z5240,Z185,Z185⟩,⟨Z1193,(R Z6062 u28 28),Z1193,Z1193⟩,(R u109 (R u107 Z2440 107) 109),(R Z4163 u84 84)⟩,⟨⟨Z440,(R Z5403 u90 90),Z440,Z440⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6754 u28 28),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u126 Z2816 126),(R Z4418 u127 127)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5550 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1762,(R Z6994 u28 28),Z1762,Z1762⟩,Z3319,(R Z4763 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5707 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7534,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3617,(R Z5092 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5133 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z983 52),(R Z5773 u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2074,Z7699,Z2074,Z2074⟩,Z3833⟩,⟨⟨(R u78 Z288 78),Z5292,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1280 121),Z6366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2547 121),Z4248⟩,⟨⟨(R u107 Z538 107),Z5447,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6807,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2951 121),Z4494⟩,⟨⟨(R u71 Z748 71),Z5601,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1832 52),Z7220,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z3413,Z4836⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5173 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5845,Z1088,Z1088⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z7777,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3895⟩,⟨⟨(R u7 Z335 7),(R Z5338 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z6550 u28 28),Z1388,Z1388⟩,(R u52 Z2623 52),(R Z4307 u90 90)⟩,⟨⟨Z578,(R Z5493 u127 127),Z578,Z578⟩,⟨Z1655,(R Z6843 u28 28),Z1655,Z1655⟩,(R u121 (R u107 Z3047 107) 121),Z4650⟩,⟨⟨(R u78 Z798 78),(R Z5642 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1871,Z7295,Z1871,Z1871⟩,Z3500,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5201 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,Z5974,Z1126,Z1126⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z4041⟩,⟨⟨(R u71 Z367 71),(R Z5368 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z6718,Z1461,Z1461⟩,(R u56 (R u52 Z2678 52) 56),(R Z4367 u127 127)⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z5526,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1746,Z6920,Z1746,Z1746⟩,(R u126 Z3206 126),(R Z4730 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5688,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z7446 u28 28),Z1957,Z1957⟩,Z3572,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5248,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u56 Z1202 56),Z6098,(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2461,(R Z4183 u84 84)⟩,⟨⟨(R u78 Z467 78),(R (R Z5408 u90 90) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,(R u56 Z2830 56),Z4431⟩,⟨⟨(R u7 Z707 7),Z5570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z7043 u28 28),Z1788,Z1788⟩,Z3335,(R Z4768 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5715,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z7579,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3644,(R Z5100 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5138 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5778 u127 127),Z1032,Z1032⟩,⟨(R Z2080 u120 120),Z7713,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3860⟩,⟨⟨Z296,Z5301,Z296,Z296⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6386 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u52 Z2576 52),(R Z4259 u90 90)⟩,⟨⟨Z548,Z5452,Z548,Z548⟩,⟨Z1633,Z6813,Z1633,Z1633⟩,(R u121 Z2962 121),Z4534⟩,⟨⟨Z768,Z5611,Z768,Z768⟩,⟨Z1836,(R Z7250 u28 28),Z1836,Z1836⟩,Z3427,Z4844⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5178 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5852 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2253,(R Z7791 u108 108),Z2253,Z2253⟩,Z3983⟩,⟨⟨(R u7 Z339 7),(R Z5346 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z6630,Z1393,Z1393⟩,Z2658,Z4315⟩,⟨⟨Z586,Z5501,Z586,Z586⟩,⟨(R u1 Z1663 1),(R Z6852 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u107 Z3060 107) 121),Z4667⟩,⟨⟨Z804,Z5653,Z804,Z804⟩,⟨(R u109 Z1908 109),Z7334,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3527,Z4896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z5998,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2401,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5376 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6724,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u56 (R u52 Z2683 52) 56),Z4384⟩,⟨⟨(R u78 Z681 78),Z5532,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1753,Z6939,Z1753,Z1753⟩,Z3231,(R Z4753 u84 84)⟩,⟨⟨Z875,Z5693,Z875,Z875⟩,⟨(R Z1974 u110 110),Z7461,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3591,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6138,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2489,(R Z4192 u90 90)⟩,⟨⟨(R u78 Z479 78),Z5419,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1560,(R Z6783 u28 28),Z1560,Z1560⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z4448⟩,⟨⟨(R u7 Z716 7),Z5579,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z7115,Z1814,Z1814⟩,Z3353,(R Z4787 u90 90)⟩,⟨⟨Z958,(R Z5734 u117 117),Z958,Z958⟩,⟨(R u71 Z2019 71),Z7604,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3754,(R Z5109 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19226 ok19226)
