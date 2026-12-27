import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s34100 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 109958276907048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 1130484879725854732) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007675) (lf 882786895523250196) (lf 1007675) (lf 1007675))) (node (node (lf 614411) (lf 139648178307096) (lf 614411) (lf 614411)) (node (lf 1369121227708629008) (lf 109955995090996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2040033) (lf 134700912394272) (lf 2040033) (lf 2040033)) (node (lf 3326221) (lf 114361558089808) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 13690830900) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923899934) (lf 1008911876090232890) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1859683) (lf 1103496269726875696) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 9371927890719907987540) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 828750301493461000) (lf 69826438291535) (lf 69826438291535)) (lf 3375481))) (node (node (node (lf 1597579) (lf 125351036928011) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 1144034160575987752) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214727) (lf 1130514566540247052) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 101165807943712) (lf 1941693) (lf 1941693))) (node (node (lf 7527046280383705464964) (lf 7822320290746845429784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1117004865827602484) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 1103489671851704356) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 116558434312324) (lf 125356540198966) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356162593) (lf 119853881704506) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105700) (lf 134706147819630) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457357)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027628456416746422278) (lf 1117012562409242714) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1941713) (lf 101164197134344) (lf 1941713) (lf 1941713)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 1035940073810214988) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1144008871808237612) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 138001058529300) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105599) (lf 7674755351953225105444) (lf 2105599) (lf 2105599))) (node (node (lf 1695903) (lf 1143997876692402200) (lf 1695903) (lf 1695903)) (node (lf 12819308727) (lf 1144039658134208564) (lf 12819308727) (lf 12819308727)) (node (lf 6241820749) (lf 1130507971215212582) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 1253525) (lf 112163071557696) (lf 1253525) (lf 1253525)) (node (lf 141300197630113) (lf 9150503900445091135552) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012120989734) (lf 138001863393348) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293535)) (node (node (lf 12013838499) (lf 1144008871808172072) (lf 12013838499) (lf 12013838499)) (node (lf 1712329) (lf 138002266234954) (lf 1712329) (lf 1712329)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 475147))) (node (node (node (lf 40134925950981) (lf 1144050654123114616) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 882806693846089776) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 900819988146356278) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932668928030) (lf 1103489672254357546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522871)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 9371927884122838220872) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 134704133816400) (lf 61030076604459) (lf 61030076604459)) (lf 3424615)) (node (node (lf 55528894275589) (lf 1116992771199516712) (lf 55528894275589) (lf 55528894275589)) (node (lf 981896882577490058) (lf 1103486371437723656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147495) (lf 936825693676290060) (lf 8121147495) (lf 8121147495)) (lf 15436177510)))) (node (node (node (node (lf 286731) (lf 119856096297012) (lf 286731) (lf 286731)) (node (lf 126456052433063) (lf 981896874993221672) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105595) (lf 7674755343157132083220) (lf 2105595) (lf 2105595))) (node (node (lf 1663115) (lf 83569997578264) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 139646432919604) (lf 11879702701) (lf 11879702701)) (node (lf 2039961) (lf 1130517866417356832) (lf 2039961) (lf 2039961)) (node (lf 3260687) (lf 1071967769371164742) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 15301640244) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 981894675969933370) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 12819095707) (lf 14630600794) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 9372062998708729348180) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911055) (lf 6272631650169745866760) (lf 16040911055) (lf 16040911055)) (lf 3473785))) (node (node (node (lf 873787397950750852) (lf 9329000506) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 95669055742090) (lf 1117018059967332392) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 137998105296908) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227967) (lf 828753601907441700) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 647185) (lf 9150485864056349065240) (lf 647185) (lf 647185)) (node (lf 11363716796102272647188) (lf 1117009263874179124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 1130514568150859812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711)) (node (node (lf 1499289) (lf 139650191573046) (lf 1499289) (lf 1499289)) (node (lf 106115691421873) (lf 1144037459110920250) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789637) (lf 134702925660222) (lf 15369789637) (lf 15369789637)) (lf 3293521)) (node (node (lf 864779649745617040) (lf 139654620758136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736546106338197510) (lf 9150621011627589025888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1712305) (lf 7231979435594699227144) (lf 1712305) (lf 1712305)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 1008926172627337306) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 918828887084318764) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1130517865612050452) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 882806693175001126) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 475176) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 1144050653250650164) (lf 12819292327) (lf 12819292327)) (node (lf 14832853197) (lf 137999849930790) (lf 14832853197) (lf 14832853197)) (lf 3260721)) (node (node (lf 12416393353) (lf 125357211287616) (lf 12416393353) (lf 12416393353)) (node (lf 9445602264933595480224) (lf 1144019866924957760) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130857387704486) (lf 134704133701702) (lf 130857387704486) (lf 130857387704486)) (lf 3440993)) (node (node (lf 15235080355) (lf 109955995041832) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1130488177992351752) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419)) (lf 13690830859))) (node (node (node (lf 79791760533807327459983364) (lf 100065759117336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 9150593961442522431532) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 1103472079396962336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3514795) (lf 882802290296651824) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 112161729380396) (lf 14026940553) (lf 14026940553)) (node (lf 11585104749883086422042) (lf 8412634131997808754742) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 1130517867088445482) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 10404369013426501148682) (lf 123158993305676) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55530236715075) (lf 1035937872572366920) (lf 55530236715075) (lf 55530236715075)) (node (lf 13355992207350703931434) (lf 5460866824533992112136) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3441003)) (node (node (lf 94569074278532) (lf 123151745237032) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140427) (lf 134699301781512) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647)) (lf 16644137080)))) (node (node (node (node (lf 548899) (lf 136348770959412) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 1130496974353940492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105589) (lf 828752502127362080) (lf 2105589) (lf 2105589))) (node (node (lf 81000834017446539126980612) (lf 1026904284635496472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 954873077803057204) (lf 11879686289) (lf 11879686289)) (node (lf 16711852185) (lf 1103475378200330276) (lf 16711852185) (lf 16711852185)) (lf 3522841)) (node (node (lf 46732801122309) (lf 17046683700) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551833759) (lf 1144024264971190330) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 16443179078) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182341) (lf 9150593986731289870426) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773452495) (lf 738665110377365512) (lf 140203773452495) (lf 140203773452495)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1035933476740448320) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1144050653250650152) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1130491477332590612) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902529086) (lf 882806693040783396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187979) (lf 9150503878454858579992) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 1035947767908483124) (lf 65425170161703) (lf 65425170161703)) (node (lf 1126020867820175514) (lf 137999715909668) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457321)) (node (node (lf 1253401) (lf 14227767354) (lf 1253401) (lf 1253401)) (node (lf 106115691323553) (lf 1117019159478976570) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369543845) (lf 1130517868430622782) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 8265006124671624741008) (lf 864785690750451752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 1117018059967381604) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 8781587002582412951560) (lf 974931) (lf 974931)) (lf 10201686040))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 1116987273641410604) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 1130493676758532122) (lf 14027432081) (lf 14027432081)) (node (lf 3187075) (lf 101166210596902) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 14227767336) (lf 2214731785) (lf 2214731785)) (node (lf 136901614297241) (lf 100062672142390) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008927827197329612) (lf 134701315244070) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3424565)) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 8486421118188385828936) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 134706147213382) (lf 1892553) (lf 1892553)) (lf 3375461)) (node (node (lf 1351717) (lf 123151745187880) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 828752500785184780) (lf 991349) (lf 991349)) (lf 14228217940))) (node (node (node (lf 900803498022609028) (lf 112160387203096) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452263) (lf 9371981911925203976236) (lf 16040452263) (lf 16040452263)) (node (lf 14832803989) (lf 1130496975696117792) (lf 14832803989) (lf 14832803989)) (node (lf 3211529) (lf 909831590682116158) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356244535) (lf 9371927874227233570870) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401323032608) (lf 138001058758704) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3277119)) (node (node (lf 981871590588432522) (lf 136353133035596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734143692805) (lf 981896876067078220) (lf 46734143692805) (lf 46734143692805)) (node (lf 1941677) (lf 6051198663690790535176) (lf 1941677) (lf 1941677)) (lf 3244399)) (node (node (lf 1026915284114751620) (lf 136347495383080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161204) (lf 6494019607249497178132) (lf 206716307161204) (lf 206716307161204)) (lf 116557561364520)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 1026940568519524392) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 1103489670241091596) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 882806692772347936) (lf 2007277) (lf 2007277))) (node (node (lf 112711552868493) (lf 1143997876692008984) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 954875276826345524) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 134702523777060) (lf 52233044189211) (lf 52233044189211)) (lf 3178785)) (node (node (lf 954846693886673028) (lf 112162400469046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287591070) (lf 1144030862041055290) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1035953273856082082) (lf 134704134553680) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195211)) (node (node (lf 10625756950164884619280) (lf 15301689444) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105583) (lf 7674611221371986198536) (lf 2105583) (lf 2105583)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 918844284475113544) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 954857684640104492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 1130496974890811412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153061709118554302) (lf 1071957877390688292) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1302667) (lf 9371927857734559154200) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 123152416636980) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 1130500274633703462) (lf 6241869909) (lf 6241869909)) (lf 3260715)) (node (node (lf 1261025489527668744) (lf 15435874362) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115557171361) (lf 1144050653250650170) (lf 106115557171361) (lf 106115557171361)) (node (lf 65428391780391) (lf 138001863196740) (lf 65428391780391) (lf 65428391780391)) (lf 3391835)) (node (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 138000118751274) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667)) (lf 425995))) (node (node (node (lf 319495) (lf 1144039658134208523) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 9371810775139363586092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 138001058578458) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260675) (lf 7674755353052736733222) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 868392) (lf 5436088337) (lf 5436088337)) (node (lf 1116998273120780440) (lf 9150449851752004452406) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 1130500274902138922) (lf 69825364451407) (lf 69825364451407)) (lf 3359031)) (node (node (lf 10805780617) (lf 123158724870216) (lf 10805780617) (lf 10805780617)) (node (lf 5570617411) (lf 9150539933640156676168) (lf 5570617411) (lf 5570617411)) (node (lf 2040009) (lf 134703731163210) (lf 2040009) (lf 2040009)) (lf 3506533)) (node (node (lf 29139809902597) (lf 139646432870440) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 855785093665898508) (lf 2040053) (lf 2040053)) (lf 15033171979))) (node (node (node (lf 1138699) (lf 125354526933016) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 1026920777309929524) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745097) (lf 138001058627616) (lf 1745097) (lf 1745097)) (node (lf 3326217) (lf 936856486981271620) (lf 3326217) (lf 3326217))) (node (node (lf 5570207763) (lf 12214255668) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956063) (lf 1116992771199942710) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821457) (lf 1130511270421233712) (lf 17248821457) (lf 17248821457)) (lf 3408193)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 9150611993433217990732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 56628540153895) (lf 954873077803057192) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 1130534357481406472) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056315) (lf 101165002440724) (lf 2056315) (lf 2056315)) (lf 139646432772107))))) (node (node (node (node (node (lf 155653) (lf 100064886702132) (lf 155653) (lf 155653)) (node (lf 100067236438178) (lf 1117002666804314152) (lf 100067236438178) (lf 100067236438178)) (node (lf 121510062301381) (lf 1130488178260787212) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089211) (lf 7453367392674450538516) (lf 2089211) (lf 2089211))) (node (node (lf 1155211) (lf 774702701744554008) (lf 1155211) (lf 1155211)) (node (lf 1369129474381414416) (lf 119852807700532) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1843353) (lf 137999447277600) (lf 1843353) (lf 1843353)) (node (lf 3162383) (lf 882809985267433534) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 14227767348) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832541726) (lf 105560230330426) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6913040483) (lf 1130517867491098672) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 1319071) (lf 123159932829786) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9150593983432754987092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1648386740300103758) (lf 7231844327605877866504) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3408249))) (node (node (node (lf 1335443) (lf 126453166161978) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383498) (lf 1026943867054456872) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6375989323) (lf 1103496267310956556) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 882793492593016864) (lf 1810621) (lf 1810621))) (node (node (lf 918828891648401546) (lf 8043681219631762702360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100067571941522) (lf 981901273039798324) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 134701180829732) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 12282175635) (lf 126456051843126) (lf 12282175635) (lf 12282175635)) (node (lf 175926223028272) (lf 1117012562409111610) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 138004682702958) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 106113677861009) (lf 139653412798566) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217785703672605851654) (lf 1144034160576118874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941681) (lf 936849886690279432) (lf 1941681) (lf 1941681)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 1117004867103031372) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1130507970007253012) (lf 14027448525) (lf 14027448525)) (node (lf 17249067233) (lf 828755801064947750) (lf 17249067233) (lf 17249067233))) (node (node (lf 1695919) (lf 11543085096) (lf 1695919) (lf 1695919)) (node (lf 12416639143) (lf 1144040757645852724) (lf 12416639143) (lf 12416639143)) (node (lf 12839366271999406669900) (lf 1103489671985922086) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3178801)) (node (node (lf 10805780617) (lf 116561118134336) (lf 10805780617) (lf 10805780617)) (node (lf 7121298999747529801888) (lf 8265123235300205346880) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 1103512763743715396) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 15235063971) (lf 100059182432296) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 16845283422) (lf 14027399305) (lf 14027399305)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437)) (lf 1138746))) (node (node (node (lf 22541666230281) (lf 10200875032) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 8412670155297269645356) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 1130517866014703642) (lf 51132995625029) (lf 51132995625029)) (node (lf 3350935) (lf 101166881488944) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 11543199788) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 9150485880549023481910) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382577569822) (lf 1130511270018580522) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359035)) (node (node (lf 50031738707987) (lf 139651399532616) (lf 50031738707987) (lf 50031738707987)) (node (lf 124258371535043) (lf 8486511190180933402696) (lf 124258371535043) (lf 124258371535043)) (node (lf 58830516477995) (lf 138002668699728) (lf 58830516477995) (lf 58830516477995)) (lf 3457383)) (node (node (lf 88255274378863047984037892) (lf 109955995090984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 1130507969201946632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 828750302298767380) (lf 8121147447) (lf 8121147447)) (lf 868363)))) (node (node (node (node (lf 548875) (lf 125351036878859) (lf 548875) (lf 548875)) (node (lf 1035927981531652258) (lf 1026932871938015272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898132676) (lf 1130493675819008012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 828750302701420570) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 774702702281457688) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 981890277923356724) (lf 12953460911) (lf 12953460911)) (node (lf 15101239497) (lf 137999447474208) (lf 15101239497) (lf 15101239497)) (lf 3293455)) (node (node (lf 1220629) (lf 15435874356) (lf 1220629) (lf 1220629)) (node (lf 140200686117039) (lf 1008916274136809530) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024067) (lf 134702926594110) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 1564831) (lf 136354072559706) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 8412724223781565628506) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911023) (lf 6493992579054663139336) (lf 16040911023) (lf 16040911023)) (lf 3506553))) (node (node (node (lf 1089541) (lf 136348770959418) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 1144039658134208552) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1103512759985618956) (lf 7449862223) (lf 7449862223)) (node (lf 69826975096895) (lf 828755800930730020) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 647175) (lf 9371846792941266337816) (lf 647175) (lf 647175)) (node (lf 1387172460461588500) (lf 1144030862041055284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733373595) (lf 1103496268921569316) (lf 121510733373595) (lf 121510733373595)) (lf 3309863)) (node (node (lf 1499283) (lf 12885426234) (lf 1499283) (lf 1499283)) (node (lf 106115691421857) (lf 125351439925306) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789605) (lf 138001460543550) (lf 15369789605) (lf 15369789605)) (lf 3342673)) (node (node (lf 1008894837821472912) (lf 94561490010152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 1153052362329948336) (lf 855758700689211400) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1035947770391609434) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 981879282807029804) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 137998642167828) (lf 14027432137) (lf 14027432137)) (node (lf 2105569) (lf 101166210400294) (lf 2105569) (lf 2105569))) (node (node (lf 2214731789) (lf 12885426216) (lf 2214731789) (lf 2214731789)) (node (lf 855785096552530086) (lf 900819985864540214) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 1130514568285077542) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 1253513) (lf 126456722931776) (lf 1253513) (lf 1253513)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892581) (lf 138002668585030) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 12013887651) (lf 112155286732840) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1103469878763061256) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 666609716973174796) (lf 2056371) (lf 2056371)) (lf 13691347020))) (node (node (node (lf 79791760605864921497911300) (lf 10201022488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 1130493677161185312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3547567) (lf 936845484885590064) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 116559775957036) (lf 11879587985) (lf 11879587985)) (node (lf 12953559213) (lf 9150503894947532996662) (lf 12953559213) (lf 12953559213)) (node (lf 53332555735073) (lf 138000118562858) (lf 53332555735073) (lf 53332555735073)) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 125358016593996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 9371981927318366765128) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176132714901618730) (lf 6051162634893771505672) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457387)) (node (node (lf 125355869642914) (lf 125351036928040) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 137997836664840) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929)) (lf 17046683659)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432870411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1117009263874179112) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1130500272888872972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 9887797121270329483274) (lf 83569997676568) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12953460881) (lf 981894675969933364) (lf 12953460881) (lf 12953460881)) (node (lf 15101141145) (lf 1130496975964553252) (lf 15101141145) (lf 15101141145)) (lf 3195163)) (node (node (lf 117108257235091) (lf 12214288438) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144030826654) (lf 954875276826345530) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 16845832262) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 53330676293657) (lf 15033253984) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 9371954915616207143002) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203773452463) (lf 7674584199774221926408) (lf 140203773452463) (lf 140203773452463)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1116998270033264704) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 819749693805723692) (lf 26941055131661) (lf 26941055131661)) (node (lf 130855844045002) (lf 1103472078591655956) (lf 130855844045002) (lf 130855844045002)) (node (lf 14093884496544902398014) (lf 101166076182564) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302673) (lf 8412670144302153367576) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 119853881704500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 137453651968154) (lf 1103512761596231716) (lf 137453651968154) (lf 137453651968154)) (lf 3162411)) (node (node (lf 18143619751945) (lf 14630469690) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744817) (lf 1144040757645852730) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 138001460740158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473749)) (node (node (lf 1008911880453030032) (lf 900814488306286632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 1144050653250650218) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899)) (lf 1116976279800709144))) (node (node (node (lf 13221798021) (lf 1144034160575987719) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1144008871808286764) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1130494776270176282) (lf 15101206729) (lf 15101206729)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 14630469672) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184537) (lf 1116992771199549494) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 137999850127398) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 10268876937) (lf 112163608428616) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 9150503904843137646664) (lf 5033730115) (lf 5033730115)) (node (lf 16711999689) (lf 138004682096710) (lf 16711999689) (lf 16711999689)) (lf 3391845)) (node (node (lf 55528894275619) (lf 125351036878888) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 828753600296828940) (lf 958565) (lf 958565)) (lf 14630469639))) (node (node (node (lf 109960827576452) (lf 116558433779736) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 1116987273641803820) (lf 16040583343) (lf 16040583343)) (node (lf 14295802005) (lf 1130500274231050272) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 936853188446388286) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 11543593004) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305041) (lf 1103486374122078256) (lf 15101305041) (lf 15101305041)) (lf 3309887)) (node (node (lf 1302559) (lf 139651667968076) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 6124985639985762959368) (lf 15906676941) (lf 15906676941)) (lf 3285391)) (node (node (lf 125355869642884) (lf 139646432919592) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249052440094493458500) (lf 134699301978120) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 206716307161204) (lf 828759098391920660) (lf 206716307161204) (lf 206716307161204)) (lf 125353654517800)))) (node (node (node (node (lf 1597573) (lf 105562444922938) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1035947767908483112) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130511268005314572) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 101165807747104) (lf 2007261) (lf 2007261))) (node (node (lf 112711552835717) (lf 7822284261949826400280) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 981896874993221684) (lf 3959857203) (lf 3959857203)) (node (lf 51133398278219) (lf 138001058660388) (lf 51133398278219) (lf 51133398278219)) (lf 3211553)) (node (node (lf 116558434312338) (lf 116560447045686) (lf 116558434312338) (lf 116558434312338)) (node (lf 9371810785588483047582) (lf 1008926169741606970) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 138002669437008) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 10625756967207516225552) (lf 136354743648356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 9371972930014716657754) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958097) (lf 828759097586614280) (lf 1958097) (lf 1958097)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 1117002668079775816) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 1008900880973856812) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 1130500273425743892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754603163838) (lf 882795691616272420) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1433739) (lf 1026904285038542872) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1117015860944044084) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869901) (lf 134702523793446) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 10805780629) (lf 868410) (lf 10805780629) (lf 10805780629)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 1103496271069052996) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 1646789) (lf 138001460928574) (lf 1646789) (lf 1646789)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091)) (lf 1138740))) (node (node (node (lf 581639) (lf 1144040757645852683) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 828759099868315690) (lf 3285391) (lf 3285391))) (node (node (lf 5436219409) (lf 16643981352) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 8043681236124437119030) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825364451359) (lf 134702523826218) (lf 69825364451359) (lf 69825364451359)) (lf 3408183)) (node (node (lf 12416458905) (lf 125357748158536) (lf 12416458905) (lf 12416458905)) (node (lf 6644359235) (lf 8265123239698251857992) (lf 6644359235) (lf 6644359235)) (node (lf 136354878750920) (lf 138002266046538) (lf 136354878750920) (lf 136354878750920)) (lf 3539301)) (node (node (lf 55528894308389) (lf 900819985864507432) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 1130500272620437512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269)) (lf 15033524320))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 1035927976698888244) (lf 26941055115281) (lf 26941055115281)) (node (lf 2040021) (lf 1130507970812559392) (lf 2040021) (lf 2040021)) (node (lf 3178765) (lf 1071964475802632260) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 475188) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 1144014369366818870) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 134701986136112) (lf 15101206689) (lf 15101206689)) (lf 3440961)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 9371972922318135263308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69826438324327) (lf 666607516339306504) (lf 69826438324327) (lf 69826438324327)) (lf 3359091)) (node (node (lf 10846928731713944436742) (lf 981894675969933352) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082829) (lf 666609718516678668) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040507) (lf 936849887495585812) (lf 1040507) (lf 1040507)) (lf 94561892663303))))) (node (node (node (node (node (lf 286725) (lf 105562444922932) (lf 286725) (lf 286725)) (node (lf 126455515504802) (lf 1144024264971190312) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724033677) (lf 1103469879031496716) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 7674728321559367811092) (lf 2056411) (lf 2056411))) (node (node (lf 1269899) (lf 83566373699608) (lf 1269899) (lf 1269899)) (node (lf 1369129474381381648) (lf 125351036928052) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2040009) (lf 1130514567882424352) (lf 2040009) (lf 2040009)) (node (lf 3211535) (lf 7674728344649111994430) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 14630469684) (lf 1269907) (lf 1269907)) (node (lf 106115691372719) (lf 1116998268757737530) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 134701986332720) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 9150611997831264501844) (lf 125907840344261) (lf 125907840344261)) (node (lf 1648386740300070990) (lf 720650711867850760) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3424633))) (node (node (node (lf 1597587) (lf 7114014727) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1117015860944044072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 1130517865075179532) (lf 7449731147) (lf 7449731147)) (node (lf 9445858999802391134396) (lf 7674728328156437577760) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 918828891447050372) (lf 8265042148516679974936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461703204) (lf 1026937269984591924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 137999715713060) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 1253523) (lf 12214681654) (lf 1253523) (lf 1253523)) (node (lf 175926223028256) (lf 1144034160575987770) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 1103489673596534846) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211601)) (node (node (lf 123708011454617) (lf 16643981418) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736542807803314182) (lf 1026943867457142880) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2105553) (lf 101164197330952) (lf 2105553) (lf 2105553)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 1035944471856726100) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 819749697295401004) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 1103489670777962516) (lf 14027448521) (lf 14027448521)) (node (lf 17249067201) (lf 828759099599880230) (lf 17249067201) (lf 17249067201))) (node (node (lf 927837191354318986) (lf 426024) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819292339) (lf 136347495776308) (lf 12819292339) (lf 12819292339)) (node (lf 15101305051) (lf 1130511269750145062) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 12416458905) (lf 119859653066816) (lf 12416458905) (lf 12416458905)) (node (lf 9445602264933595545776) (lf 9371927879724791709760) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007335) (lf 1130534361507938372) (lf 15504007335) (lf 15504007335)) (lf 3342687)) (node (node (lf 11476983971) (lf 3892740136) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 1130480481410842632) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 666609715362562060) (lf 2007267) (lf 2007267)) (lf 12885426187))) (node (node (node (lf 40134926082057) (lf 94568200896536) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 8486484153190006341676) (lf 12819243183) (lf 12819243183)) (node (lf 51132995624981) (lf 137999044821018) (lf 51132995624981) (lf 51132995624981)) (node (lf 3449251) (lf 936849889374634032) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 9371846809433940754486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 138000118366250) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 10404224882845061103626) (lf 116561923440716) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 13355992209000575549514) (lf 1130534362313244752) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3359083)) (node (node (lf 125905692565667) (lf 112155286781992) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 6125057704176870785044) (lf 8523800679) (lf 8523800679)) (lf 1138794)))) (node (node (node (node (lf 286739) (lf 125353654517812) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 112157300195368) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 1103473177566429196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056413) (lf 828753601236353050) (lf 2056413) (lf 2056413))) (node (node (lf 9887652990688889487364) (lf 8412490000317058220056) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239449) (lf 1130534359092019232) (lf 15101239449) (lf 15101239449)) (lf 3326223)) (node (node (lf 46732801122323) (lf 868404) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200686117023) (lf 1035937872303685690) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024035) (lf 138001461477438) (lf 6913024035) (lf 6913024035)) (lf 3227975)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8486511200076538052698) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718415) (lf 828752500516749320) (lf 17114718415) (lf 17114718415)) (lf 3539321))) (node (node (node (lf 872488965) (lf 139647305891898) (lf 872488965) (lf 872488965)) (node (lf 95668988559498) (lf 136347495776296) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448523) (lf 1130534357749841932) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 828759099465662500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 7822338305145354944536) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 137453719216330) (lf 1130517866685792292) (lf 137453719216330) (lf 137453719216330)) (lf 3326247)) (node (node (lf 1499295) (lf 13422362682) (lf 1499295) (lf 1499295)) (node (lf 106115691389105) (lf 1144039658134208570) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1130514569895690302) (lf 125909316706469) (lf 125909316706469)) (lf 3277139)) (node (node (lf 1008911880453079192) (lf 819749693805658152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453701) (lf 1117015860944126048) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007735) (lf 7674701293364533772296) (lf 1007735) (lf 1007735)) (lf 10200743943))) (node (node (node (lf 13221601413) (lf 119853881704455) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1026915279751823404) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206733) (lf 1130534358286712852) (lf 15101206733) (lf 15101206733)) (node (lf 2105537) (lf 909828290939273254) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 13422362664) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719513) (lf 981884780365168694) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 1103496269055787046) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 1515673) (lf 12885770304) (lf 1515673) (lf 1515673)) (node (lf 9445602263833815416992) (lf 7822338331533634011208) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711999717) (lf 16442441798) (lf 16711999717) (lf 16711999717)) (lf 3514795)) (node (node (lf 15235113123) (lf 116553870114856) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1130491476527284232) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763)) (lf 14227767303))) (node (node (node (lf 79791760605869320014209030) (lf 105563317338136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 9371972904725949218860) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 1103473178908606496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3383707) (lf 7674755358550294872112) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 119858310889516) (lf 14027071633) (lf 14027071633)) (node (lf 12886450348) (lf 8486457137089800208438) (lf 12886450348) (lf 12886450348)) (node (lf 1585320401457348688) (lf 1130534359763107882) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211583)) (node (node (lf 86871821664394) (lf 126457528238156) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530505183301) (lf 1117002666804592712) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941733) (lf 6272523563778688778248) (lf 1941733) (lf 1941733)) (lf 3539307)) (node (node (lf 1026915284114751620) (lf 126450682773544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1130514566271811592) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161204) (lf 6494001592850987663380) (lf 206716307161204) (lf 206716307161204)) (lf 17046790270)))) (node (node (node (node (lf 1138821) (lf 1026920777309929483) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508196) (lf 1144030862041055272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898083468) (lf 134702523580428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105565) (lf 828759099197227040) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743109) (lf 981868287690752024) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 1035937872303685684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867118911640) (lf 1103478676735262756) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3277083)) (node (node (lf 117108257235077) (lf 105565330604086) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019871287656622) (lf 981896874993221690) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007363) (lf 134703731900490) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 53330676293649) (lf 136354475212896) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 8486529214475047567450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144045712428351662) (lf 828753600028393480) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1144019866924613639) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 94561892728876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130493676355878932) (lf 1712209) (lf 1712209)) (node (lf 14093884496544365527102) (lf 936849888569327652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1433745) (lf 9371900836136794882072) (lf 1433745) (lf 1433745)) (node (lf 1396180759832092722) (lf 1144034160575987764) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (lf 3195179)) (node (node (lf 153933775577108) (lf 15033172026) (lf 153933775577108) (lf 153933775577108)) (node (lf 141300197744801) (lf 136347495776314) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 1335331) (lf 954857684640038952) (lf 1335331) (lf 1335331)) (node (lf 1477224663142137864) (lf 137999045009434) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1007715) (lf 5903624713299868942348) (lf 1007715) (lf 1007715)) (lf 11543085067))) (node (node (node (lf 7231862348606289805445) (lf 1144034161448697946) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399313) (lf 1130496975293464602) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 15033172008) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 8043645207327418089526) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 1103512761730449446) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 12416393365) (lf 116561655005256) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 9371864833728054919240) (lf 5570601027) (lf 5570601027)) (node (lf 2040037) (lf 1103496271471706186) (lf 2040037) (lf 2040037)) (lf 3424613)) (node (node (lf 29140078370853) (lf 126450682724392) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 1130494775062216712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 828755799320117260) (lf 958549) (lf 958549)) (lf 14630469643))) (node (node (node (lf 109961364447364) (lf 119856968712216) (lf 109961364447364) (lf 109961364447364)) (node (lf 8781505959783715651750) (lf 1144008871808679980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653250196) (lf 134702523744288) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260681) (lf 107764488126532) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 8486529194683838267446) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304993) (lf 1130507971886301232) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 2214846491) (lf 119860995244116) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 9371927886321861476428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909)) (lf 3309935)) (node (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493409292) (lf 137997836861448) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 25233924212) (lf 855785094202769428) (lf 25233924212) (lf 25233924212)) (lf 126450682626059)))) (node (node (node (node (lf 1204363) (lf 119856096297018) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 119853881704488) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 134699570216972) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 909828290536620064) (lf 2007229) (lf 2007229))) (node (node (lf 774698310208405636) (lf 864774698452910104) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 1008918473160097844) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1103486373316771876) (lf 51133398278171) (lf 51133398278171)) (lf 3244321)) (node (node (lf 954846693886673028) (lf 119858981978166) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 1026940568519524410) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 55531981545509) (lf 16443179102) (lf 55531981545509) (lf 55531981545509)) (lf 3342667)) (node (node (lf 87046201075363972919787536) (lf 139653278580836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 1035947768177016922) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958065) (lf 855785093397463048) (lf 1958065) (lf 1958065)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 981896878281670732) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1035922479140732972) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 134702523645972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140204511707326) (lf 7674728330355460833316) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1695883) (lf 9150620972045170425880) (lf 1695883) (lf 1695883)) (node (lf 12416639155) (lf 1035953265466703924) (lf 12416639155) (lf 12416639155)) (node (lf 6510321749) (lf 138001058676774) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 10268876937) (lf 16643981370) (lf 10268876937) (lf 10268876937)) (node (lf 106115288670369) (lf 8265060184905422045248) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 1130517868833275972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342685)) (node (node (lf 11208532131) (lf 94565113888808) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 138001863581764) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059)) (lf 12214951990))) (node (node (node (lf 1122313) (lf 136348770959466) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 9371846803936382615596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 1130511268944838682) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 7674728333653995716650) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 17046683688) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115739) (lf 8412616117599299239990) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 138001058709546) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424567)) (node (node (lf 12416393353) (lf 126457259802696) (lf 12416393353) (lf 12416393353)) (node (lf 13624713411) (lf 8412697192288196706376) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 1103512764146368586) (lf 61030076801099) (lf 61030076801099)) (lf 3359079)) (node (node (lf 29140078338053) (lf 1026920777309929512) (lf 29140078338053) (lf 29140078338053)) (node (lf 927853687049044106) (lf 134702523547656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 909828289194442764) (lf 2007253) (lf 2007253)) (lf 15301640203))) (node (node (node (lf 221195) (lf 10201415704) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 100062672109620) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745049) (lf 1103489671583268896) (lf 1745049) (lf 1745049)) (node (lf 3195149) (lf 114361557975110) (lf 3195149) (lf 3195149))) (node (node (lf 5570256915) (lf 12885426228) (lf 5570256915) (lf 5570256915)) (node (lf 11732417495893935570974) (lf 9372062982216054931510) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345375905) (lf 138000521019440) (lf 141302345375905) (lf 141302345375905)) (lf 3506497)) (node (node (lf 6375596059) (lf 14227947604) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 9371981929517390020684) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076833871) (lf 7453151213295266594824) (lf 61030076833871) (lf 61030076833871)) (lf 3391859)) (node (node (lf 10847144904496058220550) (lf 1026930672914726952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007723) (lf 101165002637332) (lf 1007723) (lf 1007723)) (lf 94567328596012))))) (node (node (node (node (node (lf 548869) (lf 116557561364532) (lf 548869) (lf 548869)) (node (lf 126456052375714) (lf 954875276826345512) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301325) (lf 1130491476795719692) (lf 121510062301325) (lf 121510062301325)) (node (lf 208915397509212) (lf 936830091722801172) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1400971) (lf 1026904284635398168) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 7114014772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1646745) (lf 1103496268653133856) (lf 1646745) (lf 1646745)) (node (lf 3244303) (lf 936853181466984510) (lf 3244303) (lf 3244303))) (node (node (lf 1466515) (lf 15033172020) (lf 1466515) (lf 1466515)) (node (lf 106115691372703) (lf 1144019866924613690) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 138000521216048) (lf 6778806339) (lf 6778806339)) (lf 3227973)) (node (node (lf 1302683) (lf 126458467762266) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 9371981933915436531796) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114718439) (lf 7674566185375712411656) (lf 17114718439) (lf 17114718439)) (lf 3449251))) (node (node (node (lf 1597603) (lf 7114014731) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 1035953265466703912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 134699570413580) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 936836688792567840) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 8412616101106624823320) (lf 253969) (lf 253969)) (node (lf 1387172460461703188) (lf 1035944469373550644) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 1103492970386636836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227943)) (node (node (lf 1302681) (lf 136351656640566) (lf 1302681) (lf 1302681)) (node (lf 175926222913568) (lf 1117015860944044090) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245796859940) (lf 1130511271360757822) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3244369)) (node (node (lf 123708011454609) (lf 17046683754) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106405347334) (lf 1035951066711900256) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2105521) (lf 1071957875511640072) (lf 2105521) (lf 2105521)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 1117009265149542484) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 864785690750566444) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 1130514567077117972) (lf 15101206735) (lf 15101206735)) (node (lf 2105593) (lf 855785095410728998) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 12214255656) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 139646433312820) (lf 12282388647) (lf 12282388647)) (node (lf 14832853205) (lf 134701315047462) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 1319065) (lf 123158187999296) (lf 1319065) (lf 1319065)) (node (lf 9445602264933595545760) (lf 9150593972437638709312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 138002265882694) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 12013854883) (lf 105557411659816) (lf 12013854883) (lf 12013854883)) (node (lf 1646729) (lf 1130484879457419272) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219)) (lf 12886040640))) (node (node (node (lf 79790579942186610048679940) (lf 10200973336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879364) (lf 1130534358689366042) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3482023) (lf 1071957878195994672) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957843482) (lf 8043699250522946633782) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051105) (lf 1130514568553513002) (lf 53332690051105) (lf 53332690051105)) (lf 3440955)) (node (node (lf 10404368998033136959498) (lf 119860458373196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734143692867) (lf 9150611991234194735176) (lf 46734143692867) (lf 46734143692867)) (node (lf 13355992209000575549482) (lf 138004682096734) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3391851)) (node (node (lf 125905692565637) (lf 119852807700520) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631)) (lf 16643981323)))) (node (node (node (node (lf 548883) (lf 126453166161972) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 1130494775330652172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056381) (lf 936849887898239002) (lf 2056381) (lf 2056381))) (node (node (lf 9887797105876965343236) (lf 900803493190074392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953460909) (lf 918844280247222324) (lf 12953460909) (lf 12953460909)) (node (lf 14295834777) (lf 1130494776941264932) (lf 14295834777) (lf 14295834777)) (lf 3490073)) (node (node (lf 46732801155093) (lf 16643981364) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833775) (lf 1117002666804314170) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311429) (lf 1008926170412744794) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718383) (lf 7231862342004387381256) (lf 17114718383) (lf 17114718383)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 954868683447631936) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 139646433312808) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1130488178797658132) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902529118) (lf 855785095276511268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9961593097067841011718) (lf 8412634115505134338072) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638307680295) (lf 1026940568519524404) (lf 34638307680295) (lf 34638307680295)) (node (lf 137453719216282) (lf 134701181026340) (lf 137453719216282) (lf 137453719216282)) (lf 3408169)) (node (node (lf 100066162573458) (lf 13690830906) (lf 100066162573458) (lf 100066162573458)) (node (lf 106115691389089) (lf 126450951569466) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 1103496270666399806) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 1008911880453079184) (lf 94561892663336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 9372063005305799114848) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 882780300064096264) (lf 974947) (lf 974947)) (lf 10200743947))) (node (node (node (lf 11074183301) (lf 119856096428122) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 94565114003500) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 1130491477735243802) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248821441) (lf 936849888703545382) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 13690830888) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 1026920777309962294) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 1130517866820010022) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 16845094982) (lf 2040039) (lf 2040039)) (lf 3539297)) (node (node (lf 8338730055520019054755) (lf 119852807651368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1103472077786349576) (lf 58829979607107) (lf 58829979607107)) (node (lf 137455329886386) (lf 828750301761896460) (lf 137455329886386) (lf 137455329886386)) (lf 14227767307))) (node (node (node (lf 83572548509828) (lf 109961363914776) (lf 83572548509828) (lf 83572548509828)) (node (lf 12819226791) (lf 9150620983040286703660) (lf 12819226791) (lf 12819226791)) (node (lf 14832804037) (lf 1130494776672829472) (lf 14832804037) (lf 14832804037)) (node (lf 3178761) (lf 882809992917844030) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 8412697182392592056374) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 134702523875376) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244351)) (node (node (lf 119857170497674) (lf 13691076684) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042054213) (lf 9150539935839179931724) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941709) (lf 6493884492663606050824) (lf 1941709) (lf 1941709)) (lf 3162479)) (node (node (lf 125355399856260) (lf 7114014760) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140421) (lf 1103496267042521096) (lf 51132727140421) (lf 51132727140421)) (node (lf 206716307161204) (lf 828753600833699860) (lf 206716307161204) (lf 206716307161204)) (lf 94560953106443)))) (node (node (node (node (lf 1204357) (lf 100064887128118) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508168) (lf 1008926169741606952) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 855785095008075808) (lf 2105533) (lf 2105533))) (node (node (lf 112709673787525) (lf 83569997725720) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1130500274499485732) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 83572884127876) (lf 109963377180726) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019871287656606) (lf 1117004865827602490) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 10625612834976808763408) (lf 139653010145376) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412634141899923931268) (lf 1026940568922259546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 6494019600652427411464) (lf 1958125) (lf 1958125)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 1144019866924613643) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754603163886) (lf 101166076379172) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1695889) (lf 9150566928849641881624) (lf 1695889) (lf 1695889)) (node (lf 1396180759362289702) (lf 1026943867054456884) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510321755) (lf 1130496976098770982) (lf 6510321755) (lf 6510321755)) (lf 3244331)) (node (node (lf 153933775577096) (lf 15301640250) (lf 153933775577096) (lf 153933775577096)) (node (lf 106115557171377) (lf 139646433312826) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365607) (lf 134703328313412) (lf 61029808365607) (lf 61029808365607)) (lf 3539285)) (node (node (lf 2617548835) (lf 981879282806915112) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 137999716098084) (lf 14027399365) (lf 14027399365)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699)) (lf 11543863340))) (node (node (node (lf 73735) (lf 1117015862219309152) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 864785693569187884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 1130500273828397082) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 882796792738512934) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 15301640232) (lf 3288604689) (lf 3288604689)) (node (lf 136351858475160) (lf 864791191127326774) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701855) (lf 1130534359494672422) (lf 69825498701855) (lf 69825498701855)) (lf 3522869)) (node (node (lf 101715631349897) (lf 119860189937736) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 1876169) (lf 1130517869235929162) (lf 1876169) (lf 1876169)) (lf 3457381)) (node (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 1130496974085505032) (lf 120410416455883) (lf 120410416455883)) (node (lf 958517) (lf 828759097855049740) (lf 958517) (lf 958517)) (lf 14630871130))) (node (node (node (lf 109961364504713) (lf 123155503644696) (lf 109961364504713) (lf 109961364504713)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 101165808181280) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 909834889216999492) (lf 3293449) (lf 3293449))) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 9371972910223507357750) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 1103489672657010736) (lf 123709890896033) (lf 123709890896033)) (lf 3375425)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301)) (lf 3342703)) (node (node (lf 56627600613411) (lf 918844280247222312) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082885) (lf 1103512759717183496) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039993) (lf 882806691967041556) (lf 2039993) (lf 2039993)) (lf 136348770959400)))) (node (node (node (node (lf 1335435) (lf 123151745236999) (lf 1335435) (lf 1335435)) (node (lf 10994520700901422022666) (lf 1117012562409111592) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449747535) (lf 137998105100300) (lf 7449747535) (lf 7449747535)) (node (lf 1941725) (lf 936849888300892192) (lf 1941725) (lf 1941725))) (node (node (lf 918813498284261508) (lf 7527172385566955733016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 1026932871938015284) (lf 12282388643) (lf 12282388643)) (node (lf 51133398212635) (lf 1130507971080994852) (lf 51133398212635) (lf 51133398212635)) (lf 3277089)) (node (node (lf 116558232961156) (lf 123157516910646) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 1035947767908483130) (lf 1581121) (lf 1581121)) (node (lf 1603345245797105732) (lf 16845832286) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391821)) (node (node (lf 106113677910169) (lf 15435907174) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630151028807) (lf 9371981937213971415130) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040730801) (lf 882806691161735176) (lf 16040730801) (lf 16040730801)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1008918476045942860) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 1116987273641361452) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 101165002874900) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249067257) (lf 936838887815823396) (lf 17249067257) (lf 17249067257))) (node (node (lf 1433759) (lf 1116976278525526040) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1103486373450989606) (lf 6510321741) (lf 6510321741)) (lf 3457325)) (node (node (lf 12416393365) (lf 17046683706) (lf 12416393365) (lf 12416393365)) (node (lf 141300197695665) (lf 8412634137495366893632) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 134703328510020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 16845283398) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987)) (lf 475143))) (node (node (node (lf 22541666164741) (lf 139646433312779) (lf 22541666164741) (lf 22541666164741)) (node (lf 8707709976289488437388) (lf 8043699245025388494892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12470404363979179180050) (lf 137999044624410) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3318163) (lf 855785096081817648) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 11543150636) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 8486403093894271664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130507971483648042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473719)) (node (node (lf 1269787) (lf 13422641224) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9150566955237920948296) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 1130534361910591562) (lf 61030076801067) (lf 61030076801067)) (lf 3408231)) (node (node (lf 55528894341157) (lf 1035927976698888232) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 138001058430984) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523817079) (lf 936849886958714892) (lf 8523817079) (lf 8523817079)) (lf 15435874315))) (node (node (node (lf 352267) (lf 136349643374616) (lf 352267) (lf 352267)) (node (lf 11215908654132547092496) (lf 1144014369366392884) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1843401) (lf 1130511269347491872) (lf 1843401) (lf 1843401)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 1220755) (lf 13422362676) (lf 1220755) (lf 1220755)) (node (lf 11732696719620923932702) (lf 981890277923356730) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1153045214430625952) (lf 1130514568956166192) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522881)) (node (node (lf 6375858207) (lf 136353669906516) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 9372062994310682837068) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324303) (lf 7674512142180183867400) (lf 69826438324303) (lf 69826438324303)) (lf 3252619)) (node (node (lf 10847144912192706764806) (lf 1035937872303685672) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 112713566560397) (lf 666609718919331852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 1071957876316946452) (lf 1007707) (lf 1007707)) (lf 954857688331354156))))))
set_option maxRecDepth 524288 in
private def p34100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7418c8f49855a0c7c7c44f439da209fa764ccd71e92342476486651efe0904676807f00b2180c6b38f23015e1a1c32b86a71e620ab47a14ec98cca3dfc7a48d0904820c5c2e485cb039e3d9464680831e52034406c8bf91aca01040c58ec89e873d0c18a4ec984ca180c2e4831d018a10b41dc806f06c6048c7644f49862e32d466b81b71efe020c332822f0c1e182c13b825704d608b40118f5118ce01f47a48f4701ae32347ab8d229e933c8c6b34f4780b2180c0578f2f0d0e0c7c32b83150d4e0ab40fd431783160c5a32dcf4b0d450c5e7bf86650492342432d8bf91e8e0c5c1088f48862f3dfc7a382ad0cb62fe402b8665048633b418b86510d463cc47a4c2c919ad0c5e7a48f7f0cca0924684865b17f2034c18b8c8d0cde3e127a4c317191a3ca40d483171e913d1e18b8c8d0c063d1c18a4f8580ae04c409d8067005e313232dc317191a3dfc0258eb71a450c5e18b8bf91f16057469143179efe19947c2826f19ae09246848603062e0c5418f865a9f173dfc0258f2900dd3e2613f8ed103f53e1e3c786a29f0b06347bf86650492183c304860306323d541a64f838f221a4a7bfc6651efa09943018f7f1f03062c18c4f7f8cca3d0c7bec60f0c163dee12d825f010e09ac7bb4f298cca183c3058603016202cc05a8319051a3ca412d8f7984be3dde0df822c9e5319940598603016a0c641468d09063e3c7c05b80b1045e183c30486050132038c06f80dd07be3594646834d17f2357c79982bf00ae020466b82111e513dd61ff83fb1aa635146b28351075a3dc46b34f738f1e1c227b8c41b00b605f47b7c0af0d0e195c38683a09edb059c7b5c0af1ed31a4c7b3c7910d093d960c2860304ca3d8e19883188ccb19946914f618d32066278cc60f0c12180c78c4f5f8fca08743e14f5d8c060c64062831f082e3d6e0cb80af1e561a627a7c31d04ca0d32332c6031e9e1994684832d06323d6605982949eaf180c0c2832f063119960f98ced0cca08c465a8233185a012c041809d05823c7a7aac18b0c063d4e160831c9ea306247864f4f8cca07cc67680b5017609946848231046632d46168f4d8096027232dc65b026204cc62686c981fe04ba32dc21101ae3ccc0cb869f0cb61b241424f4b8f1e19ba332cf4d1a460cb4684818b1186199430181eb196a083466b8f4b057e0c727a6c18b0c060c647a5c8c30cca09bc1328cd71a1208340f58cb49e9332347a3c32f1a453d163d1877a9e870cb469141f3810e07ca7a0c3fb07bd3cfe32f86aa9e7b055c020806e9e771e943b3c7970ecd3ce635580af0cbe1a2a0f9c26b045107ae0f5801903e53cde30182c1065e0c5279ac60502e13cce0b9860502ea319c0b8c08502e13cc60dd81fa82e304140b84f2f84fe3cb605786c31e571e3c3414f2981b609fc36186510d0602bc20d8d529e4f128c4764f2580920272791c4271aa53c865378cb49e3f180c78bc0b3016a0c72539c26f14df06f410147a788e60472332c6650bee348a3b0c26f0ccf06f410246658aae199c3018a7714e617e41778a5b1e3e2fe44df854b14de14242f28f170ec219943d386309e2f14f478b853e9e3f19b430786090c063c7a333c6030bf20bbc78a86670bc2152c5384f1f80ea01cc0ae815901663c6605a80e714bb0d3418c466d8c1617242e18045008e14ca333c2ef0bf23c54301855714ba29d430586090bda1e043c4866d0cce1d7438a854b138229c4284853d0a7e3c5c5fc8f19086a0eb42d58d451e3b039c78dc04700e53c665fc860b0b92170c6b283b501d20d9403980450a653c5e1d882111aca16a46844f158bbe18c4789ce930bd93c4600d802703d13c3e02383b88f271e4c3034f0d8c0a02140b84e958bbe3a5218bc2c11a450c5618b80bf06291b8630182730b2a030418c46398c82161c31c466b8cd61b8277bc2e50dc619b43c085ee8cd33bdc37141c9838e07242e745f188d21cd42f886690f153c2e2f085ec9e13177c77d4f078f063c163cb86ce9e071e1433286fb06453c0621a85aa8def19b437b4eff8bce18ca77ec19306491b663d186d89df717ec3194ef98f423bde3d186cc9d8b0a9c368c6071d8a1b4277ac56f0c493bce14c81f905653bc622885aa8e631e1c3984eef8c0618e2347c6690d1d3bb607582949dcf3b9c2e74eeb8f0e1b42774c293051603122cbc5970c493b9e01180250a313b9626785730716102a771c4ed1dc31e143c387489dbf005c01283949dbb039c0374edb878e01d276cc1ab030a0d1276bc13b1dab03fc08b4ed385023b46351878f0d853b3e30186451d9b0bac3124ecb816e03040d54ec9817a00a2763c6070eaa3b163c38798838707040e185ce9d8717dc760c15b09293afe0768159078601c275ec0e50306050c0d44ebb899a104275cc0e50306050c0d54eb781ca055c0374eb581ca0564759c3bd00e106ce2668414835b06cc05981ac9d630f140394eaf817e06ba756c603166d3aae07380729d530efc0394ea78e123a963c7872289fb13f427b86249d472fb42518bf49d4302241ae8ea0877303a41dc80729d430fdc21683da9d3f1e8c3c94e9d84da08a274dc5d10bde148474cc7830ea71e5c3a94e97899a189274ac5ef0c623a4e3c08e918f461e822fac5d10be93a3e2e885e30be13a36300829d05e20b8a745c1c504d2082a2f6c5d10bd9) (ReplayFast.packedGroup 6 0xa92812c603176618145d084d309062eb2811c603063e0c5480f47858f0e1e12810c68b015d407e8088c5aa03b404462c472f8f2e1cba5a4c5d705360a9a568c22d19bd29d618f8b4915a23ab252bc603149e29d417a8a56a0370cb462c4b498c06406c17882fb1691406e3018afb05ea2b5a37bc2e506461bdc3714ad185ee2b4280cc44d0b55405e14d82a4a02b34b42128d34a027062418e5011830e3cd2805c0850c0a04040b74f19853a0bec1724f0981be3c923d0c7a30f423c220fac1f5118526f662a856118c107d613b89bd1f4207d465e820d0422326c5ef900b0166039478c500b84ee18243058fa90b553d5e072814300dd26f60fa82770c1e180c304827303160c641a68f57118632f4106821119362f7c02281431379401e7518bc89f2b058426d8c649eaf09cc7ca4f53885e03127a8c357002507d613b81f500f209cc7aa4f27808626f22bec42719910b4e06e8f9085a304047a841f585de15f42bc81f505a20b4a769c5d7200d0b4e2fc860311be23dc47a85d71d290b4630182d305a20c520fac1f50afa09cc4de80170fdd26f6301806f00ea02dc2a8859483eb07d400b87ef0afa09cc30189bc83eb15f4139860303ea26f60c5831d059a0c620fac1f50fdf062c80546658c06165420b8f9c83eb15f41398f571fca19940fa805903e618143018023003a00943f780b3018216541f18535031202747cc81e9188e3c9c30289b7137a3cb41e68ed28fdf009400e80230afa09cc7ab8fe50cca07d402c81f30c0a180c18c831f03d2311c4db89bd0fde3cbc20b83cd0b2a0f8c29a8ed319cd19962be82730c0605cc7a9457d8afa4034332500f885a16aa806c1732012005c0a4900b858204ba804c14905823c7c037500785363fca332c3170afa3cdc0b98f350cca40160be8175191519960fa85c9179208442a486648afb15f418b5003844240060578f670d693f8603f80591f3a0a0c2bf86c304421ace3c786b2911322247f08c109fff182c3048f009ffb03740374edb808a3b6a32bc0e9078a01da328c059015e1a1c32b86a70d0619443618ffc9e8f021c1358229045a08bc0da8f469ffb180c79882ad062a0c7c1424ffb8c0a0f7c7f383e5005a023a7fcc1bb0a7608027efc0591e6207fc29d8ce49eb73e7c7984f4b8efe1a9a79ec0d3019a2f12623c20d04222f42444c2370466324a2bec60303160b0479b83151e3e0c7418f80bb018609ac2be80d7019a3f9460380410d3b0524037457d9e6a3e642be8c710d3a04bc00b80ff00de30e45eb82110266218a34ec131029204fc5eb8c39032e3cf4339c69d0b031dfc339457d9e6a160462788890262052409f8bc90afa30bc7a58f3c91133cd4302812f002e009407f806f07c630bc5e48c61042204cc2b088888b0318142c0812f002e009407f806f07c615f4328866f0d323fec7ad8bc71ff2311a7adcfdf1eb53fee5e68c851ff308442b088d89fbf18140998bed0ac23a8c4c44f5b9e7a065c5e645818262052409f857d0ca219bc34c8197179a3cf4618457d80b2180c34186a3015e10a45f582111f6a15f42c08a2e9e7b01641088fde80f30c5c7d086031fea3cf403c818b1e6a0b0479b8c53062a0c74637831f0176030c1358175196e3fe4097813102922f5402b8f5a9ff33cd46298605004a0f8c665856113123ec62518cd280f301e403e807f18a632dc0c48fb09e7b031c06b8f3d18dd3fde2b08cca9feb10a46644f3d81a603345ea8f3d181d3fce152866905c93fc63d186e29fdf03b47f6c4fb03613fae06980cd1f2e3d045e24fe981820c727f3c60501120f7c60f83fb1a953f9606b80d317993f8e2eb82a51e0e17ba7f0c23118153f7e01780669fbb332c29d8d469fb71e4433e4f2d9e5a0a027eccccf1e82303a7ebc2ad1e613f566298fd38a76317a74fc5c10c0e3a7c3bd4f458a4217047a287509fa31e4435a4f9f9f3e1a9a769cccb17da3ed40698ed29f9f05d47e6c0af011e3f2e341878f0cf53f2602680a09f23020c7c84f41885a3d027e3c4250852351a7cdc7130cc702bc331868c8cbf1a8c35586510cbe19bc3888f9a9f8b195c7e1c687015d3f0605786830d0e194432b866f0e1a3e6e7cd806a9f7f1dfc3864fbd8d561d0c3884fbb80b2016c6644fb9836a08b27dbcc8b1e6e347a7dac1bb03f93d0604186051e813ece29d83a29f633c34135802304593ebe02c81fb1e6206d466c826b04593eb62148cfc9f5715841ab84a307a93e867d0860f0c12180c7d5834d05920c527d5c26f0c0606147c94fa9808a3ac27d3cf3518b13e96021806e9f47022421680c49f4309bc30182bf03160c72793c6051822324c62a8ce719d608dc7934f9f8efe1a1a7cec0af0d160a0c365c65f0d953e6e00383a29f3301f403f8c549f2f036c0698bf09f2b180c0c58f9385920c72792c0831e493e46020809c9f1f04c40374f2b80ce02bc795866e9f1b09bc15f82029eff1dcc34a4a5d8c1e182430180b301be29724f6c603043a27cc2bd89ec8ccb180c4de89c10af626ea18bc60f0c1619947bf8083062e3b241378f8d04ae07141164f8d9d923ca46914f8b8a6a0ea2794c603065a0afc18a4ec9862e32d47bf8f2919ae3b241078bf91f0b0104799c3c700e53b2618b8cb519ae06dc02c8665045e183c30586031d92029c0b98f33191a3d94684825704d6)) (q (ReplayFast.packedGroup 6 0x4c464b867d19ea0cbc16d467d80ae1c4c61d90110cfa315a540c3f1125d19f607a82ef02620b6c16b831f055a19f460990251f1a1a5a33ec17b01ea01f417786971f1a021c0df822b045a08bc136808d1a1219f47d690228d2f05ec03e86968e27013c76b45f3837e096a1bdc261196d08565408cbd042a04c4168c0ff0fdd085610a8c0f00f62a048058c53197a0b44085805f00c6019409885eb00ae183c30485f318de1c4c1bd8a8986920b6a389c07b197a0b440578fcf0d0e0f943bf870d19920e841a78351198a014423983bb072917ce2e8818d026a1a443808cc919a61e3421385f3015e178434683a70e0f1bd438942d185a233040bd8ff285a30b4462981751e6e31ba10aca81197a402c629821502ea05ec6378f3719810de6041824104510856540900b18a632f409885eb0c060de43838c8f204a0b6c16b8cb70582330461b82df04ee08545444707a016314c03e806300ca015c1098cb906f602bc341878f0e460dec0708049010616a4667843b07ca027a1bcca812016314c03e8049010632f402f806300ca04c42f5805705b60b5c18f82ad0582330461b80ff023a11842398cc50e0e076c1bc87050f221a14057837b9fea167466b43798c0a0de41bd834f06a60f941f08cca8e0f038413b8083191e0854124830103d60284377851b07ca1dfc383837a986f012430786091dae0d22540ccbd00be018c03281310bd6015c61b9009026631bc8088f3718a6330403e817b15020b6c16b831f067a0ab465c8213191e3f348128cb705be1a5e17e81650de61d0c34b4fcd98a601f4607902707823f3466750278ba2180c4b1892d11823c1c80b4a8180ca2a048134fcd8776331466483f108363f327e5cfcb015d409e607860d0c1623fc1dd83c1198a105466783f112012a0661b901118a604cc6378f37198205ec03e806300ca04c402b900d1972084c64782db05ae0c7c1569025196e0b7c54082fd07821bcc6678cc90e86106c81050258096090c0df81e8a0471e4480dc685015d3da616f80af1ed20592806c33d05b53a96057843f1d4a1a0a804c0f51fe740446294f8d99b20b7c67a4f81810e2e9a7a6c087047a08aa339c673032d3c9e147825a9def06f47c64c2f80ae032404680691777160433f4ab385be087a522c07f043d085610a88c18ba22aca10ac2150f1122ee13c83268dcb0bd419146cf8c1e182c12f825d0d63098411642158ef21ac410a466da022170a319c7970dc9170e31988d90cda315c2e188bb1791170e367866d0b8630bc304860b008601bc05a80e91e4e16aa45dcc5904222eea367c5c3185e055462c466d8b8630bc336804301ce054c037466d979219b480d866d0b8630bc52280ff11b23bdc629820f117519b631988c10d9e04c477b85cb0cda0b2a769c72b0dea1a02460c60304ca3e02367c5c3185e316c0a086030d9d22ee628804f022d1bde07082490529170e2e18c5902b622ec62c86330b860b342fc8603121a25344d3893b05360bd437b48bb989e18cc2e18c59059a23642fc890d129a24ec1908ed318b6083415f8c52913b020c07082491e99225e7b28c5691271e1437d46638cc61caa367c8c1112e0bd444e45c38b863164336c5f705b5170e31988d918b21b3c5e4866d1126170c62888bb1fc3039c78c48bb8c1e18247f0466d8d9e2f2462c863311b2183c30488bb0b8631440ed866d1fc3315c1068c53057e0d247d3c0e51e330f1c03b466d81ce01bc33689988b871b3c5e48c59021640242e148bb8d9e2f2462c85f9112e3bdc62988bb18a23b4c17785c2917723640ed820d1176315c3368edc9def31641618632974f0714134822c8b87183c30485c31d6e3b741a446cf8c6631641678bb511b2180c5d388c1112e224c45f86cf0f2e1e0c55946cf85362ed431988d90d9e0a941078bbb8586314a5d3c133189e0b0c19e8c530422315a2e1c10b0c1a170c0298475174b24345cbc87d021e25f257dc3af18b92be613182028bdf17bc56bc6070f061e5c3ca4ac78ef21ac2319c9250c6624ec17d8603134d2b163b98688957317dc16b4a7d81663e92522c60f0c1204fc09d83468be3174422d84b90be1205e1318a6e8e733b8427746338c6624ea371c603065a0c52319c5f90c661b8c0e88ed314f91b8e3718603204618cc55c873903120c741358ad7065a236430785f90c16095c53e8a450bae0a6c0ea8ff28e732b5c196832f1e3e205c3018afb11b2315c7aa826b04de09cc62a80790376083439c8c5095731b8c62c81891f4d1b8e686863314fa2eec319860315f617e414d82e50dc61e8c3c08ab30bee2be2559c5df0bdd1ce618b8c4f18ae315406b8211179240340228fe1045e08cc04e8c0280f301e465c46eb8f2e1ce2319cac70bce0a7446c85f91e322acc2eb82e50dc61b9c37587a30f0e1c0436686dd0f560a9415981db041e07e455c8bb10c66409416b8d0d17be3c7c336806e957317e477f8ab90a9a18145ce84d309022e9a55cc605172e134c2408ba495672b1c78c8ac50bf22acc77f8ef70f492ace3028ab309a6120455c4f198bce17e42e885ef0f063bde3cb86e51e312b1e14e85f90c062b1c5d985d10bc63bda804cc2f065e313c0998bc9008a4022563c29d0c062b1c2eb860311b217e417286e30f461b342fb8d0d18b2062418e826f04ca2b1c65e8cf1041a) (ReplayFast.packedGroup 6 0x4c41568ab91a45306e8088c6700fa05cc02b8f23015e1a143c88693018202e430282df02ca05a400780030946357c1ef83e31aa60f941ae8fcf1a8a30b41d78f411ee2359241bd0430316404441b8cd31a66319460d8ceb05be3d347e9c4291a9d3d3660d8ceb03764044632807d02e6030405c80570c0a02bc34286870f221dfc35a870d044a15846ad83e31a9e0d3c1ae853b18ff3d346a04c1ba022319403e8173018202fc05c80570c0a08b401381b5037e0f8c6588d5b041e109479c853b1a9d20de8218183031605cc02b860f0c0a180c304842b1fa60d2460d883700fa02bc343877f0e1a31fc8058c6f1982332c65c862d2071402e05f905120160844107867ca0a31824307818b03060d2405f80b90c0a180c0da81b715a208b433e862d18e2339c81cc32109462d12805c42b02e6015c03e80af0d0e1dfc35386830f1e1b0c304860f0316060c1a481fb055a4144316900b207232142518acca0a302fc05c8cdf19ea08a4827c22f0501402e31690390642402c566503980fa10ac3028603168a40e4805c4a319fd20de304860f0316060c1a4842b202205cc3018c5318b6313c62b862d04220c8441b90389837062c0c18fd3085640440b9807f1836314c62d8c4f18ae084419090389fa710ac821901102e6030405c80570c0a402c3368c531fa63e644de80af07c61a1c7ea8c5f069e0d743bf8c5d0e1a3d327e9d01102e602fc05c8057045a0de461a81b51806314403d820f1fa63ce2805c42b208605cc02b807d015e1a1c3bf870d183631fc34487730e7e1a0c3c7867b031602fc05c90510c5a413c2518ce704520de4117900b1841414603e80bf0172337c1148379045e402c60b504f82e6138a81fc62d0946138a7d9c6050c06337c673862d09462e7a63fc0c1017e02e402b860507c6009c1a7835d045a338c65b904b19c9306e215904302e6015c03e80af0d121dcc37886870efe1a9c38686850f221c6434986830f1e19ec0c1818b018202e430285c9207e0f7c1f1854907ca0d3c7d9835d086a3d0463f904d18363fea826c07d198a303c019808e983701f402b853b1f6a0e8c03083af1f9e306a63fc05718de320c63f904b8a763d327d9c0b9018218140c58183085605cc02b807d015e1a143c886930e321a243b986f1207e0f8c1a786870efe1c348258c6f1912320c1d88fb2a097060c304860d09fe02e430280c1031610ac0b9805700fa02bc34287910d261c6434487730de240fc1ef83e50d061e3c391867b0c06412c31682df16662ca42748ffb0a76333a825cd311a5613a41d88438a07f01f42158173209234b42518561207d412630285f90c0618b416f8b2506062cdc25184a10932157c6658bc1208f0ac4822c2af1d3d4106302904118f5410e0c1818b202202fc30280d101a6032406a8c4f18f6322c6468c73180e32241bc8f4118e2410664282df0ac2128c5904f399e7207f281fc3d5207b003c0b3503b8ac2337a81cc05701a630da81bc0c1017e180c2ca853503fa3b467688284a06b0a3c0f95033845a31c2818c7970efa1702817c1bb05be08bc10f502d85ea24a2566c6050c062b3417882f716492b56302860315aa2d1417d8afea057015c107803100cd40a616f82fca04f030405f86030a9e1652363c5810d8d2b4605f80b9036a06ec5685023845e402e016808ca01314d42ca4ff399da30d465a4fcd8856323c7914f9f8d1202ba7bbc32105093d9e05f8a6e9e430ab405f8f209e9b0ebc1d14f378a6a0812678c4e9087d323e06080bf0c06312e2a38594988710ac7914af19f3e07fa566c6050c062bc417a8acc98771dcc3784c398b3a323261bc0af15131a0c3c786c305091bbe18f822f0529085621180ae80bf18142e5813100ca018c10a8211041e017c64d8cf1186a337437780bb017e030c13282671a1a0b2c691901d025e0b7c0118017004a0f8c68b81e90ac20a1c53aca7516051bbe61a8cdd037601fc09880570b961bbc63c8f6501d634341658a889863004c0578f670ca52a2603f8183203a04bc0bd82df0046007400b80c5082e07a4057822f15031a2c10f86bb8e861aea377c057203a05d468f8d13084e02bc343877f0e1a0e9c29d859d1a4519f664b8cd90603021c7bb405f842a084409885eb0c1e182402f830118e604cc61d82d115110c062f5821500be083c180867d0de6327a33ec1310cfa04cc37786f385821b8a377c6ef188519f60988c7b065a0b6a180c5eb042a017c10780650c1a182c180813318d6404461a8c4f18e2227416f8c07125a0eec1e08c7f082a2a0464443018bd604c416d867d0bd6085402f813106021bbc61843018cfa17ac10a80630262015c16b82ad06021bbc6254301a02230d47cc8177063e30dc1808c390ddf013c76a430183761bbc17e830105be18b42ce8c668ddf180c37786f30efe1d0c353868b040202bc29a842b1e46099c2ca4c37986a0c7c0bb84171f3202bc34487730de20bf4180862d0b3a1c4e3898c66986b06fc7a6467d8bd6085402f820f00c601940988057186a31ac0bb901101fe3144658867d055a0b6c18f807d186e1bcc3a1868b015e10ac2ce8f22986f0c04316859d196919f6658901118a201f4302812f017203046528427015e1a1c3bf870d07420d3c1ab83e31951017e107821100be018c098900d0cf91c4e16f8cec8cfb))) (q (q (ReplayFast.packedGroup 6 0x34c06480d50afa315c6018c631e82167c821505199fa167c6a550418b5233fa819c0d51ac6034c2d48d068afb060c2be4fcd98523d046b14fab985a3d046b24f219a6634c460b84a31f9930e66758c1119d2128c7a08ce68afb20dc06980d10afa31cc61c8f2918f130e641b80d10192301c06a8c891e8215f47c08c71187232348208c8a987320dc0688c38906f40447908c5f0afa20dc7908fab1f0233948088f9902e6015c0c58d2b05be02bc34287910d261ad48198165001a087c1178d4f202215f47c08f9902e6015c05786890ee61bc47908837016602fc6a9862d20a20bfa7d5cfab20ab310c6a74fab8b3e353c20e8d4a9e4340442be8f811f3205cc02b8f211f56415c0574faba0aa3c8481990110afa3e047cc817300ae062c6998cdf1a6a02bc34287910e32418c7d58d2ca0c740442be8f811f323c840b9805720aa02bc06080bf01721814830c3e31e460d74693505d8c5a138a82ac57d20223e047cc8f2102e6015c05790570306415282bcf21206615f480880c1017e02e4302904307c63c8c1ae8c5ca0ab415c808857d1f023e64790817300ae40cc05786890ee61cfc82a8ced19d231c482e8ceb0c5a13a426f5055a0ae40442be8f811f323c840b98057015e1a243b986f10d0a1e4435a8693106e02cc05f860d0c120b7c3778165001e003410f822f20aa0eac1d88d3d20a6153c27f906101ea3122830c47320bf050424a505da0ae40442be8f811f323c840b98057015e1a0c3c78723018202e43028ce918e20ec467584a309d2339c21c905b87ca0f7a82cc54b03dd415e2d48836a0ab40442be8f811f323c840b98057015e1a243b986f10d0e1dfc3868837016602fc1d1853520a7082414a82ad063e0bf2377c057015e1a243b986f10d0e1dfc38686850f221ad41d78351074614d41028209036a0ab410f86ef05f9414618f8294a08715f47c090111f8319b44de8c669ecf15841ea4f378c0a180c31684a313193c8e343877f0e1a0d3c0138057075e3cdc1d14f21a06610a42138d669d4b1a340574c8f89d23a9263fcf291a3d2c0e2c08726906f15f441b8b031f4233d2581c57d106e2c0c7d68c8f1a110f3e16f800f002205ac1e78224960740442be8f811f3205cc02b80af0d121dcc3789011106e315c2be8173018202fc05c8c8f1a12341c7c08cd905be1814301862d164a0c0c25182ad19fe0f8c0138202906f15f464788369573015c7e04a599f360e9a41bc8370afa3e8452c8ab90afa3e047d0883720223e640b980570c1e180c3048f21208602bc0c18687189e31c41a4877f05be2c1c581870d0ac231fa790d0110afa3e047cc817300ae33b43898d671e4602bc34186890f1e1dcc36186f105fa3c84109823104fd2ae641b8ab903063232756c3a1075e351255cc057202215f441b8fa11f0229647cc8173018202e43028ab91d5a158482180af0d0e1dfc3868c7f1ece31841f18c5f15f70d3c1ae8afb074131fe821862d0af6030405c80570c0a356c1f18d4f069e0d7463f504388563f4a7b3c2df106e40442be8f811f3205cc02b80af0d121dcc3788303055a060c7c0860f0c06182c7b38c6b04ae3f1e1188a5295733e642e18ab91d5b060c6384ab982e60b7c756862d15721ad43c886851fa602ba55cc22304f227ba52cc18318f520de0c690110afa3e047cc817300ae183c304860b157240cc7d085ab069220dc117825b1e82295c7ce83211a65295e7e38d530842357a41bd0110afa3e047cc817300ae34cc6758a57046220da52bc6030642291c52b8f9d14b215fc63350398d0602ba41bc57d196220dc68f4fcd9e8234b2523c32105be291a55cc57d1f9a40442be8f811f3205cc05f805720663e8405786890ee61bc481c821315720c847ce822f208632d46288c930c5a0b7c17f5043837a08142a581ea95732ae464f5039815e1a0c3c786c31f02198c7bb81bd04060b0c6865033991e15f255ccd0d106f0b0c7b34663815e3cb4341878f0d863ddc66f8231193d15f68088173017e02e402b860f0c1a18240c58183106e198c6298c6f1982334c2be807d01a22ae41a48cb906423e7411782290b3632dc27f8ccf18370b7c2748b009573167441b4663817e20dc0c180b900ae2ae43318c8b01a240cc2ce8d07064240dc0da81bb183540ce3318837042216746834c1b845a33aa331c0c1017e180c41b85950a6a060c80881730172015c3028c1b0cc6313c0688a89201608b401381b507c63ce40408c60a0173e6462a81bb1e712a262138c5e8cc7306c06080bf0c0620dc2ca8535030605cc02b807d0cc62a2461c8f39084e320a61cc0d301aa31cc2cf8c88951302fc05c81b5037640ca331c0d100fa306c55c883702e6015c2ce8c390cc602bc1908a88987302fc05c842719fa0c8481b81b5037608b46724c1b906e15e40c1821118721674068859b0cc610746814663a02220dc7a6807d030615e461c817300ae198c60d4f4d8b3a315a61ccc3918e5306e41b859d0b3633f468184e9076210fa568c2df16352ae606080bf0c0620dc2ca85350306062c0b98057203e31ec5688d3300fa034460d8f3904222ae260dc4271a552ae62ce8cf4906f410c0c1818b202205cc05f80b900ae20dc66b8c67191a34d46b38f2300fa02bc34186870f1e1dfc33786a7183633b411681b5037e32d4107902b03f6) (ReplayFast.packedGroup 6 0x3212416cce70c060b7c316882d018a03bc83c4fed8446128c7538c4302fa01f402b8fed015e034c8204fed8446128c8238ce71d4e15f430186870efe1a9c7f68d2d063a0c641568fc90592332a7f6c6890ee61bc405b8d5f02fa0b7c31682ff063e16a467f8321190a345c0a28feca093357c2e486032101411e11184a31abe310c0be807d20fe034c0648cff06f23082753c2230946310c0be807d00ae355c06a9047015e1a243b986f12092339c7538d2d04de0994842cccb19fe420e10886509d4f18243058ea704c616aa753c4a31d4e357a840c5491fba2cca824c6090c1609842d550478946355c06a82231abe12642508c4302fa01f42be80570c06412483f8ce7015e1a1434386890f221dfc3b986b50d4e1bc45e090471f2634b2823cd5f0c06182430582df0c5a20b40628b2901d616aa594cd570c1a180c30484ff190a13a45944bc18afa180c6658bc11a5a0c7418c82ad1f912f0666581bb178205f403e85f905be18b411283030abe411a83fc057010e2e9c1168ccb036a06fc654820f1fba3ce2824c22308653f2602b8f310422345c1968cfe9d4f05f48244a5d8262198e156812e844701f42be80570c0a29743318223011210c41ef906907c6353c1f28ceb069e0d746a08033075e3a9c6b18f41185203247e4826704e2341c66982330376084410f806b0b021ada7e4c43120e13a9e03e805701aa106c3fe826704e209cc6838cd31a6608440bd88368ffb106c06a86030b2a14d421d8ea720cd088e2cd86631ab6127c2528bc314ba01f402b85f91ac6035420c822304ce09c4139826d1a0e334c6998ceb042206ec0bd80af0d0a1a1c3c8877f0d6a1a9c1128f310ac6411a111c6631ac603542be80570c06088c3fe8ceb1f9205ec0ba8d3319160c7418c8f65055a0b2418f8d0719a641ee1088ed09f93180c2ca85350cc6356c7e48d4f20c7106402b835720c5419e02b906387620e8a3fec66314ba021c5d3822d19a606fc3fe8cb08447198c6ad8d630446419c6994ed19da23cc2821c32d1a3d3f266ad841901aa01f402b8f9a8447198c6a783b1016e02f420c80d514ba01f402b817b1a7a33ac05786830d0a1e3c3c887230d6a10ec1f283cb07ce0fac1118d4118523f161178fc89a7b015c5d3822d19a606fc8218cb08cc7166c3314cf980ae109c7e28b0a998b034c0648c129617015c38686a707460ebc6628cf9037608440fe46638cc609cc06180bb094618145858d2b1a5a34c483f83e29617198c1388267018602ec24c84a1094605f452e807d00ae18148318b0b07be0f8c1f2834f06ba41bc6678d031a9634f410880d3084e00cc1d78837906e02ba837c17d00fa015c06a841d1ee202bc69c8683076641b63c7872308752c461d78ab89617015c2fc8bc11aae33fc66580d5083a06ec10880af1e721a1434387910efe1ad4353822503f6142482346638b36198c52e857d0c1a181430186090c1641ec840859520de02241ef83e3004e006c1ae80c5082a037c04c80e109fe152c2a881ed20da2c2c1d883af1a792c2e3018b1109a62c2a837c663094641ba840c663094610c4837507d9eca33fa83dc4a302fa01f4302907b20fa022483483e319d2339483fc34f1ee141f62be86031a5a355c673831901aa10740438ba70452332c1478cff04223d1a83dc0bd0862339c5d3822d199606fc65487fd841e2322331c4a314ba15f4307860b0cc610bc2cf906b20e2339c67f9079018a020c610825b04661ff283cccff19ce0bbc30786090c1603b40718c85069241ce610825b148f08cc52350718c0a022483883dea0d7183c3058087045208b406281bf20d5198e177817d14ba01f42be80570c1a1814301860b20c6086c839808908620f7c1f180c50b2a009c00d834f06ba031c20a80df013203842a3854b03da41e46a58cc9190633f420e82110cc541e60be807d00ae109c7b88cad199e3224681820f0cc541de20e907580ae0ec41d3507380fa128c6ab80d502fa015c20e80af0d0e1dfc38686850f221a4c6a383b102ca419600783a0a0c7128c0be807d20e641a4672906520c541ce6ab841d20ae351a836cd2b194a33f47a8c23103e929760b1816114ba3d44699827320cf3d5468f4f5180fa15f4307860b05be33ac043826d045241a41168d5b036a06fc65880311ea2358c217906c9ea3015c06a8419015e1a143c886531ea2353a52ec59b20ce41cc69582730afa180c18c8f5509461834302860b20de022421883df07c603141ae829314ba1052839c59b0946419c30686050c1641bc044843107be0f8c1a7835d082a022c83982731ee23c82839c60b094641bc044860508620f7c30683e306ba10541a7857d018a03847b88d311eaa2972837cd2d04e641ba838c451018941be7aa8d16a0cf128c16f906719ca41a46a3506d818a167c835c0e304bd41a6043826d045a009c302843107c5419e16f816120c6166c832c427094601f42be860d0c0a182c82b808908620f7c1f1834f06ba105406f8f71018a09b4674505780ae339c6ab8087174e09b406a9056a0c7166c21384a300fa1834302860b20c6022421883df07c6009c1a7835d082a022c7b88c3904da08b27b8c07d01aa0ec47b8506380ae32146738d5701a2021c5d3826d20af08b41d88ccb037e32a4821c0af041e00c441bc6870b0201aa2bed011106e)) (q (ReplayFast.packedGroup 6 0x15c3ba419b8afa098c7b8807d02fa066c6988f291a35066e1318057015e1a0c3c786990afa066c02b8899815e1a0c3c787230d0e1dfc38680890eeb18141d8843b07ca0e841a783e085ff05f403e82df05fe098c83f80890c0a0bfc06183e3004e098c6218057015e2ccc344868b0c5a1dcc3a186f10eea0c0c2c282ad0a6a081a17fc2ff019203547d5862d01aa15f404480c7018a10b40688c890c0627cc031889902b6346a17fc57d05fe41c483e4b339886015c05786830f1e19ec304860b1a123c0404486051f563594588c233085a2c2e82d904085ff310c02b80af0d161d0c3ba86890ee61bc417f862d06060ab4585858485ff15f47b88c4300ae02bc34487730de21a1c3bf870d0d061e3c3918d531aca2c4418182ad05fe2c2e29a820885ff015c05786870efe1c3483b4275812620b411182ff04ea2c2c06980c901aa3c841328ffa9617088c416809305fe09d461c80890c0a030c1f1835d069e310c0be807d00ae02bc343877f0e1a2c2c1328f7519f214ec03c4b0b844630e402b8d2b1982412c69342758112181406183e306ba0d3c1ef83e50b92152410d8c4302fa01f402b860305de0b7c13a8b0b015e032406a8fe71f5618b4599853b1fb12c2e2e4854902fa180c34487730de22c2c3168303166641bc4f981f90b52333a585c6870efe1c3462180571d5a354a17fc82d0afa0bfc58580d101a6032406a8f211ff634d67b88f6519112c2e049822305fe30e4302882d0112310c0be807d00ae02bc34186870f1e1dfc33d86a71e463dd48408d351e823a8421683df07c60f941a78b0b0a764132840cc4300fa05f461c8057015e1a1c3bf870d210214ec83b5081998201e603c8cbc9eeb34ac664908319f93c8e1118c4300fa05f404982ff1872015c05786870efe1a9c416857d1ee2420403e817d00ae02bc7ba8f22a10334d46a54f758d061e3c34c857d1eea066e695819b1eca13a46414f238afa180c6608f2306313dd6343877f0e1a14ec83a4f718112420269ac57d00ae180c6678d31037614ec18e82ad0401066e3018d2b06323d9418f819b19050bfe111882d0b921524049817d00fa15f430182df1eea18b4599907105fe035469a42ff8c5a1824305857d20e216ac6218057015e1a0c344878f0ee61c8c378830305fe0c7c7b85071885a41c27b8c605011215f4306860b1ee20f7c1f180c520e242161ae80e108293dc631686030b9215245998c43016e10b47b8853b210a333a7b8c6031ee23322842c57d0a760ec421f8cf109ca31bc0a381b09eeb3dd406480d51f553dd666b81bb0c0a17242a480891886015c05786830d0a1a1c344878f0f221dfc3b9866f0e461ad438686f1043e3dd46848fed04660d7461683ff07c13dd66a98089188615f47ba8b111aca420621680ef01892c4602b83b116213dd63018b3306063dc60fc89f29623022430284d3074210e41a783e507c1024e2be860301262c447c08cdf181709bc7c94b118446024c61c882d0112310c0be807d0c0a3dd460580c304d609841f18d2b198233d41ae853b01a608445888d2698173dd41118093187220b48238c0a9e470cb465e4c0b8c0a0224116802707c20f941f1842d037e08a41178c4302fa01f402b86090c1602bc341878f0cf6302a69acccf0a76352a61cc3171a69024e41680890446310c0be807d00ae183c302860b1e46030c1ef83e307ca009c00d834f06ba024c7c0826319ca338c66c8f7100660ebc0698c39015e022c341825b0f1e19ec381809106ee222428d81ec812720b404486051e46030c1f180271eea0984115809320ff034c06a8ffb998a3d046814093845e088c302882d01120f8c1ae8c4302fa01f402b80af0d061e3c3378fed0c5a41f421a8f4100fa015c05786830f1e19ec044860507be0f940498ffb181e14ec753507d8c12182c2d54fed80ae335c6a98d091a8a084401983af00d53dd641680890c0a3c8c06183e3069e088c6728ced1ee23fb40648c389e4720b40448223188605f403e80570c0a411c7ba8f8119ca02bc83e8ea1085a338c79183e2a0fb3e0467483b1188601f40be8057015e1a1c3bf870d0d061e3c39190750a6a02243028205004e41e61f083e50875411e044857d018e034c06480d5187203142168d0306f230927bac2230c0a20b40448c4302fa01f402b86090c1602bc341878f0cf63dd47f68229045a08bc01381bf07c60f8421683e5181716ac1bc8c0b208300b40484c0b984a303c60f8c0b076214ec1078ab89fdb088c621807d02fa015c05786870efe1c34341878f0cf61814416808919ca32dc29d907519d230e4216802d20b6023a7bac08900fa18146768229045a08bc01381bf07c232d41f28f7500620244616482d8946088c621817d00fa20b47f68ce7208e34b4137826520824212823c4a31fda339c41680b50446357c621817d00fa15f402b82df0c5a411c1318cff01a602bc34487730de21cfc17f831f0642321468b81450362139427050478446128c6af862d1fda339c16f90489fdb088c621807d02fa20b402b84a304c233fc06980bb174e357c1358d2d0c5a3f74753c0af0d162f063a187750b0920b675382230946357c24c84a1188605f403e857d00ae180c8238ce71fda20b4696831d208202bc34286870d121e443bf87730d6a1a9c37882c91781410606880d320fa) (q (ReplayFast.packedGroup 6 0x1e4435a8693070602dc131809308660b7c0b5800f001a419c10f8535045e414a219cf8119d50e0e1d8853706f601f402b80af0d0e1dfc38683831d5a34321c1c07d00ae02bc34287910d261a0c3c7866f086a10cc1d880b7017a0dec13180930c0a180c33182df164a1bbc584816b0c5a3514079800301ea0d740348c4d07c204c402883830231198e34487730e7e024c82e86629d5b098c16182090a6a0e9a29bc37b1f02024c03e8057194a14dc6958ce502d30b7c05786850f221a4c0b44ca582f605f4699453780fa015c057853708620ec469a8d0c8a6f0dec1318589058608220cdc6870efe1c3434287910d26418c833819b1a590dee2be837b0a6e2bc42ce8265062e10a46a58f7114ad2bc620d8f228a6f14dc1bd857d0c06099418c832d0b52346a29bc37b1eca40141bd859d062e09942be860306320cb465e8b8f086a15f43018265063a0ab418c831f1eca183430484ff15e214da5c7c57d0c06099418c832d1eca31e2578c07d00ae02bc341878f0e461a6404986050c0613a45c98b8f033a15ec52c806519e1296657880ae909f1814043903b109d0dee52c837b0b5234c21bdc0930afa0dec20b859d1886359c2148f2086f72964049857d0c0a180c652859d1d5a334c6678cd70c5a03bc5928855018a0b7c1bd4ead82f601f402b8ca50b3a02bc049857d0c0a172430185491e423eac29d8b1f173e0b7c3168ead19d53eae34287910d2605ec049807d1f5532962ce8ca502f601f402b80af0d121dcc39f80930b92152469c817b00fa015c05786870efe1a9c06180bd012618143018fb70a762c7c5cf82df05f618b46758fb904013ede0bd807d00ae02bc34287910d26024c7d5c6631f2b0b7c0b44f758f221c62794c08907bd307e832816a94b3296460f8d2a9e4710746a74c1f983e2964049857d0b3a3c8630286031a9e354c3168b2505be3394756c2611d593c0602b80af0d061e3c337806b000a3ce2756c0870452350614880c4983f296460f8d2a87d30fa474f4c1f94b2015c0498c1f194934e6669905d19ad329604986050c06353c6648d530c5a2c9416f8ce5186a32941078a20983f05ec20b80c3017a01f42188d47199202bc34186850f1e1e4433d86930d6a1c6469c83d1000e0f3c67283790452307c11780909a7302dc05e807d07ca0f9c1f58d39183e0de40268ce5205e0282568c4350c12183427f80930c0a359c646866309d22b4252cc3b1083601f402b8d411a6633040be859d187214ec52c4d41883601f402b817b015e1a1c3bf870d0d0a1e44349817b0762106c049807d00ae40f41d04d3d80fa015c0578d3580ae1a1434387910efe1a4c38683a1033705ec049807d001e0d5c0b582df033533e62cd8c3898ff001c1d04b338c0605d47c98c7a965f1814588c08907c52c2e05786870efe1c341d88ab986ae0e82517c263018920b6612837919d1059634986b502c91dd61d984388ca3180c32846a380ae14d479c821119f9059616f817b00fa15840b242ff86ae015c05786870efe1c3417f468b80ae14ec1078f388cc71a1c3bf86a70d061e3c3378ced010e2e9c66b857d00ae3fcc130820f036e40ac11681fb0262008c331465184e2312a13ac2751a8e10642cd8d4a84eb108420d859b1aad088e02b8cc919ca33f4043826d045a08440da81fc8337166c82b40938446024c0cd8d4f04ea1a2c1818d330ca205d47db46519ace1944214807d00ae06ec29b853b0eea3ce2181c68b00fa05ec16f83028d17032406a8fcc8607359c3028d4f0852022402b80af0d061e3c33d83031a0e3ffc6b18f41085a27cc61443038d46359c6a7842900ae02bc341878f0d0e1dfc386868b0d121dcc37886850f221ad4391857d04c63dc46b1882d20ce14d41028209036a0ab4112857b060520b60448605069e41e2345cd671a9e10a402b8cd30a760e9a13ac2230126359c0cd8d4f0852022403e8ceb174e334c29d882d04ea34cc0bd868a905b024c675819b01a6411c1308d068d1702245d38cd30d46353c3458ab90eeb084468346a38c0a353c1d783b11a823a846b1468b9a9e02242be82611a7a3dc41d88d628337024c819819a8a73334c6b385c91a9e152429d8b2e86f309841bc419b8446024c6b38d5b084a066c699827519d6158429c865199a631fc7d04539812609d4675807d02be180c29b8d07042228bc3288f9513dd14de2be860304ca410c18c427580fa15f402b8603010e2e9c13581f319a608b418e8319045e06d40df82ad063e32c410781fb0d561a8c3a1878f0d161b0c057827f02ea341c7b28c8a8337088c0498d67084a01f402b817b015e1a143c886930d6a066c7c08ceb0ac20b7c0b2c225001a05920cdc2230126359c212807d02f6015c05786850f221ad4669819b19d6158416f81bb0449066e0498cd30446359c212807d02f6015c057849f094a066c683821104e90bfe29d83a884eb021c05786870efe1a9c5e185f91e5a08bc11581b51e7207ec29c85372089066e04386830f1e19ec049807d04c20de411490231851024e111857d105a024c13a82ff0336034406480d51e4209bc69a8fa08337024c111882d04ea0bfc0448c4302fa01f402b8605015e1a0c343878f0efe19ec391870d03363e8467a8d2b0eea34c45888f2093e708cc585419b8446310c049882d04ea0bfc0cd47758112) (ReplayFast.packedGroup 6 0x1f402b80fb015e1a1c3bf86a70d0a1e4435a86930d061e3c337822302d241f407e853d05be330461c82110a763ed229ec5c90a9205a4049807d0c0a180c5908b25103a05ac58f800d01ea15ec10f8c4d1fda08bc1198051185a0fa6071809c81fb03ec652822300fa015c07e8cc119be30e410880870a763ce40da822b045e3cb207ec09301f6329403e8057015e1a243b9873f1a72024c07d85c90a92329403e8057015e1a1c3bf86a70d061e3c3618223042203f40438f2d050a08bc566822b055a06d40fd40fd8c0a180c6768fdf0a762c7c17d8b9e81f703ec2cd822300be024c3028ccf01fa34c207dc59b0446017c6678ce91a62021c136822d045205ec0da822f01f5088e02f81690126340c1f482230a4733f47d08cb91a12183c30285c90c1614ec2a48b9d163e286c10785230436158410e8cff14ca3d0412d452399b209ac33e43e982d233f40b48cf502f601f402b8223015e1a143c8871901260e0c7c08cd910aa0c0a111c16900be166c681419b80a21e9a02fcaf100bd03f610886f080bf10d40b486090c16017c2d54079842201e207dc07d00ae02bc343877f0d4e024c1088f2f03f60ab4566405f833615f4301805f04e60c7407d82bf1a2503ee0b48cfd0afa180c139831d055a01f402b8cc91a9e08440be8f47015e3d6c672405f8336024c03e80570c0a17e4301805f1f0219442188ca5177e351c6a78d2b19ca02bc16f868516422c943c885630c561a4c35a8719079e05ac1e880fd01f60fa202fcca5033634ac0cd8ab90af205a4049807d00ae18142fc8603015e1a0c342878f0f2219bc34986b504460b7c5908b2500be05ac1d9800d01fa03ec10f82310d462c7c28485e50a7a1d743af87a30f2e1d443be85230b822c745db853117791a8e3518cc8844705a403e805703362ae405786870efe1a9c5918ce50c0609b42ca853504452c8e049807d00ae02f40618ca5199234ac10880af0d061a1c3c7877f0d861a9c7968285045e2b3411482ad1e62339255cc16919f9066e21a81690c12182c0cd85aa870717242a486050c0633d465c8d091a0e0dee316853b173d066e1bd83b1012618142fc86030af2066c17782730b2a15442a5854f16c22d745af85d31d29066e1bd8651194a0ec403e8057033602bc34186850d0e1e3c3c8877f0cde1a4c386838300be0b7c660821118fe01aa02fc09300fa015c3028b0902d6000c03580690ab2017c591438380fa015c0b480af0d0e1dfc38686850f221a4c10d80931f1a307a0cdc38306f60ec403e80570c0602bc55c906904da40240cd4ab980fa015c05786870efe1a9c34287910d261a0c3c786c30cde024c65b8cdf042201ac001800502d607ec1788284870705a467a8cd920d20e0a1bdc43502d2182430585ab06f6030c2be860315723e4c6524ab986f6030c2be86031f2610c403e8057015e1a1c3bf870d0762015c69a8ab91a590dee21a81690c12182c1bd85aa90ab33d45688d0886f7030c0b4857d00ae180c1bd817d194a334c6838319063a084418f82ad109e3b44675484f818602f41168229036a08bc7c4437b909e15f430180c306f60c741568319086201f402b80af0d0e1dfc35388551f92332a42ac07d00ae2c2a427c37b02d201f406180bd0afa180c18c831f109e08a4117843100ae02bc343877f0e1a1a9c42a86651e5e14d41089063199521562be860301860c7415680bd197219f41078fae909f015c66c8cb7042230da378c2df13cd0e0e1d88d3c86f710c405b80bd076205a403e8057015e1a0c3c78723087634d41f28cc11a5a33d41f583e704223cb460b8fc51a4d05a62be827706f605a4578838320a241521c1caf104c6109c6b18f710b3e295a0b4c37b04c615f4599837b04c615f43018f9302d20e0c1bd82631f0209dc049857d0dde41444278d4f0de22152427cd31187203bc7b8884f01891bc630282df15a2207437848558c0a180c6768cdf19d218b4077885501891bbe67286ef1a5635166a78ad18c0a180c16f862d16491bbe6a9842f1a95198e33180ae82d31bbc0b446639eea1a120b4c38306f6098c7c0809300fa15f402b859d015e1a143c887191d5a2b4403e805706f6098c1c181690b3a02bc049857d0c0a180c33182df164a207431686f1818a03bc6b2416980fa015c0b480af1a661a143c8871907061bc42178d6282d30e0c1bd82631f02024c03e857d00ae05a405786850f221c646a28ead99be34c461c8f710a6e34b26a2c07d00ae02bc34287910d26024c7ca866282d301f42178d3102d233a21c1c37b04c615f41c18b3382f62ccc7b28ca487070e0c377c37b0afa180c1318f9287070e0c3778d4e909f213c69646ef80fa015c1c180af0b3a1bbc695438380fa015c1c1859d015e34cc568c6850f221c64378c37b1f020c0e049807d1ace33ac18185371ab50e0e1c1837b04c63e04049807d00ae18142ce80af0d0a1e4438c86ef19be30e429b8d2d01124182377c38306f6098c7c0809302be15f430286030dde03ac062881d10aa18b438946ef8d121dcc39f837b1f02024c302860315a218b459284df05be13a4638438386f6098c2be86031f260e0a29bc3571ecd0e0e65283831a5614dc03e8057015e1a243b9873f0706024c6a98433a0ba353a1c1cca5070634cc1bd807d00ae02bc34487730de21a1c3bf870d0d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc18e82bf0006316229ec53d0ca71d7406980d1050a000c44b8c4e8a7b1d741ef828505de000c62b8c6118a614f4212841919f2318a29ec2110006318404082850afa015c30180af1e8e1a1c2bf8c550efe09cc3538fd706390f7e14280030afa180c1328319065a40721a7c4211a550a1600182850eba316a142c34f00060a141ef8f8108ba024c001868b0006015c8088c571f32319c0698429015e1a1c3bf870d0a7a2bec597453d8c12182c807445d886219421efc0030126000c345834f050a404417f800300ae319c62b8c531faa10a4069821107be2cbc1ae8c5d075e3c0432f800903f90f7e001842d0a7a318a17fc0030afa015c2189069165e00941ae8f0d18ba315c62f8c531f3200cc1d780d3042201ac337878f0d0602bc20d859b18c50a16351828505fe3e043ae857e85ff0d3c142875d14ae000c6338c6118a6024c040800318ae034c17f4285850a1a8a181c9b1135e0bd44e042858afa3cd4181800318c219441a7800318ae000c629821107be09b462a81bb08420204069866d00ae18143018093015e1a0c343878f0efe1b0c39186a70b360a0414281fb18c6087417b83b108760f2c59243df86ae000c33686050c0616542a8859b18c60ec43fe83cb13f50c0e8088003012610bc181841700ae31846318c5f01022c2a1c1c3571edd0d3e001901f0b3a15f430686050c160e0c1a78f8104c63cd4377857f086a02241ef83e3210a28ba1a7c6a30b3a0e0c001857d00ae1814378808907be0f8c1f28027004a0d3c1ae8f0d18ba319c6298fd500660ebc21483a90e121c2c388878f0f221d0c38186530d560ddc1ba86b1000619b42828bb500ae17e47cc8c5503763ed47fc8013041e0ac4157845d1e891bc62be859d1e6a1bc23aec57d1e691bc652b800300ae319c6298c610afe14ec1ab8c350752314438881b7041e1d0c35581fc8aff000c7e043838afe0e0c061859d1f024044377c0030cda15f46318c671ee226f21c1c00307061a2e8088c5e870715fc06180030afa1a2c7b883828d17000c049859d0afa3cd420b80c3017a000c3368c6718a631844de8081186a0de41168c51180606d4064868a8aff15fc351d0110006317a2bfc59d202215fa33ecced0a7632da2bfc0d5082e000c336805718ce14f47c08f99137a024c44c453d8006319c629853b0b92152406a841700ae180c0498c650c5a216c291c0af0d0e1dfc3869074870740446314303800615f406a8f3518c5088e7b9866e812705fc8088c6480bf02bc8368682801b015c0408f9b20c5000e2be80930006031c06980d5001a017c6628d030106148c0b4c2731ea5017e006800301a22e3a006c00301a6024c006816900be215468341698126000c069800d00be331466c8083174e0e0c67e405f8126000c06980c901aa00342d48d031a6235944168ad11ac500360b4842f0b3e000c069857d0c0a024c06a800d19ea0b7c4f3800301a6034402f8c7282d3000c06a80c901a6024c3028d031a6220b416f89e7000603540688c8900bf024c3028063028e2252001c09302d2000c111805f062e3e8413a8ff504220c0a111c00301261814301822300be310c29e82df16422c942bf8d668c570c8457f453d8006017c6218d3280bf166c02f44338466292a02fc05f1a96000c02f84271ac50fa65668ad48447000c1118c431fa6359a13acfad1a11088e001807919ca109c6754079a0d209d2006cd0319b209b4835400382d2024c1118003001a0c5c7d08079060718142e48603144228742bd8549143503f602b8211109d0036001805f0afa180c139831d001a166c1648cce801b088c006857d0c06000c07dc273063a0ab418c831f001f015c83d400d800609cc111805f0b3615f4301831d055a0c6418f805719d2021c5d381f3045a333c11781b504223e22001c22302d2024c03e8057194a02bc34287910d261ad407d8003001e34ac652807d0c0a0b7c40e816b20fa003407a821f045e08cc1188d4501f9003e00180fb00be329403e8057044602bc34287910e321a0c3c7867b012618140078d31187214dc69680891e8210b44f98c16801f000c07d8ca500fa015c1118169015e1a1c3bf870d0d0a1e4435a86930126181430182df16422c9440e816b001e003407a821f045e08cc118907d01fa15ec1d440fd989a30b465a804f07d1000e07d8ca500fa015c0018f81015e1a243b9873f19be03f46768093086503f60018f8119be03ec6768ca500fa015c05786890ee61cfc34287910e32024c82e830281f7017c652807d00ae088c00180af0d0a1e4435a86930c0609c407e853d01f634c229ec05f012601f430282df103a05ac00680f5043e08bc11982310b3631246128cad0ca2013c05b809c81fb09c47c0860319d203ee2178c4a80073294111807d00ae03ec05786830d0a1a1c3c787910efe19bc34986b50d4e03f429e8d2b0126017c10d86ef194a01f430282df164205ac006821f04663f9c0018ff719ad000e652807d01260b7c0b5800301e615f402b82111e6229740334563826204ba29ec0fd1a56329403e805701f602bc34487730e7e024c69c80fd194a01f402b80fb015e1a0c3c786c30446024c30286030422158c29e8d53144218142bd8b2105ea0a122b1c0fd19c914f604380af0d061e3c3618a591e720ab40da8acd045608bc13f40fd994a) (ReplayFast.packedGroup 6 0x340c2748b4316360bd45c9427b86f209ec34a818300062fb430180c1017e1654059860f0c120d24642857f04f91a5613d81830c0609ec06080bf0b2a02cc304860f06f20d241dc83e30aff010426cc55100e509ee1bc817b00fa000c13d8bed1996339c02c81bb05be15fc26c80411d6e345a26ccce719fe183c30286030c16096c6108233019a292c10f8a530d6a1e4434280af09b2356a2bfcce705be000c5f68cff0c1e18241a48c85064209f41bdc0dd0082181457f8603160e000c5f68d5b09a61c24580427d99ce33fc307860b20e509ee1bc837b0de2215444b87a7112a0b7c302837902f601f40018bd5200e2fd402c81bb0ebe108c2bf81450f221a1435286ed015e09ec1f48aff055a09f4798427b85be05ec03e8605063e40a4156812f01e605ac34a87730d72087c13d89e68f4f0b7c1bc817b00fa183c302860b04b610cc3d38233019a292c3fd8a4f09460f3466980af03762a02219c0030c0a401c2198bc4912f0b7c30280030c1e182c5ed8d0709461d7c3be8257192e292c11a8c13112b010475f485582f6000c5eb8cd9196e33ac02c842309461d7c42a885b80823ada42ac00317ae055c67580ed00fa304406680af0d121dcc39f81ab09ca1372416c25701411bc6304860f06f20d241dc83e3008220b425186f11a3d20b6020882c909f128c416c75f0de305247fe43e38c1e182c12d86f105be0f8c41684a31916291c614482d8c0a2bfc52583210466301a1f1c60507c6341a378c60519b231c467583210c57128c4a243b9800618145eb8bdb179a401c16f862a86f70de41bd83b9196e0b7c378882d00823adc65e482d997232dc667860f0c1a182c12d8411181e0fac1198a488ffb20b466946f1877232dc16f83791972183c3028609069231bc1908fb115fd0ee61bc837b07721bbe02c817b0de21ff416f81bb105a358c20c86ee905b1bc402084a31d6e1d7a377c0e500fa341c06d86ef015d1ff60208ceb0feb128c3af875d82ae3ff2378c60f0c1a1814305825b08221bc416f87a70eba340c6b182330946292a3d3c60f0c16096c3028c131852128c52588890ebe1df60228eb68ebf183c2e5860905960d141f4475d8c0a0fac5248b150466128c68346f18c1e182c12d86050b96180c66c8c1119d633a425183eb14be2c545ba888905f6011475b82cb15cd0ee61bc837b0c1e18241a486f107711c26241847f00e11bc606e805902f601f432982df03760854377c6850f221ad410f822f1f2108563778d031912358c06b82148ddf106405780db01b231ca329c6090c1a13fc3028cd918e233ac67486298642128c2748b428773182430783790692183430584110c0a0ee416f865307c7128c49943b98c12183427f8cd9182231c46758ce907d60c842748b3c86f705ec03e800317aa2fc45eb8bdb00b2036c20c82df037602bc34287910d6a087c117823304622f145e8808300960dec06f809c86f70b7c314437980060f8c05c80bf02e60dec6308bc918a6020402c86ef1f82319c61a8379045208b42128c51180608bc00c80370772157406780cb18c63afc62743b980062f241f683eb18ba0ee463146ef84ee3d32353c56114e91a8e0018bf91e6e2fd233ec4a315a219f2345c62d09d22e4a329cc291ac60fac49746298c12183427f80030c0a401c5fa8bf1179a14e62748b1a86f70dec6968cc10b3a30e4695853b0b9215243028d330946261a1bdc5a907c616742e4854906f6357c7ee8d570c1a180c3048183190a13fc6ad84e90c5a2eaa1bdc3e30b3a295c7dd807d017e02e430785cb0c12060c1bd853907be30d4116862905960d1c1f484a31962358c645837918520fac06780371f9d0f8e345800317c6039c1f1808704c2194c116462981ce18a2345c59d07c6021c130822d06f6039c329437b8b92152400186050c062f545fc8beb200e0dec5fa46538046172c31482cb029604ba314c0190d3915767e58090893f244c17b892a85bb0b74252849f0c52157474f43e387c616743298fc08cfb359c30686090cf9194e336868b1d7a050c2e586528d1717242a486a30d1634b2351c2df0a72357c824862d1ab514e616f86030d46158459b862d0a711a8e30686091ace128c2d4867d89fe19f46b2468b998234ac61c853b0ac2267a33ec60505be2b4458d84e9191919b6001860517c62fb45fc82df0ac2401c5904653867a0b2c09780171ead15fe34984a300063e545f1457d9a62036463d453d80062f3406c8bf085ff1a243b9873f19d6339c676842505fe31521f1c59d18aa0f7e67685c919ca19f467585491f650bfe81f8cde850b01047fe40fd8946347a07dc4a3015b13a426e40038c0615f41428c0b0eba14f404483df05fe029c14280030afa18143018c5318ae02b462a826b06320c74116831f055a009c07e83e2815b0f7c0018c5718a6084429e8c5f05fe02b405382850cda015c2e480fb062e15247ea89ed13763ed47be865f1e820ec463140fb85fe029c142857d0c0603ea29ec75d07be0bfc0538285000615f402b860318a6315c108853d010e07cc135822d045e0c6418e81b51e9114f600182ff014e0a142be86030afe03ec62a42ff8afa3cd42be82850ca61a2c3ae853d07be0a1400180570b92314c62f8c5704220bfc18b8549085214ec80587f51e8d14f62be8f35050a14f42be868b8c06)) (q (ReplayFast.packedGroup 6 0x1cc10283bf037a102c41641919f020c0c0bd853503220eac039419183220e8c6a78d4b1906036c64743799f020ee213dc27b1912033c603427b81b2032c6124191884210646a540ad80f23e047cc80030c0a32940568be31a5a337c63d8d3301ce108c2518191187215844268d2b0a6e1c643c88685015e032c7c28c16832334cc2118c7b0b3e34c42be8d2b09d2016c05786890ee61cfc26e40ad80f23e040568d5b19ce0b7c0c88d5f0c5a16a459441919ab6321430686090b3e13fc6ab84e9126902b603c8f810b3a1a8c056837904f6359c67582c3032109ee7c0827b06f3347c2518cdd15a2348a13dc4a305860fa2056cca51f023e643078609068e02b42d4837b06f2322c06c841904f50dee6b1867d19d109ee304860d09fe09ec1bc8d6719d60b7c2b081b9104a400411243798c12183427f86050c06128c33e8ced0d1631c2181c6090c1a13fc02d8ce51a9e352c64182df09d2207a13dc605192632c463582df094614e2056c0451dba0b3440b4079815a01e4630808106f2316c629827b18b2315c0018bc90c1e180c305877d07be314462a8257041a08c4181427b98b6024c62b805918ca2a240018bc90c1e182418f83450efa3144106869510b6300a0cec0871d3902b61bc807918b61824307834918a6315c62780d718c202040bb805918ca2a2405786830f1e1b0c34c8321015a3ddc0018bc901d208347d48c50815b319462780d700062f2463085c30c1a1814304860b18c613fc2748b43033a0f2c0988b3d050a104203cc37900f234b40568cc11a66128c6868cf500062f8c3be8c9f041a0f7c67a8c9f0c1e18143058cdf04ae08c44db40ad80f20de4696807d18f605d4056901519ea31ec06b8cc100b202bc34287910d6a30e40018be320fa03a41e2827b00e6337c00a837a84f7000c5f181bb0ac20884117823304f50dee074860f0c160f147d480730032010412f822a815b02b466042ff84da165213dcf91182d087e0228072815b166c63d817500fa33d406b80591a66108c05786890ee61cfc25180ad1a61064616f86a680f3064403c83790006087c5f68d5f1ab618b413d83df1a2d09ee0018bed09b21df468b421f84f6064403c8379000619b41bd82ff043e2fd468f83df81ca021c0ab877d0c5601ba10fc42502f6128c316875f0306051475e807d043e037c0d4421f8c0a180c429821f1e7a02d405781b10d1213943b9873f09bd0bfe1bc807903220dec13d866d0c520bfc6698ceb07be1bba17fc37900f2064413d866d09462b443af82ff196d18a60018bd7200e2b445fa437b9a0e0dec25186290ebd19b60bd800317f2342466b8d6701ca016462184a30ebe0fa40ab877d055a32d40c181b7041a06c40fd84e50d561d0c3a084dc84f7064403c837902f601f4001860f0c120c7c1a2827b17da332c67f8d5b0efa01646218ca9041a1a5442d8c2089b332a467f860f0c06182c673825705be3f1a13dc60906f2183c1a2819100f2000c302860309b209ec35c8bd519a6128c316885310b619b235cc27b0c520164336885b0006401c5fa862d0c0a180c5109025188d19b62128629010e05ec03e860f0c16087c05a866d02ae1df412f822b003201ba34ac237019a3cba336c003200e2fd479e80af0d121dcc39f905c84f718a418f817b00fa000c5fc8d6702ae1df4621827b050a30b213dccb5019a08dc13d4629810e000c5ed80e502ae1df4314862b80320104367822a8c53000c0378bda89b318241bc860f068a0644001837b05fe2f5465b87fd07bf22543d342ff86f201e40c8837b09b2064421282ff00f20de41ef866d112a1bba17fc05906f206441bd807902f601f43d38c11019a0bfc05744d98006183c302860b17f233b43898d670efa128c12b8cb50462292a1bdc00317b632e466c88970ddd09ee66b8cb500b2083479741918c12183c1bc834900f2064467f8c850642356c6af86030c5a254213ac2df06f506461bc807904ea0de403c86090c1e0d2430186a309b20c840c8827b00b220d43168cd289b3323479b8c8a832318142fc8603064209ec212819117860b764a2892b12a20b744a6427b8c0a18ac6b342758c12183c1a4800317b632e463982751a1201640c88d06843f021c307860b1ef208a20c8c17b00fa181430184a30c5a1d7c5a281491172064c0c884df015e2b1439f41b585be01f435a8165043e08cc616407986f2000c307860b04f6021c1368229045a00640df825f036a136403c8bed0eba345a26cc183036901e6305860f06f209ec043826d045208b40df825f036a037c00c817b00fa01e4062842f1f761364314875d01fa1d7a314c26d010e08b40df8229045e000c5ea8f97188e3cb226cc00317b61fd468341b584f609b4043822d037e08a4117837902f601f40da8ccb19fe32a46428059041a0c8406b80791e5d06d61bc827b010e09b411681bf036a00643018629016603042ca869509b2000c5ea8bcd1fca311c02c8321206d1a5600c800309b22f6a314c60b0c1e021c1368229045a06fc12f8019045e01e4304860f069205ec03e860d0c0a15fc34a80dd018a10bc27f8fbb0d72333c637862919a51ae603e817b042a1a0c3c786c3109e322c65880d7041a3dda34ac00317aa2f347f28c4700b20c84797457f8006183430286030c122f6c6398d0701ba128c062842f09fe) (q (ReplayFast.packedGroup 6 0x14962e9852483f701640fd409180f60242110c07f0441059e03e816682d701f40b543a580b60e921d1c05b0745023603d808c87a702041e943a180b60e821d4c05b07510e9e02d83a68403016410041fd80b207f20ffc05903fd0f4604083d0811f01ec04742a98bae0aa2153c5d7054d0aae2eb82aa88db1754236446b8baa11aa234c5d508d10a962eb82a4844b01fc11243d581020f52317c5fb0c5d0b8e30082e2895317fc25442e98c020ba2173c60105cd0b9630082e488cf175423346318bf618c2293c5fb0c6914862e985268a3f174c28f434f8ba614820a2c145069d1b763c386dc8ddb1e1c3aa46738f2e19ca371c7970e3d19563bf86548daf1e3c81c46cf8f1e1dba360c78f0e2d1afe38086fe8d731c0436b46b58e021b02348c7010d211ac63a6874a8d571d3439a46a78ef21daa351c7790ec51a863bc87208d3f1de438a46998ef21d5a2e0c7a30b811a563d1876489871bd426146938dea1dda346c6f50e891a2e37a872a88bf1dcc22f46898ee61cfa343c7730d3d1a163c887048d071e4435046078f3e181a33ec79d0c0d19ce3ca86068cdb1e6c30346618f32181a2e0c77b0b81130e39e84c288bf1cb422f40138cc2004a32ec65d0025196632c80128cab1954009427d81a2015c13e466584d608b2329c0591e6119462eb90168c73180c31c43db81120f6a052c0830149028604180a087bb02241ee43e181120f82116c0870459089e04382268453021c114422b810e08aa31ec6030c7918de30186368c77180c31d44af8c0a12ba258c605096112b630284ac813f020c04f409d81060272051c083014514ce2ed853288eb177423a416d810a05b20b7c08502dd12ce30284b2815f0f24057409382f6024a168c13f05a118ae0228eaa8c5303a47d445c3808e3ad22bfc00317f115f60018bf48aa7000c5f8453980062fb226fc00317d513760018be689b3000c5ed443380062f5a1f4c00317a90f8e0018bd0879f000c5e643b980062f1a1bec00317890dee0018bc88697000c5f143438c861892181c5730c490b760c18145025d09f633980668277060c09d86c884f71b4c3bc86be84eb0bac12b41cf8306050c09741b58aee095a0b2c0d71eed055e391843c81fb1854311834481f70d2c30b8342815f404403c8603015e0c5481a80fb0b8601e405786e3036903ee03c80af0dc63164057807901f61b8c30183150c0a33741478933043a23b207dc0790dc603f2057c16501ce02bc04386b1003204a403740af82ca03ec0ab80af0b8606d630280fd1311055e0738f9101ce020c02085cb0b9209247fe8073039e048c014809f06fa0d8a057c60d00f23d94304860b015e313c6328fc11806167c2088c6309fe13a41f58968815f01e4132860303160c64057860502ae128c3eb415782ae33aa057c0791eca40140b280e70316099404080c5082e06d46378c8b18e2301c02c84a30ac23b242cf827b1912320c05783eb06ae1a341e882158dea1c720dac0791eca40140b2818b036a01e407d818b04ca0594073860f1eca0204302860b19ba1584764859f04f63eec499821d11da3d7412e8131008a3b720dac26501ce031420b8f65200a020425183cb19a630a402c80cb1f9e3d740158f8e82cb03ec0564157851e3d7c3db40fb8de601e2056c00317bd01e680880791f0202b46308fc118be10841ab80fb02ca31640018bc901ca055c0378017069d05967c08f9918b6313c0bb8c5f00b6315c06b80af0d0e1dfc386832104e205940de8f8b0409059662b8c5f00b609c47c08c551f32314411885470cc903ee05680791f0216747e040ad81f6343407d8079015a059467a800317c603947c08cdf1a5a183c306860b02ae1df40378c9f04ae01040238231182e0b746934165800609f45f140fb815a085475e80ad042a039418182df00f23e0413a817b0c1e1824305831f068a055c3be807700de095c00c804101f60dec15690290dda1e440b28cff1112238a0b2c1651a1232d40dc81b486f70b5c2a98206869f060c161812e81f7085403c80ad01ca182413a860f068a055c037801901f5085618182df04ea02b403c8f81069e08521bcc1bd01f50d3e03c80fb00323e041a780df0106183c30580fb037a095c04e40fb84e203ea1a7c00317b6183c305825b08650c0e05680791f0209d466e800317ae03946738cd90c1e183430581570efa01bc12b8041008e30444448ce305bb104c1f688e884eb01e4056859d04ea09f607582631eae006410281430aa201da13acf81042b000c3148bf88323060c06240fb8a8e0812056c0791f023e64001860f0c1602b40c88be31a5a33d466f82151872158407d80e904ea01cc022804104ae2224479427580060f145f140fb832234b403c8f811f3202b407d42158b3603ee1a78c7b02ea33d406b8d2b00b602bc34487730e7e34c407d8d328323182430780ad069201e47c0800303222fb467f8c8519ce09f41908274832301e405686090c1e0d240c8830305ba0de416f821501d23ac216ec6090c1e0d247c08cd919da31c41908bb90c0a17e430182dc860702b483e81918b36064210ac60d0c0a182c0208047082624cc49d83cb125d064603c8271015a1824307834906f205ec7c08f990c1a182c32880bd016e03041f18653060615fc02082150d0a1a1c3c8877f0d261ad438683cf0322) (ReplayFast.packedGroup 6 0x33b60668fc299d707241014ce9894605aa673c0df013933961b085ce99c7040c00c811699bf13241eb84ac99bb03740394cd98d6a17d266bc1a7089e13fa669c43106c20f72667c8971d75332e34a86cc9993242443c810f12f13316102801f018933063c187530a3d32e62c38636996f193c7664cb5808601d2658c5bd055132b61b78ca98a0a147a626c5b10b663132616c30918592dd60c28b74894f12dc26984a698c7175c6314c9f9b2a39241d78e4a992f17f44144c9385de3bba646c2371ba9322e0eb852098b7133462d4c89834a0d32642c6ab08cd320e3c18f051691316e2b78c5a98ff15e47774c7b81060054043801f03de0972639c083010e096c12a85750f7931c61a78c6f8d321b4a617c2eb0106021c1478c2e98d70a6415347018ba20bec3804c65834a0b5a631c6d10ca131763c18f050ca1316e0448083089a104262cc505069d315e22d846898a3022404284c70961313e3d887bb021e1f42626c46918970a9c624c6b90e6d310e00a801f03d130b6322863a8a87150c2e747b78f6e007405c8c2d025d30de1758083002a021c00f8ecf10ab215412e4c2f8ae2096a616c4890fd1308633686990a3d307e35385668f6f30843e187b7183d30a628785ce8f7b005400f81ee8f6f0bbc25a86150f7a0bc417d87c70fda3bbc6168c290f6d30b62bc82fb0fda0bbc2e886010c721f843f28509043a292652485669853188c30f8083010e3c9a612c089010a12ca3c9c6010f25307e3de8c21096a17443e18601053a178c60f4c218f7a1f0c05c801d025e30a4612847d184130a63e1864d18521ef460982ef05f618ec3f64c29853a0a6c4014c25980e1f5a609c5e3182530862f1829d0ba218043e887c709720bc460fc2b50ce61b6a60bc5e3053a304e15a8c118bda303e335878c980f022404284b098070a9c5f6c6b917d92eee016806917761bd25fcc2eb051e0d32573cae708cd2fd6311834c97e317442f687830ea619cc2da834e97db1e342f64beb84d207141024be784c6199a4fcca11140e0db44fc4793843a1e4c7f882e2839b072c0e685ce97c701fc8104bdf81d60cf414a4bdb884a0d5c29d83a897af14ec1d34bd587ba2c4426484ae97a3020421186d6979b05fc7e14bc9831205b25e3c0eb178b06140624bc39d4212bc23784f309292efe02280708f431e843c04bbd9d3217b25dcc3eb07ce370a5dbc0ed01be37221e8c4a307a12ed6027811c975715841e94ba784ca0a525cec6b10cf92e3e2b0858296eb021c13580c496bb09bc1014b459fb602325a1c053167b14c40f74b3381ca0564038428d851a0bac2bb809904b52ca629985730aea0292592c1b904620882591c0e101412c6e77586fa962b140c1a74b0b8a063d12583c6490c4904862658624820304040b6411b8242005c08d4b018dda1da257fc56d0c490e762b8862487270e4c00d839c95f7191c3124ae78d5619f256ac4d3096e13ba568c72f0ea6147c2dd846685cf0bd41734acd871611d2562c66d0d4e15a255cc38b0a652ace3738eeb16912a26355878b0bd92a0603e80810952116c39d873108d129d63c185ec94cb19343124a5794ae0a9a52fc3650a3d296628985110051295e2d985ec94a70a246a044a9897212a2525c58f01891ad6449832484771ad411d4a498d4e19b2523c6070b5a17b2174c79305363fc41744a1b85360ba24fdc1bf044d27ce040807f137527b62f689bd8f0a1da24ddc5050ad112a622d84a8936f09ac809400980b21c447df8f3f1f8600240fe499f8102109436b48b98106037c062469b802e07a20cbc1970d36023244cc04d013d225e7948b1106ba06ca44ac04f03dd22267ed870a87470e8c111806a90ab176c0f748538082027a0e7c105039d213e0c3810502d9213607380471d5120d609f812e905b14c41dd8396904b1314256481f830205b23fec0cf00720fc404847fb895a05c20d8c183066206c23fac0eb03511e9e05f81a88f470934312479f8e0e0e823cec07f1ed11e6e266840a86830d0419d86248f33163431b479788e60e623cac1830351196e0db902b0cb607ea3c8c41d0dad1e3e0c580c48f0f0cdc312477f8c8618ea3bec02d07660fc4034877b9776023a189c18b04ca0cb416083128ef312dc330405f883e017a3bbc4f50c491dd606184588ee71914777476f899e18923b5c1990d0e19623b2c351074105a60c581688d373f6c34d476386be0e623afc2c50b9d19a6328866905c51d761f8808e877b0ef403a4757804e07ba2d2c1c303dd094e2d285a10c49094612982510c491d5636b8ea50cde1c1c035800707411d3636b8f608e871d0c189474b8b0201aa3a2c04500dd1d0e13986368e83062c3644259806a023212ac2590c42095239fc04b01be094404e473d9d8e149239ac0ed03551cb630386bf06490d7e1af85ce8e5705f436b47218c8618da0a7c0e5029e3e9238fc0ed08b11c76071809c8abb01ec2ae471980b23ce2006c4210019197e02d865e8e2f01fc559471581aa1dd2389c41d19e11c360408f668a6f020429b470988564172382c07b185d1c062fd8e948dff106c83346f580f64102379c003200d1bc62fd8f148ddf17ec77f463580063a8a035c05700d5019e02b806680d3015c034406d80ae01b22b5c5fd0ad515a62fe85688acf17f42b345658bfa1592253c5ff094d)))) (q (q (ReplayFast.packedGroup 6 0x131c830c053009e11d2758c56d1d613d9e2b68f2907c210b42188f671d6141760ef9042a0b715c47b34f3b9e7625d2781cf030bd932162698c84a0af15e413b85aa9e7712dc4bb4bbd977a32a2642d01d1e7618ba3accc850eb126c60ef81db136141563cc8f28a0a712e42608a9a88d3043c234505186de119a822c42d2089413602983989f333e6480e462f8af617943174d6585323592825c1d71d35412625c84bd1305411e0878c4ca08b1134794504383aa2842236cc4b08d941060ed89c0a07f006457c503d897a247a81dc2990bd2170281cc6410c6d27360eb89cca06f064c27c47a781d61e9c14a4ae78baa2b9a6a9cd531d1d40d625e8906a067046c6194737889a13fa348c7370d2204e253dcf0b1d1e29ea817c5051d3540a613b8435204b15e42d5502383be407e14c82a49d63009c00d8eb0a03b14242bd8564a02f14142fe8c20a02b03bc14a4eb186c20d74758500f8a66155c1ca49ed93da1592805d00b12ca12fc4bb500b898212f44b450098096027a802c5e11fe93d6e3ac875b0d721aac80282a8989b31347ad50078a96242a802c5bf08d540062ea8f529fff167431b4ffd87ba3fee21684310b553fe60ed8b149fef10b41ee4f578bae3d5a7fac5d70bdd3fce22d8faa9fdb17f42828ec79d8e0d3a6a9c2991aa53f9e2cd8636958b2b144054fdf8c06173a7eecb49054e0a645674fd99f1217b27ebcf070be93f562fd84f89fa72c4422184149f9f030418d4fcd88fa045a583c2eb160d3f263b486ed19513f1e2e885d3157d3f1631f863a9f830bdc35a4fb9818204ba7dbc025003604727dac10b054d3ece08782a69f63043c2f8463185b632622f3c5e705ee18c27d7c36116213eb632286369f5717f428485e11ac93ea65a48f0711813e9e218826d045a009c5884ef99df218c20b8c18702e13d6e2f687831e0a1cbc7ad4fa59aa617d27ccc5df13d93e563c185f49f2719cc33087831dd6295a7c8c48902353e3e2fb8d809f1b12245cb4f8b821e22027c4cd630f053e16087886c9ef30c9c44985ec95f7176457d4f77803607ba7b8c64b09fd3da6320863a9dc3110c2188f00960f17645834dff9dc217d22b5c5090af615aa6b3cd671d1d1ad635a8e8e871f0e3c6fec1e70a6537d66fa8dff0c5a37f27b3c28f1e0121de0878876937b26f42fa4f618bbe3a6a7afcdfb1bc613a46fe4ac58ba62b127aec19310cd3d3605a80b3045a008c0b64ac58bfa2b12373cf4d0dcd3d6e23485bf054d0ba630082e8958b14145624f578bf6177c2f74f5395ae17d2543c6010bfa2a1a7a6c78511813c862fe85ee99f3035467c482d80a620b23cec17b0f393aa62188bd49d33035c75448558c322152681c0d51a0533b603d8cec979b01645e6400d81aa0032007c0d3001d06c607581b099d300dc74c4c6782fa33a2630c5dd0b9d2f5e2148bd68ebb033c3ae4bc784ca2f1a3bec0cf0ef91c4e06c87128e1b10943864537884214da384c17f0e111c16016870498bf014c7904c5582b23e9a5fcc64d17f1302e0c58c0a950312e454046f581921bd2629c07d0102318462f807f18aa3e04629906918ce17247a64f498c8a3d22768c5451da1325e3008c969973190465c4cdd808233723dac63f1ddd08ee03d807f0fc61ed411d87dc9ea314ec1d14a1b80fa01fc50d4f4d8a7615243ef476d8bf619b211dc9f303be08ec3b64f4986123bba7a3c26304113d16011801703dd3cf60de82069e731b5c79bc00b0741197e07180a287470e8c32f4f3583760802798c04f023d3c9e25c84c112cd27de1b9836f13ed3c8e0a583c319e9214e06e88529e4308f429881bf03d93c56067841f0ab93c4e28b8028973b177c5ce4f018c9a16aa478cf011e26237c0ed88f09e2707540eb89089e03230c46b81df11893bfe00d8116906b03fc15e88349da317142e481c904c60812766c04d01393b261a8841b0ffa19fc7df83a09d67011c7594ebf835632dc0d44ebd8a7607f275bc1770d053ad625c845b08cd2e76789862e89f32e7427844f389e613e2758c1e90a6513e627c862497c7291435d8be2832f032c0cb4ead8c821892755c17903313aa611b808c9d4713ec0d54e9f880e094a74ec0350196023a6c3c4951b0b133c23a4d839b06361c1d68d849d3308dc04847878f1217d219fc33f0f0d3a56752868b087939d60db81fa9c4b08747464e239aee37e41d88dfa8f4306ec38c465b841e196a341c7a11181078e0f182810d061b12700cf51086502be057853898af12e462b4bed97da2d226eace1f0762386a6bdce23076238926bcc20f1c69359e3c18f0518d535962f685c10f01358e78282aa9abf0ebc73c4d5b9c9208447304aff8bb62bfa3d1c4090f452b362678acc9aaf056c0d54d538f06353e78282a49a97076c3284c83990617d26a3c1df0a41351669a8da08747004400283a29a830f941cd4d3d87620ecc7004d399af60eb46bc4d3587620ecc73a4d338cde3dcc1d048899112023a698c5750c4934b6087846c9a5731bc1524d278d8e0a02691c23d0529347e6248b489a2f01946c04d138422083c7164d0d8e32342600883a89a0f084473148558c3a2152681c6750e1e0ec41d08cff800e01a232fc65f03f933f60db81fc99f310e43a5c74b0e4d33d602080dd00e10ef602383bc8f3319043cc43db86ba0f6a678c0f502cd) (ReplayFast.packedGroup 6 0x7160e28269040529f607f8a7d025d459600580110e31458e4a88997032622028b0ced117ce14ca15bc059056d09d62b88274a12309c41044d4f9a9e16bc8484d4f9a9e17b2693c0d31a4e01aa6b2c5d71ac9457e20c843a83e3014c0f84bf18ba62fc42d785ad1d8d45760cf830701f544e628286990d4e44e41a750df85d60a3c86f4c1f8ba6307a7b1c1851ec520de02b8836a2b70724103515988420d5c1d0416781ea05d40b343358306355a195c335065618928abc4c7095d455618482d6a2a715c4767515185de18ea8a7c0d300d5453625e8c4c85670a7415947398e723c2a8a5cf050c020a6c2e08673096a3ed28a4cd950a7636828a3c29d05e20aca89cd0cd03a2086c12b50499e5215bc82288969d3300d474c4d038836340a756c6031d593cee8248f3a871f15dc1c74ab98ae62ae2674c0cd19d1096606582589f8f18fc89c4fbd898a12ba59bc5fb166d2f0e2eb8fc6881f0edc5e1440d881e187c20641ff8a762f6c7de81fea28b0ecc0198068a287050488e51418ba619ca89fc64309fd44f625d8660a277131427f4edf80a2046676f8118a27318dc139863aa26f010c03845938b263bba525c58d149544d6186830b01890a1e12f825d050e08b2899c4d30ddd44c60238074953b020c0448412814303740504a9b95362a72897cf6500f144b62168458a25701d40564b4b8b1608b257ecafd169544a6723820f1b39449e79480789c57144c71551258ada097412f85330512144c1165053a1ea16aa77cc25d04be0a241164ccb85ea3be43284239843a08e2551d053154612ec54c4567843a440c665856683e713640f9837ca2470a6c891500f871610520ecc1d90ca12cde30085fd166d396e1c0847496370bd458d4e2b8ada403a646ce5b191a38aa27cc437097e13e288cc0892231448e17a82e49c03136403c8e0107c54486165812905b53ac675883dc852b030c14a50bb816642ea88fc27904313d6605f8f58852b02dc14a41f59d622c420f9c1f303ea08cc219475d80721d7288ec187020a04ba88dc0b5018611642d5469b80461a6a88cc35d0051445e1f0851106ba14ca88acbb304e63fa2807c019004e403a889c28f04bd44467fd8b10a21f43d4780510d8c9a0a3c12b910b8cca0d22700c1f31c0144262b08220a20f2cbc03c44a18c6640c425082e4a20b09bc102469785be1a5a5d9c2730b2929de5d98a7695fb2ce41788afca1530bd41924b1ba1522c6c3284dd59baa3602875cffb1e5143a687f85ce960b43a45825037897e40da689d0eb1b1a344c714510383aa194218cc0b501660c625d9cbb3043a2ce27f9c5d11fe543fe14f90fea2030af42e750f5816a02dc2ca4fab8ba23eaa875d0f521d543fe1508028a1fb09c410246e18dc201e287dc2db015943e60c990f7897e43da582cb0505f62b6287bc43709e12cc659a857b166143d6109820d1b2943ce15085cea1e30a6c7d250ef82521252174c5d705d143b617a82e2a1d739146898d9a86bf0a8c1af411d80a20472874c2f705ea2b4a081c1030b9d317662e88c0a1cf167412b4ba9944a07e45d450e586de405a849c1df212515962828564a1a310c486850e384ca0c6a870c2f7064528e61b990e0939b273451c50e186de2d4a227c36d1915110622784410189437e32683488d2f03d434b50dd82163b12848d091069d3c4e2e785158a2a3c4a825c5e32095436e1bf8474a097141482547878f0e0d3a867c5d303be19843768eeb05560a9408585bd219e11d286cc56f08291e1e34c87869f933f2486650d783762f8a86ac5ff213535962f18d649deb190477a50d3989211aa868c08901893ece14c8fb2a083077c8208a40a19f0d9429250cd8a0a159a863c1db218d432e0eb8884a1930dbc75a50c7a03e31bc62c50c583be430e6958c58983f19b42828c1ea18307e429f50bf81ca01da7f6c5d31fd942f6024811c88db043c23650bb8182116285cc26d0ee542de2168f28a16b0f241b2840aa1671cc475a4b718bfe17f45b850b18b7e4292625c10f1896315a81bc437206d42be2fd85fd17651a860878c5687e7116c1e5836b086e119c1f986a10e6542b62fe909a9dc73b8c2f6509f8032009c1ca4ae78b622b9a614c5db1851291e2fe909e8bdf291c35c82a50b7216cc2f74aed8bc6178457650ab8532178c15950a984f20c8a84ac43121292a6e25f84b715353b162eb8ec49f733ee47944ba18bfe17f45d04a478f1a291a7e9cfd308253ab62ed856d1d59429e1ae83dc9f6b16fc7da50a583aa0a927dacfb508e9428e0e88fe2a143070c0f4509f8bf617fc5d1509d83aa407a84dc5e31fe9426625f896ea12f0d741f050958c7e18da7c9cf930b5a16e460150939182353e74d87830b7a353a848c5b31a55423e2fd908d8bbe41e27c4cf890be9422e0ed88d8a113079c0f28028972331bc58a49b983be076c4dc4b7396e612ec25b8b7696e72e4425f8b7299633bac658462f89a618ba843c5170b9d42160ef81db137d420e4ca84b713152a7654e84bb155942062e88f52a0ff241c25b89049f2717447c9507d886e13b283dc945096e251a83cc5d10bdd3c862e88f20a0ef17b4839c5df0bc2268a5bec5df0bc22df2511c1d5144541c66a98920a0df25c425f8994a0db263c25f896aa0d7251c25f8940a0d3265c25f8972a0cf241c25f8900a0cb)) (q (ReplayFast.packedGroup 6 0x30ac20f843b183a1c9c29d8fbf0b0233fc37f41918bb617741f2819100a60e6a0c8c13101aa30648a2866f0b3a3dcc615841f0eca307208fc0a907a61bdc11e88550bb61ef408f829105120a3c11784db03220fc42cf81310e09167e2ec86b2832303540c844db81aa176c2ee805307360f940c8c6f50d021a2c21d8417032102a61e986f7047a215408f85db0bba0a3c2b8822f0e1a02a48e5805307560e6c1f2844b184603245dd40a987a61b3c26d80a91846167c615842b184d02a636784db01520a3c091811f0dee1c341e9823d10aa08bc5dd83e5180a30242cf8ca11aba10ac6ac4ca1884a0fb46a14c099a760fb46aa46cf8dee0f4c2b885a923ce321a26dc3d30d9e0a3c08f870d045e032426d8bba8e1b176409882db23a6346226dc3d309b61b3e2d48c228d83176416d8c1489b70f941e986f7047a215409185d9051e08bc6028c0907da34ec670859f1a86136c09886b385b6343a26dc561005a01ec02b80690cde1acc36086cf0dae08845c78d3f0022136c3864c098b523552602c61b07ba0f84060816d095d1bde1e98c090dee0a3c31881310ffb08bc38246318bb218c237bc277234e2ada1e9c59d0ffa092465183b108361bdc1208c91052232cc6028ca1194e15841ab889907ca0f4c21d4ca1809a176c2ee919c980b09241208c910ffa328c1d8841b0dee01fc08f8289051e32840198c0487a71c947ba83d2980b184431b8caf180a3d8c64e4c0580ae17640bf86d70cde47923fec24904ee2ada37bc24904ee035455b411f85120a3c08f80d1019231a437b8c04823f15c42d487fd023e35041248caa9a83321c655d1a71955321e1d591c51a760ec469b411f8ffa16a409185db0bba0a24147822f023e32ac69d8c870dee08f402991df184621546a08bba823f1ff4091828f045e047c8ee91db18fa478460c51db847a21542ed85d90bba0a3c117805307360f948f18c0523b62eea8f1c5db00a6177411e885507360f94091828f045e477c7988bbb17fa00bc8f451dd9812478c382411f8ffa176c2ee82491942013408f919d86ba467208fc7fd04923284026828f23c6048c2ee8ca723ba01a4017811f1865477620c85db0bba19e4345843b07ca0eec1c947fd8b520a24147822f006647743fe824919560ecc8f180690cf20924655868b0e2632ba8f1c5d923c51ff6117828f051216a48ee803302461ff46118c090766477c8f4c0690cf21a2c3898c26a2bf0f9c8af47fd82460a3c11787fd0766479e1d78d488ffb00cc2ec91e119561ff433f858123cb01a48f1c1310c61478638291df8bba04c40998bb51e65477601985d918d2321c37b83b3180a1ff433f858100d2476e09882db18e9048e07f8122a3b316a468c412382461764147812505b6176c7a28c991e66176c2ee91d79992219c8eac1db10c5048e091828f0bb2049416d8f33052204cc3ca8c74a3a7060c7f74f338bb20b6c61e4123802e0a447998122a39f076c5124123851e0a4400b91cf024647462ec82d517b93aae3438eaaa39f01bc8e351cd9da610ea8e5c5db0c3a177412e8855209947265f58be704b9471e2ec82db17b92156013801b10a9471630d85db0bba0e4c029841106ba0e628e1c87b12f6043c48551c19f1624428dfc86311aa064c46551bd82ba195a8ddc10902d927d60749136938f271c4d889f49093039c03b41af8032009c1cc40b9817202c461781ae907f15cc41f47cb8fa2130425e87cb18b61f6a41fc4cf07162a7240ec5ff0c02207241ec849107e12dc41e4849897612fc42451b98536312a6cbc235046637a26c5c3090efd35be33f8d6d9f7e45626b5cd6d1b1635ac1188d6e9b1708cc11a8d8a9b1308746464d6d9ada362411b8d96a36f009c01282a295f715c457d51b5926a12f449851b3897a25e28d8c933097224c21a1c603068546be49984b7126946b625f89349bfb15d41c88dfca3570974070809ea353144c0f28ab8a34b469455451a78762328a8d2c3731541325606a80d31a012ade65585a91929299e4ce81db11b928ee1ff88989447274455b81d714751d5e0298757073126e64dc8a2314cd468e0ed88d4a343076c46d505d8b7a0a924dad05d0bb617748d089b4a0bb176c2ee905ca343076c5314223844645628cfc09904bd1c0e7b98702a33b0ffc1cd519b880a2262444c0cf22b20fac44451998a0630828cbc0d5228946564bf810f121d464e0ed8c5ca18317a48604669853619a28c8c10b1905324e2bc8c9295a3077c6a74a7595a229d28c7c049014946360ed8d4ea3170bec2f182b3181e2302159c1f905654626307860b04ae38028c3c1bd1129424e2ef9092a2bb45741848eef01f6068c52551858bba18142638624a307175c48740a18c3e188c12d40418082028251aca4d146a076c4d75181a20e0d7403c517f85f60a74171479b889a1e6a7a8c4291ea145f6136822ca28f17a40fc9146a2f7191489a863aa2f328a44eb81df137d2afe0ea81d7157d290e8bc8a7903aa290a8bcc1db03ae28ca8bbc045214145c60189170a2eb00c403446c78d36045a0e4c1c90409040e081811684ff1b1c13f51738a8a173a8b8c21300cd45be808837aa2db00b4034516b885a429a8b3c01722cd45a614e82e483e3014c014838103e1459e012839686bf009c012835e9e5f01fc1188f2e9323264443d81931295) (q (ReplayFast.packedGroup 6 0x2c846de83131b7d08066e286c31b92336c6dc82af040236ec20b8059020a36cc03e835b1b9a10c41c1cdcb1b8e05f460e838286b7105c082835b1b651b0e15782011b76105c05b81251b82336c6dc81051b6600740b48dc51b9a0d6e6e5853b02fa1e82157c1871b920abc7048d68855f061c6e48c5519fe36d2100c023045904960828db301e6008c09282011efe0d6c21882af1b950d6e0828db3004a08047bf80f30046372c5ea82af9b8e319c16f82ae86b3372c2118ea91b8d08060928201020a36cc0bd8cdb1b72016403e8f9f05631b0c6e54201803a05940638187018a10bc6e44125820a36cc66d8db9003a05946e68125018e061c0628dc9085a37146e58dc709460802157c22d1b7508065ed870f0e1104966e681051b6605ec66d8db900b201f45fd8bff1aaa32ac8108fc31e7e3efc0928dc50a761c345eb83a91b860eac008835b06b21c6410082b1055e44c46df85c11ad21e0403285ed0bee22f26aac5351b9a04146d9817b05de336c6dc8059020e005c0118c0117fa173c287822d1b7606ec16f8d550e2e08bc65587a103da36dc0eb8dcb0c7a18b45964d5580fa3f44655901a99b71b1466d4cfd97fa30048b94cdb8046080a60ec3b1183a35a2647c179191d328e14f9086985708448a74c059b7206dc6e28ebd0d5a3d2c38384290a76016438683a91b86002c0238dcb18aa36d40bc8fc3018e01ca3fac7070e191d2e0a38fee8a47148c0bf81791b8236d46028165028e1fd2291c3b1030e10a402d807f0dae19bc3a585230a7636e45f38db7006230ac035452380fe10a402d81870a451d2e02d81871d4a1c1c66d418781aa03646aa416582ca37120b9c0331b85059667e8db902e6061c6d9807d02ca37240c18db501b2372c02c874b1ad20ec4647474b9946052c3a54f63875a1d92651c1651b92061c6d9807d02e633f46dc8059030636d406c8dcb0756323a3a5c0b300ed1b0e2138dc482cb05946b483c501661d2a1e9d1bd1b7d05960b2818b1b81059665181831b6a03440c38db300fa372c67e8db9042233f46dc805902e6166c0b28dcd07a61b0a799c59b1b9938260698ca29abb07341164d5981ae034c6aacdb518aa35a267ec0bf18022ff467e8dbe9a8336ec6db8dbd04aa08c44d74149829201ba537c2c314dd33fe06b8ca28e1f1a243874cfd858633aa670c53b1b89336e29a90749857098c5f38209185636da657c59b1b9132ae2148dc49367095411882131365329e1648dc0850308c41404c8f883a323a651c5a91b7932862d48dc8990f05b46d94c2b841e36fc1618db8984f05e46e54c238b3a373260ec3ad1b86011c1d58c19829201d20e7c20d036e106c02d80db016e10c46e58dc70102073c6da81791f863efc8ac83ad1b86052475941cf8102106c02d85c322b21c447df8f3f1f8607ec0be82ad039e36ca604c5c31b7a036c109803100d619bc7b98c091b722bf460c4c098b8636f406d8213006201ac33b86cb0cde3dcc6048535181930666e6843122b2371a606cdbd0426036c5f58281046236ea604d0631b8e10c417c8dcc980b0cb46df4bbb830a1fd25c7c0d500d5170e1d883ad1ad2170c6e14771960a36e40de87711f7e0be429a82070d8b0b0c6df42f9876210a41d342838ac201fc59282310d7a3f4434986c520362e3c17c8282968b40fc03947a180fe1e82590c20d042236dc6b48b050c523722582cafd1ad21c146df4afd81b6084457bc3b11ea122d61fb916a8f2b1e546df4855829a36fa3cac7951b6a0b743fec1051b6605f46e5479582ea36cc0a6911c8e9701dc0a4c1491b7d1c3629d835108520ea2382c15d1db51bde3cc80c48b3f17f42cf46cf960a2bf2360ce8f15ed1ace8e088b48d032194475810f11bd167e2ff8601164106465dc8e048247048c70483ed1b91048e1f883e71b8d047e06a874b22bd02a614780a90246047c8e38bcb02b602a45ee811f851e047c0918c5518e9048e091819089b705345ee4191851e02a48e3812923a1048e1478571031a186c308814b023e195c14283bd0b3e347427f8c151a3210541f884e912d1047e2ec815d05b502a605485d9051e0642054c291051e02a43ca8147015302a430d86110b5213fa054c11f0152048c2ec85dd051e31d406884db217a3ccc09984950b520eac68c91750cf21a2c3898d1c89b731d406880a9023e090466d8057026216a42ce8d191a42107c26d866f073645d226dc07f0dae05e468e439b8762344208fc28f023e30540a686c0823f047c3fe839b01aa047c2b8861d015200c42ec828f045e04c416d86c1011a19fc7df858100d6083c65d859d2392348429a8d11083e0e9a1cdc5d9051e0e6c09882db23b10f4e21586d68737047c11785a90e0a308a08fc5710c3a02a40e8825d0bb6176411783ab0b52156c29a811f18460e6c66681c5058634621cdc0c90062083c67e8b450d49047e2ec85710c3a02a40e8825d051e03541d88c1d023e0e6c09882db1a210e6e815839b038a0b0c688439b8bb232ec0c8c14d05b5047e1d883b30756176c2ee822f0ce23f6c37a83e5072634da054c57107a61bdc0548435023e0ecc643411f815203541e986f7047a2154147811f0d8204c40c8839b1832451433c868b08761074613439b87a61bdc11e88550152047c14786c1032204c406a85db00a607bc0de8c0d0b3a) (ReplayFast.packedGroup 6 0x5a40fe80110749002e000866f1ee6001c6de800d1b7201b46b4800504223e1c0928dc901e2106c1d0801103f60ab416e8dbe800f0004337800d1b7201b46b483b11b9205a40058dca800304940b2800110aa04ba000cdbd001a36e41568dcb00da35a41088005084e00040bc8db5176e170c1ac8149000e1e7c3564001800a031c0368d6900ae00240b48dc907620002006c12502ca2154362812e80031d5400083588017109c7b98005018e01b46b48057074e0ea41d8800b176e0aec36b40059b8a05cc092816500d60014156812f028e0aec6e54005800a37240368d69001a35640158db9042205a42cd8dcd07460ebc6e181ff030d05a629d8f3280d700340158db91ab201ac6e6842902d101ae6578005801a00ac6dc806d1ad208440b28afd000a37340358dbb010e09b4062411f80ae1d52035c02b1b7206ec03f841b00da35a41d8800d0422356402b8755083601b46b483b1001a00ac6dc8211040207ec3568f870cde30ac003879e805700346ac806d1ad200ac138826904de37346dd8dc1023e372420f8dc5076201ac6db877102d614d42c2862d1b9505ae0368d69001a356401582691b76047c6e48dc5076201ac6db86c51e79047e1e0811e80d700c4109806b0cee1b2c140411f9b8a047c0b58187916a371a0b5c02b04d236ec1388dcd023e10a41378dc1001a35640368d6900ae05ac1418db682d706f45a1411f80da35a46e183af023e00ac1348dbb001a09dc3628f3d136636da08fc545024a05946008bfd044a36fa015c165005637247d18dc71b8a372c0158dc9001a04940b2859b1b9a047c13381791b6a051c097411f86ae10840408d5900da35a402b8fc31f7e0ea46ac806d1ad2015c4cf866f024a059429a86671b6e45c43628562805700340368d691b8a047c29a85471b9a05ac01582131b6e29bc6df402b9ab201b46b483590056001c01980310dfe370c6db87110a6206f4365904f03d905ae0368d690cde3dcc17c411f9b8a003413b806d1ad2199c6db803104260d6433b86cb181900360068dbc810b00cc1d9811e801b16a40b58dc5062601b46b481651b92061c1d8841b039e371c8318fbf0e4e00346dd8087145e36e42ce843b1b9a2ee41ad8c5f041e36da006cdc5062601b46b48dc9039e371c83187111e7e02146dc8f35001a08061568794810b3714189806d1ad237240e78dc720c61c2c7ba816b02ca08045178dcd010a158429b8db3001a058441441cf82d605940448a2f1b723714774806d1ad216746e68dc906b6083c6db81cf04c2348a0b5cdc518022ff411f861f0c460a542ce85a91b9a37241bb8db91da20cfc0b585ce870711bc1c9437780da35a41ad820f1b6e08f40e7435b80da35a40c38af6867f071440b825c852b0c4c2ce8dcd0b52372414a806d1ad20ec420b8dbf067a0cb46da8dc11b961c4c3168bc10e5108fe6e28c0117fa08fc14a85a3067d08fe2d1806d1ad230045fe859d0b5237346e485a70c4a08fc0e7c1cf1b750cfe19f8dbe86b30ec45c74313862636e42ce8ce11b990c4e650853517d636ec2ce8dcd1b8a01b46b481cf8a46372a036c06d07a63722036cc551b6a309c6e2806d1b86011c1df8c1880db0d441d6841b030e016c092816507423efc7e1807d190d00166e28db9000a36dc0e78dcd15fa35a41e38c04800b016c0c38417160a37342188dc71b9602041ab8c1d1ede04940b281791b6a31546b491590e221c1c79f867900da297400241cf84ee10c46e38dcb183a02040c38417039e35a40188c09106e0aee0bc8db484cf05fc6534225829a4404097420184e2151c662416b857636fa0b4c53b16420026004916507510016002806a829308446158005800a07ea092cdc5024a05a46e682711b7209b46dd82671b7a01640828db304e6370416f8d590ffa01f4079814902d63dfc7cf8173884e372a0a4c017024a02d40b48dcd04e236e41338dbd029209b46dd82011b7e06ec0fe869d1ad201646ac87fd020a36cc03e8497044a19c480d842108360e7c6e38dc918563a840b94225892e04940b48dcd04ce09cc082826d1b6637046dd82df002e02d46de82711b7205246a08dbf03761a746b480c3004a008c7e886850e2e089411781ed1622146c2988dc71b860d5c1e583af00660dda0a4c211029235a2100c12502d237341388db900b204146d982731b8209b46dd82df04ce36f46ac87fd018601f407980250d4a3d2c7c18fc302d6108410041698ffa04940828db300fa05a46de8263062637146dc80590852406c0c38ca0862704146d9812502d236f41328dc104c236ec16f82631b7206ec3fe80c301e600947e88f83044a05ac2b08201892e2c446e3416982d236e46df810700460b0c67e820682d305a45908dc482d335646e5842b0ffa01640828db300fa3f0c7df90211e7e371429d8d091d7904966e282011b9a049400e816502d203140638cdb1b7204146d9807d0a7610a41898db502ea00246864313818e31545db85c31ea235a2092cdc5024a370466d8db904020c4c6e642af892e2c42100c025020a041c0b4801d02ca03146008bfd19b636e42a18359018e04946e080591b6601f46e5817d1f3e1a241008bd51b8d08060be84a31766189c2714169824a370466d8db900b204146d9807d003a02dc20b82af040237141898dcd02d210c41c18dc88627)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c4a882fb122904462728b21090211fc23b886d030e189c17185f10bbe17b421787830f1a21d4439886b0f5e1eb44378bc50c661cbc35f82e51d6a044414d82f518ba1e7c372816306ce035c0b045f193162ee44bf82e5127910be21791b116ae24c2217c5df0bda1e0c7828b490dce2c140e784991ead0b8e482890f120623ec47f85df0f3e17b40c687830e5e3ad41b58717120106e619286f90df63c143c28a56830f21b423b847f09022c843118617030e2414488890f120623ec47f86370c7609cc0dc85f10bc232e448541b992062f6c17787bb0f061e3439786bf1d6a0c941b5818d120213fc2208311182e23e20c3c48108fe21b423b8b210c46185c0c38981126225fc3e886370c760a6c13982ef03721dac2f687830f1a3c1431986bf054a0b8c192832303a2086c0c6827709fe304c12a842f1236038c18880c48ed717845ea41b997da178465c897a830f13940dc898b10ea24cc11f818717d906e625c81b916ae24f20dcc2e503722ee2172cd1f18ad06e614d84b909ca31347c58111021e043431d87af0f5a21bc1778bdb0f061e34782872f0d7e0a9475a832506460d9c06b863302c30b94171816103721daa5edcf0b17ab32e48e1486d88ee120459082eb128a250c4a788fd10da12e48234bc59102219c373886a9783213c7de4bb9a32a21fa5dbc4e711f52eae300908097470bc48b44947a3763b9c0b642678536099a2aec943097a251a066c0cd0ab92e7e67a91311727195c20a4b8d8bd6156a373c6e722452e2e178902c970317dc6f14b61832624d25abcc4d168b24c4087886a9687386470d8d811c22387c6ea8351007e0e923fec7fd13252c863118ab4962b334c25642a998920aa2582c2f50d052bf6257863b1fbe2bde0c491ba956b213c2574aad909e455a291c5c70b9635720b7c52309610426084816e8ddf0bec377453f8bca14fa1b0c3611d512a4625e905087b30f6425643a38c9a0e8a547c41b1ec507fe27281fe94fb039c5a2474b83061d2a53ac4cf21b507ce7be81f28f3715bc3cd4a6f819245b213ac28f04e9297609e8a7c93eb15c44fa49b3899a26ca517c4c709590c4e1e183129443038c8cd44a18c02128250bc5712219282e1d68ec8850f0bac14349fd8ae23be22f7c5d70bdd27e618590b893ef18142e749f585d6444a1f9c4b907e526ce3278cd6933f15bc77041bf83d607bc0df80a0917b037c44c419f833e03ea199c04d06ba0ffc1cb432986520ccc31248b584da27ea449c17f0c5a3a9a42acd451cf9205e13782088ffb21f40c9894c8f4312fc1b98a748f3f42a444988c08f2f161c7a447958ae20a3c3449112842f07e410b45b5a0f217b42da8cc08f2313341a147718a1e2ae23aac5db1a611d0e21887208e6f17dc5fc47298ae232da38cc04d19cd04862ee81208e2f192c266873682d30bac32681688e270b2c097453f8a1215ec29f471182f23ada387c5d30baa2d5a386c5d90b9d145e28b822c8e17041c1514709a2fa09522a1c4730a851bfe03f90028d9713ec38f46c580a21e5a08cc05108e60462361c47302351a962f190788cdb076c1a7c5d70cda181c34c86b920ba0d3a34ec057026d139e17a908f11821a0c3c684e70d7e42a2344c1eb03de15c42f946779cda39041068e588cb712fc83e4653821e250a2e1c6510556043c49845a390c6076c2a7887b162a1d6c35c865110d516462a390908b0b164431b45638bc23f8a291c4ad02dd00162128004889311242918a0a8a8701447db83988a6f022c1198c8c8a4b2a3c1b98a908a4727e4224836b13f911264fb89f8882f037c05143d3882a1324588840c87a31d0c31d43bf88460f421d2c359083634ca1d1c2eb0ae246121c6c0df06ef012404f435b898e291c23d89a9067f174425a8f528503076c14082aa8627054c4fa42f9808a01d216ec36107c10aee0ed82b185363f8a14ac56f0c963a5a090c64b02410a0e1c68d8484d316d474d423f83fe285c0ff8aad03fe17845c6918d0a962e2a0ffc23f03fe1c8211fc5e10bbe16cc2d78b93173e09a45cd8ab51442076c15286d30d32149411f855116c10a06637852484d3177c2f0854b173d07fe0ff85df0bc22e7c5d1854b0bbe2ad45cd85df144216cc133c1db218508fe1b78477170108962bb825504be188c7d3841084031054208835d162107fe2f08587130d07f60128efe83f7043c48341cf92ea061e087890482e710b41fd8f2882d711240d94169851e0d120b2c5df08ea0d945de41498aea14ca092c6d1213901b606b8f2c80d71734165402b883a05fc36b401184e62f12006c3ff212d002e06b8fc2800f03643c8400586a62eaa000c005018e01b46b48057024a059400080ef01d637246da800b1ee60ac400385631b7e0b046e08dc502ee0ec479c400780220ac40058005000203ac6da80c700da35a402b8dbf058237040bb86d700fe36ec0068db900da35a4015820f1b6e001400080ef1b92031c62f8dc3228a19e43458006805700346dc800b1f0e004415686531b76001400080c700da35a461a865b1b6d004601580111b7100ae6e2800b1ee6001400080ef1b9201b46b483b117ae308a008c005016a30045fe8cea80171c8c003c005000203ac6da80ef1b9201b46b48dc51b960ec438940019b8a36f40068db900da35a410880010cde3dcc7c380070016) (ReplayFast.packedGroup 6 0x18741a64231846237422a0c0ab04bd06f6022854100e602d433381bd20b100161f280048b0710641f584391da602422a0c045037a155c0f7416b8aee05aa20fc41f087d149e02281ee8a1b102444c450b809607ba278c4bf11a910be22b85aa844306ec110416380fa1caa0b0c16302c224fa07ec62301fa0d340d1801085cb17743b742e39d1e3a4c2f342a7a08227640eb81db1481080626089548373365c0004149831604ba033c02f01a204cc033411188223b34205410983b62e446a540ab8c462c8408881090372080427882e3210624f4300829b015625fc4ca85d70cfa1ac40a4899b08f22584762810b08fa2b3443f90f912e105262eb86610dda268486e850314be11d2055c2e3021224f430081111642420c10080ab133619b446d40ab85c6042449e860102222c8484182010156074463140ab85c60424055897108c20a9c5dc8b21131604444ca89a507e6121c4b040ab8402175c1718109022224f43008b2121061984398810905c606e44d08b2113161fa449e8111132a13c410086230c423ad41b281490a22236c7e9809b015629640958926854f0b8c084893d04020a9c36a8b48854f042459082e313161aac62b41d98bca134c77d410d90de46e449640ab85e2116c14c85ff0bae17a48a381f90db61b7c33586dd1e0a18cc81886a30f561bec80f82a703b2286c746850d0a1614248998323021a2c9435b86bd0caa1a4c055805b0b061502171c4890a4e0b9430b847b09e208042f882e3126221cc2178f051692170c0ed849f8aaa3322217c1930df2126424f42e3840213c423d82e50a4e17c4171842f03260194350810f0d2117c6464886323722342171c5f10dce312c14d82e28dcf15644aa45f18ab221ba293c4f105ca2c84088847b04020bac24485268bab15544c2452792ea06b408d88750326043c5c042e596420444100898308f624d44bb82e5091221da278cb2105d62514175810909e2253c23d894289e30424175894f05d6080449584891f0a0b92276c5ff0c022a0a100c20102222c8483f855908f623fc48185d50aaa2424872890c89ab1554484440f8ba6405a100c109121d073e3118621040106e659081b90212153c4c541b9821204440e785510a9e042417581b9081e24f443f896108fa25fc22d84d50df21d1c3d284ed197226a2276c4b70c2e188426982f50dca149c81484ec89ab1cbc548854b1335103e0c9840f064a0bbc31c854f127a42a44d4449f926242a44c0440f8dfa1ac456a8cb90a9e26a20e7c54f132906e62a7894e8213073c0848c83022224d45908111235e073c08481b9189a24c20dcc2eb12562c8408881cf0212185c49981b916c211f443541b983720bbc2078c030bbe17c2207c5b30bda1e2c3588ad50be10bce11285aa843f178455841cf96422414088890711f60bac47e840f1222073c1798866839f3e540848b21120a1cbc62b847d120506560c2863a831f039410f410982120444590907f039d042624f810b05d6188c3078109031e065423a8e5b07221f1c48a90ff09e231820cac2eb0212250c1758b210212251422d818f0e720a6c0ca81d10bea1e0c3978eb506ca0524287894d1f56252a0cad0f10e71063e084873905d6252446581db21e104260848487031e04440848479032a25dc43982f383260bca24cc6f922a23bf20cac18f02121ce414d8b2108c2043c24388750f622f520c7c7390c0217440888b21031e06544cb8b0511821b9c3c184990ce506562fa8739164204440c784b70c02174456b418f8fa61f544c1898d0f3e2c1426a86e7031e065407a8f6c8d3b26140ed88d289e304ac52c44ef825600a2207c4d316090bce30b87ac82130444084847d16423cec0e7cbab0e71042639c8b210c4608bc3a4874f032604240e784b719b217d417981930f061e2c3c68f050c661a3c35886bf0ca2286c34e84f109de103c19341cf8216073c4c285f508ea1e0c1b2875319522622084c74f0e92064c39c810b02222c8411781090bc217b47bc87830f1a3c1431986bf0ca2286c77e82f30ed63cec25b84bf159a259a3b5c1930bc217b43c5868f0d3a1ac427884ef081f036c20e8f2d042604da084c1930e72180424f810b0bd617440888b210c46183c24a84751cb62b341c8840f0a1e042463087d721fe2472207c95d206e25b2084c62308ea0e4472d82eb022206b4590861d0c1e143c16d913118c204247058e2109463874044840f21d2375448b474f8e921ce414d8601093e042c59086230c1e21d443484b70e9e21e43b588730f62470c28785f50f063e9439781d11d6a0d940a447b188b63eac43e476b8f6211d472d839121fe30a4802887a8e9f47547d24749822221dc39c8601093e042c59082eb0c46183c48f89770fb6260c23a87490e9e263c1c88e5b071643fc4b48c29097640144c8474f82221ce414d91a31f491d2630b879f0f5a265a39cc111126a2c8408891af05d624ac3b5847d0c2e21ac0c989330fa213bc39c87490e9e24e43c286bf11823bf449f82ef0b0e3bba3e8c4d3127e1eb631d82ef19b11dae47d849f122604a45a2449f893e2c8408891af1266435447d45f18c7624fa2d1c5092181127e1758111093e2c842f1907b0c0241e224fc2f1182d10be2aa88790b46219a1b3d1c113010b8e2ac892c830f11dc08d4111890604420b1c49f02c3)) (q (ReplayFast.packedGroup 6 0x11a62f185ed0f121a8c4c8850905c607e4860916308d22bda0f1c327036f09dc1068257038a384a01dc1ad0bc617b43c686bf0f063c142f582d9237e02ac4628e11045e178c6358327007609dc12b825f038a0a147098d81036e1bb40f1465991fa178c2f687831e0a31ac0858acd20d6118a28ec55701f10c8e7a390910b55062613b859d03120c8a24ecc7908e211cc31282531c32169c70f80331c2a0ecc1088d2686ab132c090849d06a9126e2b880b50522148c12b40f98bc617ac16c85ed0f063c1424d80f90a3a332463589088a3b24242f185ed0f063c14635810b203e1e3435f85eb08ee338414181ad10f211e403a83271f821ad46c0855b05de084c31c8a2a893b0ef405640f98936178c2f687830ea6316407c88f10bd6178c2f687830ea631646548365093a19643b385fd05b2147435246598236074416c81ad195e378c24a83c10aa20f1c8e18d81168607e41098e131e8e385228ec5710c9612d462f844d0f3606cc1e482850aca02b42bc85ab049a02a4312449d83b604d609a88d0807f178c2f687830ea6316465487670f021b643198f050bfa3fd48118135007d126e2f185ed0f061d4c4a48c5911fa076c46544638bfa420222fc9b1138e075c51b4355824202b423a848b19690ade4af887d132643e44b741359d1e1e042fe85e30532118c7fa40f98bc617b43c5868f0f063c143a985fd19521a941b2851d096a11dc23a8caf021604d4433403f807e27cc28285fd0bc60a6463581d31aca0adc1aa80f90cba196435d845f093612744dd8ba3148933862fe85e308ee2f6a4b4d0670ce511962328faa8a3b1a9425a851c90ef25a44b3451d9aa60d9428e887698c70b346314c1d898a30724aac56f12a910be325842e883f036c20f42b38bc20aca134c5ad04d106ce22681b287b313241ec4b598c862d6266dc5d7229529262fe8a4899b3015c7954cd78ba2460a662c4bd20f1318e326915c942f0bac50b43a587620e9260fc5fd183d14de13b8536800f05e4003451f8bae40ea283c60118c50da61b485070a3d21e64a488790326263a660c91f032621a2657cf5d120d32ae2b88120820328bc1ee80c10202455a3bfc77f1f7922b61b7836d115917061b28ca888c717442828bbd08c61702653cb372101328625b89849913246c25c891c990f262425d896e9647184c30b825685c715ec171424984922c8a633c10b0df925a625b896896af2d5c4bd4c5f920613044804c5592fa13044b74c4b831618ea57ac5e30bc22bd25b3c2eb0ae22d9c13a4c498c0217f44f74c2b930213044b94941928613044a04c27a07a246a278c4f1119d308e4bc84c112d530760d084fe912710ac4494c19923212fc48f4c17a132264a609c91b098224625c5cb8b11a12c562628b14976744d45d94c1181be096a5eac2f717aa1a0a607c57705c92bde60890aa8eff2bdc3bf4c0d8d6243da604c0e304b530162ee8f1282ab28840aa84749803038c8044bff88fa0b5a5fec985097625aa5fdc5db0ae61e424d9c77f136644d22dbc5b708cd2fb65b3825697b741b483c4bd59d1e1e3435f82e308563f04870817900d92f162f18299021e300a58acb150e412e065f58b80977740d4481430f861e163c31e4b918aea32da5c5c4c1119d2e06102826304ad29c62f08a7096cf402412d4b63a1fe31825b0c451088603125acc3110c752d5e260896c96a315e431e4b4d898a18920f6c027003607b2495c60112552d2e4788dea968b213c259479585d61e52595c0af03e51116222845501892c96055825c8a17095c285825a964302a47ac4b058df625d2548c12b022d297e2ef84b709a63b8a52bc2ef220d28e625c8984925717f45954307860e03123acc92b12ad08063ac82011699288e14c90a293bf12e422d90d3169126e68998ad505de063486f415f85f63fc48b4815f22ad265e3278c8892b3096c0e1850a821b043423d894a92ab0a4c778494b92c2251e4ad893991fe1d468c688cc8d2b1d4434a90cc925712ec4a9490b92b212fc4a9489f816a3aba43dc87b113e0fac1f38dda913f39dc1f88ddc90f7377c73f83ed1cf121de7da8d6490d718e42ad47fb85261e863cc917a8e1b038405144698af20626177863c82930dcc44f410d821a11a43cc85d90c82180c3d084c90c6e3f1465c818909660d841ee870d004a122416281488f432ad408641898312251a234c10d08d21c3e2648ab488d325543ac87a112b632e43d6870f0cc21e14234870f0f62405c5b644699e162d442348b628f432f0408647598982254a258c7fb096116c62bb8ece88d313041b987a10b5e16c43ac851e821b2554435895711fe122408642a98972116c08782a908d121ae435895490db08b48be826b1ddd21ae3ed84b912ad1f6e3d6908112c11f461e586908f8f0bac1a647b196b228e45b347ad8bfa257a0d9c56f03651eae1988bba86eb0d441ba47a58ade0b923b7c10f17d91dae7088e3709d238d23a7cd811b4a13a46d147499bda35d41078de88e73177426583428e570ebc71346fd898e11d21d0c41b07411bee2ff913c8df315dc12f46ed81a2034c7bc46e79c6614ec71c46df8c96114c2d546dd8bc2178c4ef46db9696156a35bc3111ed10ace17882b3181e3c2a349c3eb0de91a46654866b9602159232ad1b3131d17c64dc8a228bcf02ac12b45c38c22) (ReplayFast.packedGroup 6 0x2ec62648b789733007c01085189727188c3108285172522de60080a082db0294051801702d922c645b83cb11612de63018ef494932de45cc83cb17611a5634a8c588f2708743c98c93149109260258248839b180c0e6886c8b2719141858592851315c405a828904d62fb412d84070b55197e386865f0b5532864798348970732844c74b7797060dcc5bb444188823aea67fc1bd19fe01c2691c0b100e11ec65b787b08e7b174c39e471d8c823f9c7b8416d816605b204ecfd300921c7404e840b016e3eba68fcd0d0bc22d5a686c5d120f217b432ecf270f0a19721acc03106b134260dc8de699ff0c641654cfd813a038467044b991d612e4476406d885601b2675c94f03262652670d0f5085d2d7e2e991988e57360c6bd83b30e552d4e5b68b5307962d7a450c5950b5505264508149114d330688e915698a336046288e18995f030c7e74b3196622ce25c2d1ab04ad2dbe5b78caf17091e6e3cd897e995f0dac1b78b7896df0db41b78b6e98f7200410e882a969b18145a64c51875e386a5eac5d31d8d0f661ec84c9180e00a2596c601165920e6044808310f620e248ac60d0c0a182c03c918112292e8e298855a96c7178c66248a5875e38fa28ac5150a91228e45188ab09a622925a8c17522dd28b67dc802507c121f643e8a2c947b2d4451e83af07663a1a5a8ce851b520ec47414b439a7a38141d78e06832334e46bf4123824606447014b059ae208346b94af7804a0e62522cc4707d129062b685130a6528f66d583ad1b5928365068d948ec31d845f38344947323cc07d4a37899e104a506ce4b0762393a4d8c1a714951cd627e873487f30fe4896499388060e4a4b7ce33076238d24afce291ba608d472146f786161bda4a6c3f91fed247e7318e61075e366a48ac4151e5123ce05a80bf035523968478a14919736446c983ad1b1d19ae3358c5890ab154c26e83ad09bd1e1e42a87871abe368a45dc57305c9226e0748076910b17341b1487d941e0f2c50f483d80ca11223dfc5771d7d1e6e25c898a8f0f34d41d68d9e8eff030c7f446ed8ba6439235aca5916c51ace25f84bb1305197658289648cb323a425d88ec8cab24bc25d8932898b2d642628721096210c41ee8fbd004a05b22ddc9050972240a2b2c8d30972234227cc7530ece32a485a8564836f28e44bc403f9bfe43da01dc03b007e249201dc1b7090600ea235c55719b90bc656888e0836f06dc23182f1007e309c01f803b0716044c0e8891f096e23e448e8c671f11044e41f8acd1572044c08a8a58836f00fc0db42f1807e306423142b585363fca07ccad111e500fe2f1803f01f217b43c086d9121a0a6449d82f1056904e609c88d8853b180435241618b7611aa07cc94d007f13e401d847d007e120c0b085e30bda1e0436c80f911c505862f185ed0f0618cc2fe8e25236a1a9207cc2f1053900fe27c803f0caa08bc2f185ed0f021b643c18f0502c20a7447d87c10f7e24fc07c8bd4853b178c14e82b48cab02ac2f185fd1d5a12d483c465385323fca2aec0870106097215bccdd1b2900fe01d8483007613e423e82b7177600fc32a44f98076120c27c855d056d14762b88c7a89f311f401d449d8c4611d2234cc511079103e25f898286ab3374426825e864f240425d8904864b1dfc2e742e386ca103a15bc5e31e4100ee01d89250076178c2f682b70f063c14171890d203e075447942e38076236215bc03b0bd60b6417180ab0bc617b43c586b10f063c14486901f18d623640ed810b172e266456685750aae0d5415b42e38076253210bca0d0df6287209cc1db203d00ee01d8869042e00ec09c88c711c223e42fa878d0d7e1e2456382791176075410c81331f1104e601d8139036e00ec2fe9081096a309c644864b0c0a02ac3aa41398bd60b6409c8571064d04e61718217035a17ac16c803b0bea17f43c5868f210217742b8822f198230648d4838b0aae152c6c38207021602ac709849d02710b8e01d81b791f224840db88c6842f00ec48a41b78a0a076c3c340f98bc6407c781820d215500ee07c851d05c606dc01d88670bc617b44628789158e237c47f827900ca085c803403b85c600ec2f185ed0f063c146358469213a11dc34041b7836e0b8e01d85eb05b20c9427c88c50bc617b43c486a3200e142486082e30af21c8448844f98bc617b43c486a30f063c14635854b08d211dc8e1850921820b8c2bc84f90e421aca27ccfb30e422602234cf0508ee218c7d988d0864b178c2f687831e0a23f42b68325064f02ac1aa432598d6078e7c28653113500ee2f185ed0f1a1afc3c486a30f0600ec0db81e3064e32bc45d83251f82152c51e82ef148214245a890c0864f06b42f185ed0f1a1afc3c18f050bd60b6480f854b08d20c9c10682131c263604103801900e9078e2f585d1237e12544628f050bfa31ac0858acd119a235427c88ce836f178c2f687831e0a232c47e909d11c900ee0d6856d0bb6178c2f6878d0d7e1e2c35885eb05b208bc01d81d105f206dc6a98caf1b02152c24a8f3d0156384c24e8acd03c6084419341e393a222144e490f9139506de01d81d10bc617b43c18f05203e23f201dc5eb092a152c0d6856d0a36178c2f6878d0d7e17ac16c86590076078c65780ab064e06dc70841e3835a178c2f6878d0d7e1e0c78285eb05b2407c23480ab03c5))) (q (q (ReplayFast.packedGroup 6 0x4841d1869f21d6085c29c83cb11a51f2e8c687ca9073113c2458483081e20e434f88d6907333247d489368ffb0dcc555448b89162442386d05b0af244e234fc2eb0ae20a3c13a89f502423e044298a4509b1122e227848b20ce423a245c2eb0ae20a3c13a89f510a6122c0908f8109b20f8c1f4820d1189122e62f908e889f1a7c227848b0cb72b448c689c089172444227c69f089e424c38688c2889f1a7c22788c10ffa1e0a227c69f1072196c48088c10f061d4c462844f091623fa32dc65b135520e634f86fb8df61f2a386d0930cb51bee37d88c10f0617ec8a0469f881e2674207870d11821e0c2fd85d108ee1a7a386c40f0e191ff62fd906722811fb66378d468f972e2c847470d9846423a37dd18d18bd1b8e847918d15351a7e83686728cbb103c4ce465ba31a237a249c4930ab519668db8ce48b6f17ac207847f0ab5160e3c38838858b0b144fb449d89820dac24e440f8a960ca21bbc0cf0b050cde024837686530cdc23b832908fa2ab42078b7110ee4202207c5d10bea103c0d685eb182e1ff484082db18ed168e0958228893b174424e87830bda16b4573449d8e5e16da1dac5c90a650cde2d1849d076a02ac7158575007e0cdc18786b70e4208b44fe8b850106196219bc5db076a02ac2ba8b4d066d196604a8a4a876b0ed42d1849d8aae17ac24a43b58ada176c19483b508cf17442fa865d067d0ed61768b4c867f167c8404337948e41cc68643298aae003a114c39107021ad20eecf67225d003e2a5800f007e08a41da800f052601dc2b681dd0bb60cdc65384b5015a0ca41a0800f007e07743268659066e12741a383910702183c09586b508d2119a19bc64d0ada176c1968337230a3d9c5238079067e189232cc47703b90ed623e81dd801e0a3c01f800f03ba08a42d1811b0e1a15b471582930a6601dc28883b48b4704a401f449d868e1884299916100d50ed609585a283bb0ed401f800f03ba08a62ce8f4883bb2cdc8059080833b427c520400f8a96003a0b7c1010df9003e32d803f001e30b423b816f0aea0bac12b864d02d20774520866482df0b342ba82eb04be19343f68a170032290404f8a21221d003e01f8c2d007e196c0b7864d0dc608a437d856d1a9638043f6834d0c462ad407d819d01460c7c1568d410cb232346b5849d148244144af800f123d12762ed85290ebd08a623e865a82df00fc61686fb007e0b3432686e30cb61f2c0b7849c833b08a40ce80b50d3d127659b803f1142127408585f50f063c148409067169246ba32cc6590bbe29c2450c60f0a520af4630416f8c46183c2ed810102de127429490f28f9700fc166856d0c9a1bec3f687cb06911fb64798ecb0e3e22823e5c2c1007d1bee23b865a8cb32cdc32c90788dc715b47fd8eb08cb717ac01f865b21dd1a7e06184591e01196e2b683b50c9e176c29985c90a26196c1758257196e45f4332834909ee16aa32dc03f025600fc09483b5007e193c6c5811b0a66144428980a319c201dc2d1c05500521f2c233d08f0fd911961668996876b00fc6c58bc1148e0d9413e8c2b09060ed42f085ed0f061cbc69643f586722bfa1dad1c3170e3134561427d8bbe34320eec2eb04be22f41a6419793f208a201fc197007e38ac01d81dd13ea214c2a5803b11a20a3c10385eb04f907762a58197007e2bb42f687831e0a34f4468403f832e00fc2a58e2b040e00ec2f581dd051e27d442988c704fb344c16b815b142d07760ee8197007e304c2a5827d0aae24641b5891684fb09f43c185ed0bc2248a13ecf050e5e119c46390b111c1077647c803f807e065c62f8c18807f065c0ee900b0a9638ac103803b0aae00fc85688d8807f38ac326831f007e0bac14789f504ea33746898ec3221500fe69c88e711de23a469c803e83bb0a642f1854b032e077462a8b5708ca300a0eec5e30a96065c01d85ed0f061e2478286a30aae423c0ee84830e4215e46358fb3172e470c2d1886283bb178c2f687830f021b64397896311ba268c4b9836b03f234e469690ab11ee069417790de807f0dac01f41978aae0772030c0e704bd00fe25f85f50f161ac43c4869f0f061b8c01f84370cb60ed41fa817900c201940cb41dd84fa00ec0ee85eb13ea09d41478cdd038a2ffc689427d918e077401d83a304fa11dc27886fb21aa282237dc54b0dba17b43c281dd00760e8c2e886fb11a509f623b81dd0076176c4e889c9139610dc13a864d0746273c52f81cd13b107760ee88e103ba359447484bf149e1a920eecd6903ba11dc6af41dd9186231c01d84771ad2152c36e85ed0f063c14635810b203e07743c586b10f121a7c278831f210235042ff86010bfa28741b289e913ca10dc87b865b076a05e4099827c93d318044f44d6988ee419c60cca87210116e62f687831e0a42748528c190b7241e2527c5fd0c02293a6afc5f51e0e357a6b2c47711dd357e0ea909d183217ba50ec6fd143935668478910936306844d84d558aea097a6a5d13100ee32d4072849d069904060fe8100881f1e1437d87830bfa103c3394d2d9102244469689809a8b188c12f4d418f5a242c8404d3d920623ac84e891a9a7307546a945b78b6e19ca1bbcb8506ee02d41164b4d8c962d32051c0a321ea197a69acbeb1a2534ce3278b4c9a6344a47174d27a35a24ba649c2850cae10325c9c3bd1725) (ReplayFast.packedGroup 6 0x23be00b8af680c30a1403080768eeb02d43ba48e98ae63a5a472c81721221ed2471c05700b63682194cacd0651238630a8bf4918f392c2138e508dff016437f48c398f62172459c57b1d111bfe0dd86fe915f22e412f48ad8aea2fac1029161016a2fb2401c8030a650a1e2ba801903ce026c14348a78aea144c0f28532914330445f643418c06168a0eec56d0bb60d0430281dc91172d8420848838c0a177483290a090d717ec2ff8b9a9007015452c47fd96c24362386c44d039d14867ad85208e072e941dc44b183b63fb20dcc4c9096103c604c80f0800300040dc82371be11a0e341888303b6222a0c8cb43032107f60fe8a748df7184c310834c8d770dbc54c46b383be2f52352ce3b1c7a0ec446546918ade2d84062899f02211a0e0ef90ca8cc3174c58544ad83be174c256445f8a36117a32dc70306e9092e2bb824b02010e1e1888b6082d7026c1c3816a8b830f241b286908b6b02fc06085948b5b3fb4486450584363f22256c66119622f521a3cf4f068d113e16b8786885f13a42f84337804e3dda10bc1eb042d04d609a803a84431aec11041398a3623c209ac139066e04d42ee84cf085e15dc76785b5066e10bc2bb8135099e177476781390b5a113c28285fd177a0d942f687831e0a0cdc26785d31f6a40c414c8928889f0cdc2178577026a133c2ee8ecf095910be2178ad1089e178c470444f8b5a10bc5688135089e238a2dac5e3125110be2d688f911be412c46241558af213e209ac5ad085e0554863813482ab05542d685fd184e400448d442f82aa16b42fe8bbb0d4a23e2178c2eb0aee0a3c225870c82ab0bc419b81550b5a04e42da90c7085e23722dac9130536430c0ed88c685e30bc42f181550b5a0cdc2e087890bd90bc609c83371006196c53f41558b5a16d40aa85fd05e2178c14c90c511de3314475415582aa16d619b87b70b6a196e3cc89b28b6b04e432d89108b5b24342d68924885f15dc2668c37051e1c5c4d8842e8b5b422c6a944ad827224420aac8fb11f2240c483860116c504e646087830ea604e462c81d10b6a0bac19b85770ece1e242f585d30c9a0a3c13a89f50b8244e410d80990af226ec82d83c90886101c25687a500f22dd45fc815505ad12b646087830bf612b42d645c185d615dc147844d0e1916e60b48c6521bd04e6492890d11821e0c78281388b6b23043c187530a3623c462c80f981f224321ebc44d0b72316c266856f0b6e3c0408883d71dd112de47684b711dd16b679d8672888b05a42a88bf9185e06144798ecb088a165482d44f18bc6288c0804337866e131608081d11a9d0cde47c85e302020744817890c8203103c080896b066e11dc080840f20da118c4cc44c18bf62cb219bc4c10202103c6118c191f260cdc66444c18202103c61189091f26120c66443378202103c4bc849d090e3502192c0ab05d9059619b8ef88203059408083250982463427885ad1f260d9408586fd16e24202260c10112010c9623b816582020c948058164864b16d437d83251856119e2628466864b04040b2cbab125d04062da81650202180c260868309760c943fe86b3182e17d4641878302161d4c2e047fd898a07fc643844f8bda2ef4282844e8d0713040b28f930b5a042c1b286fd067d130608085b50d0612ec260900b098a25d2341c165231a16b41b988d08203059410b868310d6040445087fd177a177c23b90688ffb11dc60b4101927e1954693810112751a0e3fe918d10d62b442608c2b12621f343e785df05ea1e7c036c6830de23c0c0bc806c8ffb2504847895082cb16d454381652102419c262832682cb24343fe8d5920ce0c9c488810182ca123408043258bba19546938b15064922861b2847720d21acc6338fa890d746342d68f9306ca042c43586fd10ef291c840486b8b5a0dcc47247fd98be423c3fe85ac907314d42ad45b5842e00ea2d6c5d10b6a16bc2d68c208b83170437e47cba11e0d9c7c946e3915e22cc1b588a6829322b40a446dd8c9e3bba217cc2f0ae2193c82d842f088e44d4777469f8d6621da2dcc64f183916de326895481fb185407e4165898e0592249c0d9191d122e1478b66853b068c07d4217842e30b410b829d13ea17ac207848b092613c42db858718921b7483c4493892646342f58217053a103c24585b90b0e2bd4207892b17b519762ee8fde8927103c10b829d0bd6122c14784930ae20bac32e85790b0e243489c878914f5197610b829d0b7327d42dbcc2f20b6038c3d04493a0ce1972245cc2f0916161c4d88bf909260b5a245cc2f051e15c482d842f088e114c89a886a853b085c61685b709160a748c684f10d3d0a762db90670b72271414e89c28b7316dc833840f091616e40eb8bf08b7328cc2f185b88d3f2b444d7829d135916e683c8bf10c02075c51a448b842e30b420785b720da122c4f5829d13b9122e207906d0cba122c2f18a430a0e2b3a245c40f20da197483690790b72122a32eca79053a2a122dbc217197216da245c6011499113e3c1878106ca336a10bc217089e122c8c688dc889f197410bc44f042e122c34f87cb0746423c37184f08d3f085c207906d211d085e245844f090620e410b88a10d3e233a450c5df10e22284087876f1fb2076c4f248a19626464c50342179072113c24589f510a60a3c2b8864f11821e1417585d10f96)) (q (ReplayFast.packedGroup 6 0x14c46894007800e392c05980b5016e07b47278e5109d2384c45c8dd301ce393418b80b3016a02dc0f68e4f09d2384c45c8dd301d6391401680b3016a02dc0f68e4f09d2384c45c8dd301ca365420e80dd018e473437a40e783da393c2748e1301d6391405980b5016e22e46e980e51b2a03740738d6f0d25039e05a802d845e08dc11980e71c51001e7288e4b000e374c0b18e1301ca03ac01681531c9900b60728d95005a03ac722810503da393c20e80dd018e0c5c21c8cf90e4a344c7ed86f5045e08cc12e431783da393c05b83e507e2429c724416380f6016c0b1427b83363922082ce53020a3914075805b04f50b7e24b83da84f7384c03d816383da393c06e8492820b01ec02d81ed1c9e107406e80c7083e1c8c01581631c8e38340828bc8800f392c0038e508487365468983591c51001e0f68e4f083a0374063843f01be384c02d81ed1c9e107406e87270e463efc79b800682a736540168e4503da393c20e80dd016a0fac1bb8cf9045e08cc68980e793f6390a06ec3ab03da393c5068e4b01ce0374072805b075a39146e98e131c9201ec0a9867b000e39420a9c04702a60f941f58e4d06ba090c1ca84731bdd054e6748e9d1c5237bc0a98eda8487090c74c85311c51097645a8e4283db07b412cc59b1ca507ce0cd8c9e83db39440f680ef1c8a15e40748d9500ae038c6e980ed1c2610ac0bc8ced1f7e327c0f98e4a83db03b470981ed044305e472841ed9c9610a40778e450af203a46ca805701c6374c016807b01da384c06380b319da406c2c08fdb03da33640338131044237bc095819a83db0edc07480e31ba603b470980ef0162344c2988053048600940f68515045e156c12c8def08a211ec2448ede84870e5c36283e51d3a37ba110ce131b2a04cc3648dee8377075458d41b59ef60d120bac30f0189033625a8ab51e7500de03c8b2b1dee02b2006c60d07ca15d411781751f0200340f2823d0a62090c332917d082a18a426f8fbb09ba45bc26c837d0afe10a401c8ca5019900360ba8f812022314c30786050b9617241f28575045e09ec1c2835522de0f8c1f48059001a097c1be80af006e0fdc7d3857d0aa615fc0be8f14801b3e041f480590c0a0f940068405048214e42a984d90832036c26f857d06ae0efc0be866282eb17241c7860f0c0a180c2ba817504ba2ca40da800d109a01e460580ae82eb183c30685750a620e9c29883e5045e22740ba8f410c5201e426e916f086614e42be859b1f420d4c1df831707d21c6c2b0822082eb05d404c889d0aea18342988a9d045e102c190842508d63eec8b7843309b2154c26f8f9707d215fc20d81bb086200441a582df02f62f8a190c575069905d60ba846b079d05d62ba8321013208bc0ba83630c1a14c4205834d084a3eec235916f08660d2c2a9853d09be0fa416f841b21ad109622e81bd0afd0d8e306853108160d8c44e85aa879f2d441e7436384e643421a6c89d204905d644e8f410c5201e48b7843309b20f3c29c859b02ea035c2bf8fa10ac2109437f83e8864315d43068531153a02fc05980c1064200943c79106864302fc2ba860d0a622a742e4838f0c1e4224252889d03060d8c190834d1eaa0d221b1c5c91e820d8a190c531113a060c06080b3017e183454e85f90f1e19848b7843309b20d2c2be8553079e0c8460d46618166049c03745f98c1a13fa252c5310c1e18342ba83a784b616a420a42e1a24e18920b0c6ab02c10aee068874c84f7176c299860b0b9d09c66648135177108562e885570a962b5c4d1420d8aaa0e4a101ca0f154207545304001800234220f9c765074e39ec29d8e4882e705cc8bc4021a10a00820b9c021157e421451f402194522afc53540058036008401386030f3e083410183e902e601e429c80af062a3c7c3bf8665086646240dd83371e220014139878e800b08bc219857f221214c435e84dd042a0014245417387d20164302801b004a009c88c84df10aa05cc1be85a90b3601ec26c81f30afe3fac1a5853b04f5080e7c0820716ba2be410184330a6a0d2c03c84d904e201fc7f5857f09be016c13dc8930af9083613d801b0f3e18142fc8603004a009c15d894b0a9e081c1f48915128e2b744ed8ae115ca2b7c2bd85e50afe1674813917d09b23c34219820d06f60b84330866b094a2b6a4a3c01b0f3e009c10383e9128e2d944ff8b69218e2a524a3c9150c0607e45008a050af60bec61c91150695245656589e303f22c323cfc60319ba01cc05b80e91e2e245215dc55512c109ee49689470c06245c46689632316152c4ae4279835a378a11cc279047101b617a82bb0f3e2b44036423983aa08e413d91029367005469149af8aaa155c4d7840f12c126be2ab892d135e07447b485550aae152c32886b90f1a268c4b049af8aae23fa4d1c5ed118217845b54997924e26840fc88da92d70b5468988da8e1717ec1b38c3e8383173c0e0870a92bf18a431585aa92ab437c17588a092a3037c804494180b602042108fc2925f083473a445f88be271c54681d514a924a6242807700ea02cc00b812e831718fc0c58fc48b33298c8218aa48b2f16642cb48e98b1215220aac44d0c9613342b781550b550f462ed88e88317062c1e8471588320f9c38a491f81d20374206491396f62ba417b8b3e91f706147e248f7903e3ef2030c57100c1) (q (ReplayFast.packedGroup 6 0x283401780d50191019e0038e4f007a384c27280670286058a033c0071c9e00447268e4b084236545068066800f00f470984fb007a384c0c18007028e06aa033c03d1c26004472680231bde007401780d501e601a472486790d1610e41f283eb117a374a01ec03d011e374c033807b00ae0ada03dce51007a393c27480d9002239342118179010200743a640679c960eac01e808f1ba6394472784e901b20044726800706ae01ec72483a11f7e019a03dc0111c9a0d5c728803d1c9e13a406c842307ce10e43938fbf0741019e393807a807b39440bc80111c9a008c6f7801d014e392401e806707560f0c6ca8e4b01a201a42c0894080cf029c72480111c9a008c6f780671ba60fb474e8fdb018e392a033c0a71c96019c7918c9e80cf39440bc80111c9a019c6b68940818f00447268e51084605e4040805b00ce406a053cf0f014e3834063849702e1031e72580111c9a0d5c7878d9501a2015c728842302f202044a0901b1d4a3efc7ba868d07520f54271857b04b1029e6ca80d1004637bc02b80111c9a394421181790102128c7b5816680f7031c44c40678196034415b8dd2802300446e9807b1c26023c0538066802300441fd8e4f00f6384c72884e9083a03641f2810502ad004606e8e4f0022392400e88531b2a465c082866e81bb01ec0338e1280f701ec6e980e7085a0fec06e40e79c9e0044724801d020a19bc8cb8d9502b2039a082c0111c923dcc0f640e7820a01ee073807b011d039e6ca80231bde0044724803d003a327c07383e502a501ee0ac8656802301ec0088dd28193088c034408f9c9e008c6f78035011e392c064817b1c91032620d83f1075a08ca047ce4f004637bc01a801d1b2a1df47248a0d01ce0fac0088e4c80f7001c51d401187760044727842d07ee019c3658e12802300440cc8d948023033c0c08e4b004637bc01a801d1a0601a47bf86711fb6394403d8e13002238340be8cf1011e125c1f2909680f713a406440119c960604067801d004637bc01a80690cde394402d807b0112001c0a3911d036210c400881f28363392c20d801d004637bc01a80cf00d219bc02d807b1ca606c40f9c02b1c8d06c600e80231bde00d406780690cf21a2c2c08cbb197a1eac3af8e450a52107c676810d09ae22aa0ccc0071e35060621a8a0d02f7052c1de41539b2a0074724877d1c9e10b406ec3c10d95029e1fd817b1ba63f6c03d80cb1c96016c72888c702f2406a033ce4b085a001c0338d95078611647288153014d019e06880670cea1a1c216800701ba0f0422c40dd803a1394110819880cf03440118def005e017400e806700d2327c1ae882d01b905ee0118def07ca0fec74e8dd282a713940a984fb1c25054e03d842700b600740bc80cb0e9903ce8cb8b030e29008e0118483030d031e1f283ff018e10e2064c0c9003a29bc33a8eab1ca1039e53780c90ef503762d48d12814f214c6e94023814e121c011811a814f029c0118f90814f008c82f408d826a2582016c55b0b5200b201cca8f00720fc432d402388f20234727802308f611f4053402388fa023472784731c920374230801d000e44dc6ca80330046465a06ec3ad1c95029e2398e49021600741f783f11ba633d46ca83b3111e3e4c454408d803a001c0468473014e11e422c8e51145e0c4c64f847d0f32228a053c08d000e10b423c8458811b0f94230800708e611f40468473099e15bc0d581ad030206140b4915703fa3c247e9408d9c920c4c6ca8e13193e0344019801d00d2008e338868506ea392a00ec01d1c9e03747098131000e054c751401d803a03747098131000e054c27a81aa803b392c20d801d086a03747098131000e32ec65e808d09ca054c0d480f30046283405380e70262001c06e8e13011a054c0d48023014e193c18f8cbd197600740798e4b045e3afc128824f1c8a344c13f824282a703740c18e12804702342728e4b0836007421a80dd1c2604c40038cbb197a06840798d95141a035401180e7882e339c1f2804d087239240738726804732f465d800702620374709801d011a06840798d9501aa193c18f8e4b0836016c1288ebf1c520914127802281e7214c3df82d2811b03747098007026201c60c181aa804739146898f2f1c8500766e980dd1c26060c09881f30d9237bc01a825d025e054c00b80cf086a001c725805b003a393444483ab00e2283200ec0dd1c26060c09886c91bde00d488e8e0d025e03cc011801d1c8e05ec3ce8e4304c2023200ec183025e00741988bc703621d0c65741f384ba07cc6f7812b055a037470981830262001c0d4831f0662391c389881f053e383434b8e4304c208b20f9c1f31c92014406e8ed71c2509760f98e490776001c09881f31c923acc06e8e13197632f412e8d130a62060c0d581a909ea1ca40f5425d800e04c40f98e491d6610d450688cc8467033c8e6808e83e704c400381f307560ecc03b8d9483e7374c0a983f1019e10ec3928fdb0eb907b65478e4a82a7107472840dd81ba365409881531c9e058e0038eb31c920f1c76d8fe11c9633d47148e451ba608dc505415381ba36540988656820b0a146e940e79f7e1d92046c07b044e08bc7e5808c81bb03746e9805d1ca205e40998def01fe03440988e4b118e07cc13d807b00ae3e6c3b240dd826204cc6f780491da9031e20c8e4c805b) (ReplayFast.packedGroup 6 0x60e1398288801b18240064181851e27d413a8cdd1a6905f62bd8cca82f72ea457941718a6214344fa416782b6437a030c2f900c1058e0fd897682af0c44529413792de3632028c61700a201248924123809a27f207bc5f71bf500de0f188fc803b2ae4207400f838a29cc12b4001806e176c2b68001169a0074325913b104a02ac2238eb0800300dc091800f0002321c84789a68003048c2cf800f006e321c07b8001007503de01b8123081e003c48681d1185a354c492400f806e048c23b854b0bfa347c00740158cca2fb2007c5fd006e048c23b854b0aae003c07b8001002a04dc4b6892306d6178c5448162826f155c2a58123006e103c00784770a6203dc2fe8001002a00ec7b38f3d0a1204dc4628905120223e41e5836b03f2395209bc123006e103c0e885e10bda0ac449987830e5e1e0422d8eb50a3e0dac48c401592ae257447f8653122d00062aa80370246103c298854b0002155c32586370b3600544ae900511fd0056616801481ef25944bd89750bc214241e587210af227b2007c12308ee152c01b800f12ca25ec4ba81371301003e01b8123001e152c2ab80f70d561e2c83b40f7881e07440ab80f706d6258c4ab895d026f0f2c7cc40f786a217f42e8805b0f9225cc5be896712a6233c4b6857b08b60e7c7858371075e142462b86f1173a1e0c3c4878b02fe40c456386a30d1e03dc29f81f7090630c410c887101ae04da0abc1571d6a259a0b1ceb5130d055e75a849d12ad048e23b854b0aaa155c01b89a1024626944b8896112fe262c08c836b203a42cc3b44123824615544d441238246155423b8001006e1e64794848311b604645dc811b10fe01946be41238aaa155c4b040a38a960de471590fc801f120c0c384770aaa155c00084df0a9600dc00e856d0bb6192c09184f302c6103c715816705ae0b6c0ab812b185a285c00785cf014614a44014167977237e20b1c4df0bb614c429585cf02ae386c6d08df90f0e04cc4374157857a0b5a091c4770aaa000426f854b006e00742ed86231ee21c74822859b148e048c20781d10a56173c14b827d110224444c082a91319048e4d089a5135222cc08cc9a513160f2c4b84111916222fa000c4830aae00dc00e856d0c9633d42aa8657109201dc03a82f9226232d427f90eb0b5602d400c840f09961c24113800081cb14c44429088802b120c0b3400f8162021c2458015003e07a400787e881bb24342bd8ac880d712e42b285bb1a72322201bc717003b15b42ed864b003a14c401b84cd03661cfc3128bfb001a055a01bc4f500d6077408c864b0ada01ac2ab81dd003a063c0d39009006e03747888ffd15fe0ce429880e5104a13ec43d87870eb2423c5aa40378c0a3d9c01b40e58aaa152c4d0806b0aae07742b6801d031e14c432584fb0b5615e4061878710aa0fd2061cb0f16da296c54b8a03012714242b3406b89f600742a5856d0c9601ac2d5809303ca45f40618ce101562fb2061c0930bb615b40558342812715b42ed809305da0d0a049c64b0ada01ac2d5801d0aae063c298854b0aaa05c406187ad091a024a061c15b0f0d024e2ab809312c101ae00e8557031e14c42a5856d0c96139461a9161049201ac57f824709061e9a049c201042901ae7b284dd0aa60d2c219837d07d20fc4578809300fe033c02c8e94807f212c4078841104612ec283401d8aaa120c00e403d85da2bfa00ec01d201a00f400e87a7015600742ed864b01d615b42ab8077007d00f601e801d01d63acc19d856d0bb6192c01fc0ad0eed00f600e83310676058c2ed856d169a0a3c2a5864b0a6645842e485110b3a01ac1e881210c7a0f8432f803f02362ee40918df516fd00762b685db0aae03940d081a702f601dc00e840f007a316c226818102d205f434881110a6606cc0618faf19ce005c47b4181815a0caa0bec0e502f6192c00e840f007a316c0d381a1068a05a4348871901862ad4386417b8ada176c325832f06722d340b184f515fe172403c8533212e0ffc7fd889682c7176c2b68b4d0c96113422384f705c100760728557034e01dc23b81871772007446d40bb817602f42ca4119823226c46c587b68233180c2b685db0c9616ac36e84f706550396325856d01ca16ac32b85db05b602b419284fc81cb152c2ed864b02e2180c2c7858d01ca103c01e803b18b60f445ac88b90ffa1c342948afc81cb152c0b8858f0ada05ec22b80df01ca0b6c08c8533148206cc669820510f6344c50741198ada152c0b886030c96176c0bd84f50c4a037c2c6852902322bf4386411982f6115c07282db0aae046423b8bb902c505ee2a581710c9606540d441718ada33842da81a882cf0b6c3c341639c4625820acc1d10201055e226856f0a62152c86c804b19f9054e52189c3135a077c4ee4143854e28ac53681d5158104960a086c2820b243c4d2899b124e431c46d40678d06019a079c0e120a5039e0e8869481bb176c5c840d1861e19042b785ab070e3bba065c1f9000d03262968474818f369c1088e66814f45246d3408fa1be05a416b81a30f4101ee17a86f080d3175c0924067911a22440ea8886807b1334080402f869e16b2011ca25168e2eb45348b2704722aea00ecdeb1be6084c6bb40019772048c0008a60802302ac6aa40079c9600f470980111c9a008c6f7801d000e393c0338eb91b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x45f444a825b08ea0ccc05c405380a603262e480b7177e02b416188e880a72cbc09582f90171013623e847900a6014423d82ad01560134305860d08ea0324070825f109a43ea070c2ad019233d487d40c98c1608bc18f828f04ae097c7c08cf506660fa41f180ad09b201e4497832f188e3f947a1404d8ae2053c01f8c610a8a02ac029805108f60134592825701c20a3c0b280c905de44820b2c0ab0b4e303a064cbc308ee040444c906f0dfa2e8405180958e5a19f45a38b3b181a2d02026c0ab0aba053c01f8c610a8a1774651812b180a01341208ef8809b053c055803f00a611dc23d825f19ea013404d809508ea040430a866505960cd428b896106921dd4064414f80a2048e23d855a80a715c402940c981461caa05cc0ad0fde01e2041c6a511960ecc452405381562a4400c80491df1014601f805318c211f404185750156157409585110d6a11dc02887ef025a144c23d8ef9012a06ac0914083807e014c63080510a2211ec16d812b185e4222028c479007e014c63085110a2630a42ba847b015604a409580510996133c26382dd010613bc11490891702018405c8049029e06a205cc0ab007e014c6308513185204a423d85110256014426584cf010613bc0309089045204b42ba8329100602540d58bf9044d020e2ba80b1017a26cc2ae84590a5a160a028c03f00a604ac63085750156014423a80c90aba08a2028c05301561d540958129022e013c02840538b9237f423c847d2256014c160807880a7183400686050aea0f8488b9097216e396c382885505a226ba01fc47b0172014c2e681651bfa11f403a808308ee00fc0b781ef17f20ae486f41ef803e0b6c0f7822792c2028c62841ef8d3e329a0b2c557017311ec23c80b90107014c150829f010502e623e805308ee05bc34f859f210202e2090c29f015605d443682910a1502e605c847d05f2014c23b803f12c2048415c8123a1be0b6a05cc053053e02ac05c84750ae2059205cc47d00a611dc0808961007e0a7c055861f1df233d405c824101c2048424582da824331445fc80a28173185430f8477053e172c05585dd0a1635748be911a8107048423e81171b09014e029829f054202e404180290b9608a419b837f0156126c04f40b98156014c14f8b3d13f9014e14f80ab00a6048a01fc03f08fa11dc2e68dfd0ae206b414780b8824302ac2bb809b0506013c77c403f88ee08142e580ab0242303c14f803f0ae211f4479852303de2e1205cc29f0b9602ac2ee850b11e6357201fc0b90b9602ac0908c0f054217342ba82290a66254411382cd067a23cc01f42278b9a15d405c82a10b9608a429980ab0242303c4a8828f036902e605c85cb015604842ee84cb073904862e580ab0c260484326820588fa06b20d4c101035a0b6c05180071c3238446c08e1d1b9e083c1f68a0e823b2ee46f140a399d621fa01ec227120d007e0fe87990046429c5a281fd0046007c0ba86030bb600f407780e30146166c2948f490409028e2988010807b008c0fe801f0c82180c01e80ab0eaa0d04268403d83fa007c0118531081e0d942b686410c06176c15885ab0aaa14a48798229014600f463183bd023a2ee40d4403d8c06176c011852921e607f400f803c8353091c0d442b183fa007c01187990d6e180c2ed8ee90a520816879803d8452190430184d10079008e7b480230c06176c295875e8047155c00f81fd061e152c10282b10ada14cc2aa8f6906121904520886d0f3214441ee840f02ea1adc011420388fa1342011c325134204a409587ef035a001c01185ab0dce294c070887b0405008e2bc859d04ae008c061876b0f0e080c142887a840b08143338a408563166c81c41fd861e007c35b8b610aaa155c877879908fa3b9455681fd162106a650f8a1313e2277c4eb40c38186268201fc52304b5007e61687e5184a1f5c01f81a90a9620fc00f882f1062206c15a8804803f00fc0d4854b107e15b43dd87c30106007c17288450fe2178411c82b10ffe07440558ef885cb0a6c22d8fab0fc106a62aa87e8807f325c61280b10f32155c0cc84590aaa152c17281a9007e20cc408885710a2210c41d85d707e640dc423847d0f650b96187801f0a9608142aa80891e9230bc2ce8c43081e215c428885d108620ec3fb83cb086e19da0d4c90d105221740d48506807f066440e840f03a241e42f0803e85a7181c76286b905360aac4f881d514a10af60338cc90d02075c0f642b7987a310431242a99b5e395c1088e68854f1fb48114289897a1bb2140c3930732013437c427f80b21b5a13ec8691236043c47c427b851e07aa130c52f0ae207aa12ec2850e8a097a0dfc25f008a06fa12cc2eb15f509462ec872909ea2fe20a7c5710c9a0a3c5fc81b5029e0e3405682e4849f2d2449a409d83fa02720cac643032a44fa124ca4b018a3bbc13285aa848f1d24582821304223792122c2131c65090e6bc8da28467181c39e86b920b9089e32889348447316448642218252070210ac5030d65080623d80cc83f742541ee41758f321adc0ba416183b60aac14081610da907de175800d117507ce25f866c83db234408788c483bb33241b6836f12c906c60e8810b159a103a0d4c1d1081d00e61d680388297052c49441a1877a324a0ccc469019901be037860321ea154403a418f808a33fa0c3c14d0929) (ReplayFast.packedGroup 6 0xb740b28001003e15e42a585db0aaa166c15d840f08fa030c65a844e8577013c15f416580020ae481c858d03ea007c3db87a101660b742ab86030bb611f423d82e5082e1c7c16b887b02ca14ac0e1869b05750b9623a847b08fa000400f87b70f420a4c16b88e085bb2d8477242bf8c06428215dc2a30cb90ae6185858f0ee5012e2e5804b193501f62b9900e80bf01f402f427f80fa09fa15ac07d057501b603e806c801701f4005411f80fa047a015c07d00550ace03e8836856301f45e6401380fa004a144c07d1d49096603e8fc284a301f47ce4225809a125210fc9070cd224d2047cc2d011d073e292836d0d7503c6240847b0c4e05644c18989051225d2040c5f70f0d0116040863f043e011452985710c7e180c2ec80b50b1e09243da826b01563a7c12d404594a615c45b080c501e216ac04c8225039e0114344421f94a615c4301889f11722d840e787a504be0cdc82683d281031e6438b808118b623ec7e380c483ff17dc12841bf99ba06fa0acc98d02b2255c2ac898a83130a6c3c9415992ae05642ab8985185a04d20acc18902b22a4c0868b09169e103c00081d116b612fc283415983fe05642ab8aae82b307fc0ac8557163905660ac90f083ff07fc2628a8283ff1804262821f03fe0c9c83c421f953641e42a8821e83130ac4086856f089609644048a8b155e13b4541855105662ac42f08f0b0f061e3435f890d20f212d427c85790312034212cc2b5163a154458f85e104b20a7215ac29b130a234c2a881db0ac6261a159c13515de15445ca82b314310ac62ab8956853f07ac080429d8bda1e0c7828651126509660ed89e6847b42fc11e4235991a14dc11a8e2c849f032c293423d850a0bac42482f90df6097a11dc4c90605067e11d819f14961dca11dc293053904760c989768103115c2b88099199d01fe16d811b035a028c08e407d80fe01f404089bd13e50206040878304790206319824e80ff1f8c12c807d00fe1da43c288c10bda21642f082b880ff01f412c829f0fbe02042d785bd0bda1e0c319854b047601fc42c90ed10410206040807f0ad10a7e040807f0ad61faa12cc25900fa08ec18f803b0507000400f4259847a1e0c3198258847b17d403e423b80fa08ec14f823d05ba0ac211ec07d056a08ec3e28135047a2304141885e856b0a7c03e82b504761f1403e88c105ba0afc141881285bb01f411d88c1053e1f1442c82838f2e0a0a15fc1db00fa08ec46087c5185a1fe214fc23b053e01f215cc54b0fbd0ad609a823b056320542f185ed00f90a7e2a582839e161f7a12cc80b1436208212bd009180203ce2a580f284771f043c186330475093e4868a1b104d040e08d85dd020508f662c8b0113e501f63f3847b0f721f9c03e87d50f9e093c11e423b94361ee203ec7c10fce1ee412b807d0f9e043c11e407d80fa09643f587b9143618cc5e087d90fce18fc24884990f5d01f63f3808100fe1f8c03e86e90d4e27cc2b587dd0a9a1f7a03ec23b00fa01fc3e082e70f89096611d87c484831a9c3b6423b84761f9c24487d504821ee4040807d09521cec39886a10f5d095e5598a1a849f043c540423b84761f9a123c48910cd090623d87ce84771f043028555048212d412c823b0f710906040807f04822b14486424180fa01fc174423d89121eba114c8c10f061d4c849822f0a3623c41114205860a28e20f7c5dd092907364d288f51b1224f20c7c305060d05960808970829f13242d840cf861a1bda048c56f203102361278906806b00d423b8204806b013416a8035009a11dc23e814e806b02346e7803508f208bc0488e1f1c36282c70c847d0a85024663c8035015617742388252807302ac6554035809a11f4660804d08f2025423b847d05b206b40a78de3011a373c70d81651c3a063c1ab8421006a31dc11784610d3e00e40e68e1f019e0fac048867f1f7e0ea401d8b5f1491073685d812e807300e46e7418f829e0b640d6846122ce386401cc3ed0072387c85d87750636385c489813512e105960268477024611f40a781ad05b2023470d8dcf08c2425c70c8039216e387a046c04d011a11f416c408d88ee11e4026847d10a606b40b2814f18a202344ad4165a2ce2264059812e829f028c09a8878824711f4660409588f6025208cc95904ad025602686030156025401d8645181e11f42ee82d70231025623e804d05ae180c05580950c8a303c2ee8119839a04462b8828f11422fe204ac04d223a0252070c5dd01c1025623b80a3035a013416c9157012a044400c80ab009e01244fe4111850628b408c8e1c812b17748ab8477009a11e4055809501c3133c5bc4095814606b416c8a2d012a38745a980751a2e21f2065c5f304bd03260268134817308f43328ca10459025616c81ad007604440518e1c80a70b544d0887b141e032c57540518ae20a3c4aa404d88f200fe028803f0245012e301818f015900fe23e804d03a2014423d803f015617740298c61038602e40648477009e4194830804b0506187c25a8095051e3dec28590df11e608b204ac50122420bbc65c80e1148e2f0c840809481c3028c43c8f6122c503262ee805300a2169402640b980a600fc2a28c6080a711f402680c9009a11f4306805105f202b40299187057e460423a4053809a11f4306805100a6009417c80270b92182c05585490b3a)) (q (ReplayFast.packedGroup 6 0x5600a8073011d0056047828301ca1edc00a806b8f32166c0114015811e039400a85db0f320214772806b067d02762188084803b15cc3b8801d0226133c194838b013903960478001002a167c34f9080811f30b40b3801501ca189c04783ab02b204d457a8171026a17ac13885ed0f063c143978fdd02ad05c623c808e807b17c401e4167890e023a0abcc57154903962a8808e819f31cc3de824b0ab9030e8268280811f2e3404780c30c721edc2c385930202085c18082eb0ae20a3c82d8c09019d030e0478b8d0f6e161c32285850045023e3cb8b8c810b180c32c8b108047191477785b722690056011808f185a04d400a8085015f04040e89070811f19142648c07011d02160118c2d026a0054322880d010a1324047ccdf095e18ec89a8f4d051902166168135002a29e42f1892b1782241c54f84bf20f1008e00a870f053d005600a8c2d0bb6180c29581c0802b1c3c20740119e0a18043288968801b003403980110a62000400a802300750056006800100e6152c2aa801102e20212006c55500e600442a5808f000201cc2aa800d002214ac0e8854b015e00541e480c31342243c8378b370bae1b442eb8651166a2ce4120901c81870f240e885db20ee1e0c78286eb007a030c15286510b7e0a5c2d989f7053a129c49f40c38ba22cdc4b440af8332030c2e880ae81872684415886110ba20440b38832802b004400a82a101c902be59b8ad720ed00562a5800d002214c40f280ab115a14ac2ab855500e615d42ed85cf22421824370801512be02ba00ac3190029003606180110a620004011800c81a316a42cd80d0801b055c00080110186003429581e503ce176c02690f3019a0f6443b41578aaa055c48741718a62008a0abc555127a1554039894f0aaa00440e8854b1342030c298800102ae2eb40b38023175d059e2f2817c82af155400881d10ca21b34748854b1342030c006852b03ca079c00085db03fa43cc1ec89a9134a18bc4c540c38aaa01cc008854b011f3cf404740859e7a0212047c2d50076023a042c2d5011d00b6148919e802300b400685750bb600440428513164a072c2e74085802202ac4fe40118022155c2aa800102520892008c02d001a176c00880ab1d3d00462aa801100e600ec36783150aae3374016800d0a9615d42ed80c31e8e169c12687a30c4a100416a8e711ce634c473780851b39030e2a5857501862fac591832281871554039803b12d50046320802d001a15d42ed80ab0f321574008809918963a7c12440118c823ffc008407f8c823bbc0ab85aa805b00040398555005a0134207812900fd028602689f709a100b62aa807305aa15d4000854b0aae030c050802d1e3a337400840c397d616441048f471646446a016c5570002103c2aa854b0142001c0bd88db000e26840fc802d15c62bac21b82428143152c45382070aaa01cc16a840f011f265c0034073800215d42ed8c2f05d6193405080c300e605c4047818f033a0b82047c575051e059c780808f0a9643d20cec04d09a105c62ba828f02ce3c040508171051a02647d389f50a6210320b8c64d018630bc2ab81f700e600040c780f280e715d414781671e0215e40618557011e155432682eb0002176c05b8197001a0a1c312807302e206741668224833b05a43c382ef12c21bc44b1419797da45f404fc019013e032a0b3c557051e0bac0008575032e229c0ce877502ce02dc1168bec833b030c147864d05d615d42ed800d033a3a7c16681b4833b065c453828f0c9a0bac00085750bb6003474f89f50172096a0b3c557051e0bac00085750e3e116486f80e381c63dea061c5550186048e09181688187030c135830102ce416c0cb88a7018600042ab82eb0aea176c4fa85330b923a7c3ba822c832f14c451089f482cf15540b3814d05ad059e04780c304da05a45fc81850639053e66e89f48247059c16b411184da3fec2ca40c38002028432682eb0aea176c13a85550246030c088862504060b5a091c575051e176c2ab82eb04b6003474f8f010002023c2a5864d0b6a07dc0798273063903ce0b48ec321bd02862ab864d0aea176c17586050c4a08ec047828f02460284245819701e5048e32685750bb60bac3028625029e060c1d1823b0245053e00083a302d2437c2ab8ec2811f193431d808f0bb6053c1d182830c060bac18585570246155413a811105ae14ac110408f985e1e8404a80010bb6454c14782eb0aea1344146809901961554332808e832f0a3c45b827482471994180819c81870a3c32685750c0618147b3807904ae3df2034c28f0c9a0bac2ba85db04ea04044fa800d0c4a102420388a722fa3c02029c5ff0ef101160ef834e80831e642ec80ab1762011200fc6410ada030c00f83252309007e0618001003e00ec091855516e62e8402088191002204403487f680831554000801f018600ec09186030bb6152c8ad8557032e1e64758864108fa01040e68017020e197405285290351010602086572262014a0e6cc4b025d065e0618001003e00ec30185db03861a6c8bb81f108fa11ec0d682d9044d059601d805282470e2c267856d0002007c3cc8d85024607d42058a3708a23c92061c47d01860e2c2aa85290712152c5d1801d072202940cb87e906820b5c3d082930399030e5568001057240e42c681f5003e1edc3d080b30aae) (q (ReplayFast.packedGroup 6 0x186c2ed85dd0c32011c1c9839906ba3374208400980b617742ed800b0066176400480a90725002e004803300b6020c015800b00c6034c02b81b1075e320202bc1b10bb61774226859b107a05e40d884e5075e015c6a8842b0569034e02d80330bb217740c340a9889a061a031c5d90bba061c272808318fa05e40188cf701a6015c69b859b084e350c144868d18fa05e42ed85d90bba0534270862d1a4a0b441608271188900ae02d81b10066002c00485db0bb217740c3802b1a99016e1e08008806700241e0803318ea347400580090bb617740d8805b089a0e4c68783af1a21016e0d88179006233bc06980570c36176c30e86110bb2177430c81ef02820adc68883af1a1e0e4c1fb83e500c6345474e8bd10cf500ce004874b0062170c019814708a600c42e180ed0c3a184476c40338062170c2ec803309f607ba019c031028e170a015c3af089a0e4c69f400b97e600242ec85dd09b6002c1e0849480172fa4213805b00622f642ed85d90bba114c22684fb07262f2c5f2817906a2002c7df8839075100260048bdd00122fa402d8bef17e6107406c85d9029a00ac5f28a8f1f7e0b5c16080eb17c100ae004814d17de2fcc20e80d90c36176c30885d90bba0eec24a839311de139427f83e50fde10f40a28be10e462f4c0bf827e801300c430886190b56176c2ec85dd00ae3254054800900660eac1d883b301b60e4c47783e503da353424a87ef083a1394694802b087900ce0d88031077603bc6888d0f19de0d4401983a50426084464c8379000d03be01885d905ae0b0416180ef1a6e33dc69f8d251986106c0bf8211023d03be018803301de353467d8d29198e10740bf8211056503be01980570062106c54783511f7e0e9407780eb1a0a084466840ef806232fc1088cf281d705fc12c4009806232542ec8d611a323524213800903620eec16b8d3b05820b0c3b28d2f199a3efc15840099ac2109c68c80311a02325430d85db0c2217642ee83ab075e125469d84ff11de05143f78ccd1a5e08440bf8839001102a6243814d015100ae015872281b734dc69d83b117c903660188c9501b62f62054c1ed0361020e2ec85dd09f63b02031cd0f080a3052018c0310b8a018c2ce854880c7020c03185db058602a413d8c988153020c03180310a8e3d240e8828f03c9020e03180310b8a02a414987b70f4215442ce85a901b21524031832d0362176c0f585d90bba2be453e8019004e0e640418a3d02e6054c0a182fb026a29344f581d5150903660188551036216a42ce85c51a3215246888a7d07622f72031c06301522c842ec82d50bb617740f58c9902e6117c0a9811321c6050c17b8d0a80c7171c2ec806304ca098c890406381524054776812900c503564788c9880c7176c0f5861b0bb20b6c3188c7508be018c03340318062176c2ec83c70ab5017e0b98c32806307740f380310bb202a430d85db03d618c416d817300ce117c02f80eb01de31d4031c1931ee217c202fc5c7174e0b2c01d40318152176c2ec829303d600c400a87a102e6021c4618c90806317640f385db015207ac14585dd006221fc0b98bcf19322f7c6348133206500c605485d90bb607ac1458277042e0f940188bcf156e326402b859d0ab603545ef832d19660eac6348177193900c605481dd03ce07c42ed85dd0286018c01889b5139900c603181e7055a077402f80d90062001a06cc0a90bb60ab414581dd0bb22f7c0188c6d0b52156c23f8ccd085e3342018c0a90bb6019c2ef831f041e00c45ce86f102fe39d43548229187626ac3b782fc8063083c0188e750d5a3e1c383866f0bb617642d4855b07562f5c5c78d4880bf176c054821707ca0a2c2ec805e80c702a42ed821707ca176414581dd00c6017e5e98bdd00b22f7c2d4859d0ab62f2c5f78bf707560364388805e80c702a42ed81e700ce17742cc85df042e0f9414581dd00ae07d45ef832d025a07dc0328063041e16a42ce8cbf18da3354666817782ee017a0fbc5db0152085c3f989d31dd23ec466f8a1883eb176c2e382cb000e0bbc10786f11a2214ec51341f18bb2176c0f585dd05ae2f7464c800702e6054c033820f026a28445e289d283db0e6c68c41e78bb61764243855a83bb2f9c1318209015217740ee81130b3a07962ed82c3059232646908d0b1a3a18b40a141dd8152176c2ec8173058632620d8c1b10a9e257447f892d036215544ad829b119a3fe40ed8d2a839711ec24080cc836323fc4b081b10ea2256a0d8c00111fe25840ee895b0fb603340d881cb009a245a0e5c1dd12b61f6c06689610bea1e0c78288ff1216239c566810b03960aaa0d8cd530362359a0eec93912c1072e0ea88cc836b046c71881dd1bd504364be851b039604340da80cd06de243446c8f8d02c1072e0898559134906d64d281138226072c06681e50bfa06d4845890c83cb044c0ce41cb8396073614180e4839703940898979131e24248a68129199107062e88673036b17f42f7890c833b033484041998f3201fa0bec4b90b762b440db411381ca044c5ac8799061e05c62268c5b0ade13345e0913f1172412422041678b7613b433941138226119c0008159826a2422089c10103a22f040ac8fd70225056608081d10bdd055e2e886730bde13b2089caa30ca21952072c0150075023e64682350462375a042c1ed10c5) (ReplayFast.packedGroup 6 0x3c143c285d1019a2b34085808d00a62ab400e40138002002e009800b002a26740098937121223c462e400b802a002c009899c8017004c00580ab007201ec147846508fe15c40a0804700c20244080827513ea036c2268f8101362914019407b8ae200e40a080c9002624dc080844d0c96004c03d8948819311fc048c1d10c9623043c48ac7008e17ac19b80c901b6000c2ad821904ee02442bc858914ae1bc2064c8c10f06004c5fe81568073004c4c78013126e423c00991b31706139c1d18948802b07340728113002a180c06484cb16b2033c080803903d5033e3cc8bc10c8215bc08f844d18b61c341768099049103260e680c90bea1e0c7828113012a00f2064c113012a17d43c285d10192014c00e40c982260054263888302be0402023c01311ae231406485f50f063c14464865103a2011a064c0c909ca0334847811311b90326064801311ad011e023840e8193000446a406f89a2018a009c135027201bc0e882690bea1e0c00985d11a9e061a037c101002704d407c804d002605542fa87830ea601bc0d88cad1261004e0aa85f50f0605ac07c80cf1a9e1d4c654836500de06c465681d303c20da40648605092e18cc78283e51692042c37e8113019a054c4a187cd00262d2407a91231301004e06684e50986004a0b5c46302ab033c2fa87831e0a24ec8458650819303242fa87831e0a033c0aa865103b61cbc03781b1003a43240898a1502d6167c846416b819e17d43c18f0502aa19440ed80c90ac9055607c8135009a17d43c1872f00de06c400e90c90b3e044c58c91b1211904e602680f88193032407c40e18aee097c30b82f280df121c23c80cf0bea1e0c3a9878901f217ac070816b00de0b6c09c8ca902aa0d9476e817702cf02b406d41399e0a2e946b18b4903b627ba037c16b089611e408d857702a60a3c78082f100de1c0a070c479022603343e580ce80f717d43c686bf0dca415c03d40cf826a17d43c187670ea61e2407c8577121a088c65481d106ca033c0ce80e1051e09d44fa802d2272086c2bc89bb1e020f24203844300da063c03c40e1833a04e40708112827304e448385f50f061d4c111851b02cd04e60ce813501f215dc0a08138833b02ac07c4177836609340aa416791fa2edc0bb40cf81f215dc28d80cf0c462a7209cc5f50f061744026816681f303e42fa87830ea604e462c4193a2ae00720c3cc5f0ce505fe0c28bc7115d05f68d0890e82ef299c488415f85da047a0aec21f239e241a0acc56f0c9a018a0a9c577099a020a0a8cde11cd608dc71f413783d6046c09b82bd1c45027630f8d448013002404e40a1801202820a6c0090cb104660048118828f00242cb4145801207220a1c009058905060048b4c82530024699411f80122de2078c0090e6903be004915281d700243c840e980121d7a06dc009052903660048e9e81ab002465140d380120d7a057c00922b502a600487628107002465b406d8012094a034c0090385018e004862480bf00242e740578032006c28c402b89920072005c02b00162482015c1590056015c09a801500be1e0c7828cc91fb9015e23b813500ae00744c78015026a017c3c285d100a5017e46086c080af04d400a899d00ae1e044604057926e24840af899c805711f4015806300ae017c00a8135098224dc4ce87010af20f5c0ce4063826a248400a813502b211f40db886b2135017e10b805782b2015c09a80ae80af015c09a898f002a04d44ce88c10f161ac43c08e910aee0bac490805f1372007202fc0090c0a13245324057826a00544ce8159026a24844cc829911821e0c3c08e9109e2002431985df05d617442bb8d33126e007438086ef05f645fc2af84a080771e1c0d8401d803a00ec4c5404586de06c200ec05700be018c0228113131a0074272823f0fa62614036893280c701142dd811310ed015e000801c808b11dc00e403b8902007648280570402260c02f806310ea064c02b88d30aaa261401d898d0bf600740d685590362019402281f31f1e23b44b38b9300c100ee01d805680c7122402b405f803a251202bc01d128a260c499890500ae0744878898a80af0a6c02b8fa51315015e4c581010d3a011c08984e71319011e8c88acc803b00744c18001008e015c4c5801510ee11dc0be404780ae262c00a898d008e017c02b898b0bea1e0c039828f155e018c0aa890c80c7015c4c58015064e21da02fc01d1305011e2ef829d03a201a434e401d920a139402b898b002a26340238877019a013425b801d21262e0a00ec057131600544c685df053a074400e810080af122423d811b120a011c16785550ab206c443a805700b635dc03288d280b7337417c89f51695015e0878974808f011c4c58057026a261202bc04713162414039891d1aa623b40ea88d2808f1204244847b019a21d44828559036224744ba829908da0dbc2ea403b81e21752019d05b051e01bc26c403183ae447a015c1351241002e156803a8013002400580e9078a18a4004807719ba057430c80310c3a097c2ed80d48017002c01886110c3216aa005c02b0012002c0ae80470016002401885db0c3a17642ee861905f233d412f8bb90066017a023c00b001200ac0ae80090c36186417c8b9f020100ce00485dd02a2046a005c00b00570f1c004400b8b36344468c81b100160eb4687400b8012)))) (q (q (ReplayFast.packedGroup 6 0x2d12011c00d00b2266404a810c804302ac28e8174803f03e40098203004e06ca004c0090316007a004c01f08f61e6400f87b7004201ac2fb85590ade020c15c85550c06008c004859d005a067c07e830d226a222c205809701a60e62016c603003e156404180090f6e008403581b10bee15bc2aa81a101021e8409b80d3209a0bac0164021803e008404680110aaa07ac1c981b10bee122408d81b5057a016a046c08d003e1554010839319722394041805909a203bc0f585f71a2611242448093823602146fb408d8f6e1fea041c01f0e1e2d14301814d03f500862ac801f9972190400f9091102e3bba00fc01f001e0b5465c8201000d007e03d8cb903ea004c284808d003e080c0108c71010502362eb8cb903ea142402c8641019a023406d8189012102360ab8cb903ea142404681010472024c0a085791f59023665c81f50c8217a484e86d30d9a1a8c36c8ef305de31fc86040838106194406d4083a18e1944080407985c6004a039c20302e63fb4009405980e612040b584811782007400983cb0902004c000820308fe1c8402c85790cd5016600981d10362146c5e0872108ee00742bc805900e607743e8818703be063a039c7210b1e1e64266844d032a05c202cc1b10e4215e423b80130a3615c405580eb03ba3f2410d90e680a30f2c0c9403f886e06c2017c00b005d009e1338134801f0a3c046800f004e054c01f8f7d01361c5c1978b33015900fe007802702a615c41758129000a0a3c32690df02d201e40d28ffb2092075c08d885b0771009e0078005011a01cc2b881e70726009c86f816900a213d404183df09b9009e039808d000a0e4c0f3800f0ae20bac0d8828f0c9a009c2d5827300b202cc0d387c7007e09d412d855b10a63d142c38f31063a064416681d6807f0a3c32685710b5615e4039803f04050166147864d0ae2009c2d5857900e6023400281e704060bac5f6803f84363f240094027801e0bac147857108ae2fb404f8664801f0234008800500e6080c175828f0c9a15c400781e70726137401385ab0af2004c2828118804f19342cd8637000a0234079808d00e6156c00780050c9a0bac2b883930022079c26e806309a20a3c0138bed07f200fc06a8664807f26dc259402785d60a3c2b880e2801f003c002808d05d60a3c039864d0ae2030c013801b0a161e5451086db0b55003e002808d002203340d880730406003c1b78155006612c4009401185d601cc2b88011029d003e046800f00e60bac617828f0c9a15c426e8063007e101c04c85ab0ab6162c2c48127018900fe32682eb0ae2137403184c9051e01cc4fa8337007e4444206403f80e60a3c175857104b6193426e80630992003c1018c2f08a2110c3d08059007e05da02cc16916ea2fe201fc21b003a0b340ad81c506920bbc0ae82a909a6033a007c005011a1252002c08d007e0e8c1758571016e32ac39c8013011a16e4002801d05d60a3c18f8571045e3df43bf800f19ba2c4405684d907d214e41978059079a3f941e78250816f0e8c00e808d05d60a3c039864d0ae2048c05c85ab04e6156c2c3858901ba018c80980051efa2cbc05b40dd85d606fc23e80cb83620b5c237878681730a3c04682eb0c9a0e8c0918095003a1dfc78b8459181e40447be8f41016f3374379408d802601cc10182eb051e19342b880b7089616ac2bc808d051a02e4016408d80e6080c326828f016e15c42a881f5089616ac17887a90e661b4c23c80cb018216344cf80dd05de06e400e80df0e2e121c0eb808d18ae076408f40df816e032c060828f0ae2267c06e832f05d6121c765825d02cd037686f816900f2054c6ab40cb851e19342b880b7089616ac2a88c2f019645ec17f40cb80e6154405b844b051e19342b885ab185e2ecc0b490df04ea0cdc883815301960b5c0d58c2d0b6902de05b8fad051e0bac2b880b720b611545f6821b0dbe07042a880730406307c0fa857b03c203741338138816f1544175828f0c9a15c40be80b70f8e037c8aa90f5032d037e147864d016e1f1c03980cb859a041205bc48702fa0614197864d0ae20a3c1758c2f016e292c12e80ad00c613d422240b98436039a05bc27305d602dc0d380df02fe228406580b882fb154486f816902fa068c87a8c2d05ad05f6147857105d6065a005c00b02f90576005815c8407002c4cd42018016265a0fec00b10fd07de00582d282f7002c0bd40a38016028a06ec00b01b9041600581048043002c01041f5801626820b9c00b02e507c6005908483df002c8d241ed80162dda0f3c00b0f610796005879a83c3002c59841dd80162dba0ebc00b1771074e00586ce839b002c53b41c9801642ba0e1c00b21050706005906e836f002c42141b3801620420cec00b10ad063e0058a60830f002c55041778016236a0b5c00b12e1057e005899482af002c47a415580162aa20a0c00b15b104e60058a30826b002c3fb411f80162e22089c00b162d04060058ad281f3002c41540f58016253a072c00b1279036e00589f0819f002c4d440c98016283a048c00b137d01ee005890e80a7002c4eb40478016278201cc00b124d00ce0058a12802b002c4bf401380162692008ccdd0c56093a005c5f50f06004c00585d1002a103c0e880111a4e17d40e08782802b00542fa87830ba200cc59b86728067002c00985f50f06) (ReplayFast.packedGroup 6 0x42448559090200140e7804508a2110c40382050189005e000854f0bee1554123855900ca00140a580af1b4616a42cd8d13014e1d5c55e8aa7008a367a00ac5590001004e2fb8000801f367471782131cbd003610680008017250c08e88728003001403d81770016003c00081d502ad000600080cd0a0e0392000c1770002023400a807b0002080c04f82ab0da61a647fc81f50aa2009c0228520801703d4005807b02ae002400680ce80170024005400d81ca06ec0bb400b801a0724013802f0405001623d800b001e11ec23e8477001602ac002801708f2006416c81ad006a028c2678c791db601b46c080290102386a005c01703d6001623e847708f6006416b847b0016003c00b81fd000a080c23c801902e6004c70890bf1b1a019403f8053008e0a9c0484013802e11ec00781730406004c7f68c5909d6007c3ad400b88f6006416c8477035a028c708847b002e002c101400588f6009400d84cf000a005c1018019089a11f40d682d9014631e4708806d01560072012c01b004a3614085847b002e009c1018009001e055c0e484ad00f5009600b847b004e01e4101400588fa11ec00c82d708f600b471a8005004900b623d801908ee00a200dc47b002e00b41018479003205ac0ab801b007201ea016c01708f6025a012c47b002e05ca00ec1f100f5005e23e801908f611e400e8477159a152c00b911d22620b5c056852900be041c0578193025e001c06090bb02f60b7c04c803f02d5005e00e84750c1a11f42a58acd08ee11e423d8019015e005c05990bb1e32032a00bc6230c1a0b5c006856d025e005c01280a500ea1a6c06585a9129a03c447081a8803b11f400e804f001a1b1a014c2d9035a028c70f401d8052006452e801d015604ec23c847b072211dc08a804905ae0bb43a080fb0b52016c05040298032007431087b701fe29642398532803b006423d801d027e0b5a00ec47b003a0e2c00c87b701fe0e4452c800d231e29742a580290cba04ec08b812700620c540e9802d1bb23d1c5f5806b02ad00c63268346805b0c5404581d31a6100a600c87b701fe00741c083910052296423885cb038e00b43648835027a2bfc2d38d13011500b62e581270205007600c80ff08fa007467182a2803b15b400c87b701fe11c4021805f14b2012423e86c9017e30a4289820b2286064c0608511055e11e423b847b00c6104c85d864d02c90066016855508fa00b402681fd00320e241c58381226211dc018801d00e640441bd807d0c6900c60048087016202f42a5819d036e04d405d845903ea00fc03280b8803b168c0164019805a15b4026802d0032007423b85330a1e07d40188019152211d2021c60b0769007634d81e9022e01a43068474803300b42ab8477005a0e44021804d0012152c0e481f500a200640248acd08ea05b400e4051805a152c0fa847720c200c6427801d899e0074004835b002605ac0af8051190900660138391003207f41158095113616a402a810b006201946b58156812b0e4400c822b00b6152c0fa856d0012009c0fe809500aa02dc2ce80b90216019401840b9802636c46cc857b039900c60188052816f0254115801302ae03946b58151043a020c72e40958012025202dc43500b602e204ac849221e01da021c02d016e11dc23e80c30086025405181ad07220b6c70c8d810106386a061c0c3005902de01680b701872b3423b847d012a009c05180090172057c0678cd71fa902e60b5803f02bd02de0958fcc814339e46d180831cf902562ab802d88f600b4267804d040601ec0ab816b03be00742ff84b501420252016c47b009a055c013807b0012072401640a188f2006a04cc0991cfd00f601e86e2813f120c23b848103ad026e6ef8e65046e38d201cc2a70071026674084a31c1d025e0028034812b174c119408d8406076c03d408b8aaa05da044c3ad0361020e1d781b081030ec40d8407f876606c2032c065036101f624b83e0803b131c00e40738c0a0072037c1ff001d01ae04582348067188c019405b899e01f202cc11b0e1501061378144807b146c0a440338c2a060a018c5d703ed00b68678202804f00b423b8026805b009c5e081e4804f00b40e181c1019a004c566810b004e152c0728a2f03ea0f2480e87691dd62d2403d402d840603940bb807b04ce004a013c009019d008e01891410d5d00862448656803f1ae401e401b86da06c2004c009185a006c3019039028e007c176401b803e0a0c25a801b0ab201ca00dc6031ed203a47b486410c6e166c00d8b450362188c00f82831972016430185cd1732015c0ba82c100421e9487780a9123e0202010c4d1014a0e0c23d887b02d5006e320801b0c7618dc25583610285006e65c80890f320a0c82a8b1101a20ff400d81b10ab6122403a8080803f00240068cb900b2008c2fe802703ea080c0108799003e07042ad8041005a123c0b7402d805a2d7c0f681ef06e607cc019401f801a080c00f84c9061e15c4068817500fe02cc04c857921b21704445404186ca2d7a010c00d0082016401382030046070c7f681d100b6166c2ce80e10132008202dc041001a009c65c855b001a15c4225801f0331010602c85710c82180c02680ab00dd00b608980c90212061a013c559185a00342b880590c82180c02680ab0d6e2bec28e812100821344050863719a6)) (q (ReplayFast.packedGroup 5 0xd608d8025010a00d46f1404999ea3a2c0de8a7d011e0954340403786ce09f417b8036808f001c06380a70a76341a006c2451cc5002e006800a806f003401b4045801a2642021c00d0095010600681e28073003443c4035801a46fa000cafb000100ce0068fee805f191c000402d81562e0200dc0010ab20004244800d0002006c24081ac8037000424080011c3e00140168dfb003621cc01780331cf100be00080050aaa003400d886310ce1d5c43c81db1c6900b6002811a803700b400d8da2805b0004242800102620a146ef802d1c3e346c65a913105f201dc4248dfb1cf238d405a8e651d32052c33f82ad1cfa3a047df8f4b06a2109c1d4892f0a6a0514003402d8262009c012c00d0359006e00681310036387c01381ac8037000402e81331bf6049424280a0802f02ac0304011800200342408278801b00042fb80010ab2005c00080050032021400d85590012027c066802b238601640068021004a085447582eb17f215c4008802d02d202b43ab818501e200ea010c5550001006e00085590002072c00d401d8062007200dc001005e0064002800900b200ac0068021021e470c2aa8025008a085443282eb005a1d5c00d4033808a127a010c001002f0064002811b002e008407b4017800a006408d8017006344c432b8df71bf602246fc402f800215640008555005e00640028085023607ac5a5402f8002155400c80050236021462082eb17f215c4008828f02d231cc583806f1aee06140198ecb01e205fc6fd875700fe024a016c1810057153c0004029808a0582013c48100010096000800509123322010c0010042122427d80ed00e1008600080090aaa2fe401081eb0b5203ec0128c0b1a250096000855517f207ac0028489023602145a540218042000200fce331c62020c6c6401d80ca35da00dc0010a9e155432482f903d61d846cf828f1ab500662448000801b000424089070ab2003401f89010032006c00e80730056056200ec009118a24440028903000215642408907008a3ad4399872f0d321d1c6458ad511be063439b401b800200642aa8009001a091c2408005019a12242ac80ab1726004c2a780590036019403f8b5f13a9006e0f58005023635dc15e8d8c8033135400040179aee02046fc400d918a00042408907001a00042fb80190159003600085550012091c2ac80650902241c2fb854f002e00646d18da5001a166c5608abd1b4e18b405380411b39006600084890ab200141428cb510920be485f8657047a3d7c04d8680801b000409685f70aaa12242ac8481000a368c2d480191b3e150c00687571aee100c228840513ea313c10286908033) (q (ReplayFast.packedGroup 4 0x16a400e8da71b36360421480d71b4a04640bc8beb05121fd40034001801a00840018019002a003c00080671b1a38cc71886570112006a000c0210032005400280ab00c202b46cf803b000200f42d480d90139003e006802100060054002800f0022367c01d8d8d089216842d48d1317d6179c47840118032005400b80190cae006c00a8005196a00c40b1803f0042000c00280cd0032016401a890119921a040118040801f0034017800300320054002856f001e195c67a8849196a06842a085ab006204440478680801f15bc0108015015a00ec6c685a911e202ac06c8540801b002c09580210006006400a8005077a066c3ab8d771b1a0af400c83bd1aee001401080150eae36348eb8163015a02ac0008993004a1d3a001c019002a001402e802900ca000c00d8081004200ec1c98757035e15bc719820f00ce00b40034003801600a4095800300ba006400280210b42166c2d4800d176a07ac03480ab0a162fac023800e801b000c02e8015000a002c689800d058e020c02f801100ae02a2008c011003d00a600c80050069007600c800b025a00ca008cd9f04263982007c025238601146f1400b800a008400c80150056009c01a80090016470c13e803703f2001c02488171e8e3cf4007400b806a046c0668011003a00e4005802910cd) (ReplayFast.packedGroup 1 0x130012009c015800d001600840018019002a00040e882f904c207ac02188e31b42367c01d80ab0b36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34100 : (runProg 6 (evenMask 217) (s34100,get4 s34100 0) p34100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h54 h64 h75 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s34100 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u23 23),(R (R Z5134 u84 84) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1959,Z6032,Z1959,Z1959⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7145 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4750 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5328 u90 90) u93 93),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6322 u99 99),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3380,(R (R Z7760 u28 28) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u23 23),(R Z5514 u93 93),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2507,Z6514,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u71 Z733 71),(R (R Z5020 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z5767,Z1746,Z1746⟩,⟨Z2842,(R Z6783 u28 28),Z2842,Z2842⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4399 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u23 23),(R Z5171 u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1990 7),Z6080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),(R (R Z7450 u28 28) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z296,Z4839,Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5371 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z6370,Z2308,Z2308⟩,Z3489⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4960 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1614,(R (R Z5562 u93 93) u117 117),Z1614,Z1614⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6566 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3675⟩,⟨⟨Z794,(R (R Z5049 u14 14) u78 78),Z794,Z794⟩,⟨(R Z1787 u43 43),(R Z5833 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6841 u28 28) u99 99),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5207 u90 90),Z1105,Z1105⟩,⟨Z2058,(R Z6132 u28 28),Z2058,Z2058⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7552,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4900 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1373 75),(R Z5407 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u62 Z2365 62),Z6416,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3534⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R (R Z4980 u14 14) u78 78),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1652,Z5606,Z1652,Z1652⟩,⟨(R Z2638 u52 52),(R Z6620 u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3755⟩,⟨⟨(R u65 Z845 65),(R Z5072 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5930,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4067 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨Z157,Z4732,Z157,Z157⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨Z3327,(R Z7689 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4922 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,(R Z5450 u117 117),Z1464,Z1464⟩,⟨(R Z2426 u43 43),Z6462,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3579⟩,⟨⟨Z615,(R (R Z5000 u14 14) u78 78),Z615,Z615⟩,⟨(R u65 Z1704 65),Z5686,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6678 u111 111),Z2735,Z2735⟩,Z3787⟩,⟨⟨Z884,(R Z5100 u84 84),Z884,Z884⟩,⟨(R Z1922 u117 117),Z5994,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3020 57),(R Z7017 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4284 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5140 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u126 Z3195 126),Z7158,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4764 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R (R Z5339 u90 90) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6332,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3386,(R Z7822 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,(R Z5524 u93 93),Z1586,Z1586⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,Z5788,Z1752,Z1752⟩,⟨(R u120 Z2857 120),Z6794,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4408 u93 93) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5181 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6092 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3229,(R Z7491 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z306 7),Z4847,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1312 u28 28),(R Z5380 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2320,Z6380,Z2320,Z2320⟩,Z3503⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z4965 u14 14) u78 78),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1634,(R Z5571 u93 93),Z1634,Z1634⟩,⟨(R u116 Z2589 116),(R Z6574 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3694⟩,⟨⟨(R Z805 u78 78),(R (R Z5056 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1791 u43 43),Z5845,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6848,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4624,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5224 u93 93),Z1114,Z1114⟩,⟨Z2067,Z6152,Z2067,Z2067⟩,⟨(R u126 Z3303 126),(R Z7589 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u75 Z1384 75),(R Z5417 u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2382 126),(R Z6424 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3548⟩,⟨⟨(R u75 Z580 75),(R (R Z4985 u14 14) u78 78),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1656,(R Z5649 u117 117),Z1656,Z1656⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6634 u99 99),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3760⟩,⟨⟨(R u65 Z853 65),(R (R Z5076 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6896,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4079 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R (R Z4736 u14 14) u78 78),Z163,Z163⟩,⟨(R u71 Z1167 71),Z5296,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u44 44),Z6294,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3337,(R Z7709 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4926 u14 14) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1472 u30 30),Z5458,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,Z6476,Z2463,Z2463⟩,Z3594⟩,⟨⟨(R Z623 u14 14),(R (R Z5005 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1715,(R Z5698 u117 117),Z1715,Z1715⟩,⟨(R Z2744 u54 54),Z6713,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3805⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5108 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1926,(R Z6002 u99 99),Z1926,Z1926⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨(R u126 Z3200 126),(R Z7401 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z270,(R Z4793 u90 90),Z270,Z270⟩,⟨(R u120 Z1224 120),(R Z5353 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2284 108),Z6354,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3439⟩,⟨⟨Z460,(R (R (R Z4951 u14 14) u78 78) u90 90),Z460,Z460⟩,⟨Z1598,(R Z5531 u93 93),Z1598,Z1598⟩,⟨(R u121 Z2541 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨Z775,(R (R Z5037 u14 14) u78 78),Z775,Z775⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨Z2868,(R Z6799 u99 99),Z2868,Z2868⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5192 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3233 u64 64),(R Z7523 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4857,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,(R Z5392 u90 90),Z1359,Z1359⟩,⟨(R Z2346 u105 105),(R Z6392 u111 111),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3512⟩,⟨⟨Z546,(R (R (R Z4969 u14 14) u78 78) u93 93),Z546,Z546⟩,⟨Z1640,(R Z5579 u93 93),Z1640,Z1640⟩,⟨(R u116 Z2602 116),Z6584,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩,⟨⟨Z809,(R Z5060 u84 84),Z809,Z809⟩,⟨Z1825,(R Z5858 u117 117),Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z6877,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5233 u93 93),Z1119,Z1119⟩,⟨(R u120 Z2072 120),Z6240,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3318,(R (R Z7594 u28 28) u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1430,(R (R Z5427 u93 93) u117 117),Z1430,Z1430⟩,⟨(R Z2396 u78 78),(R Z6438 u111 111),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3566⟩,⟨⟨Z586,(R (R Z4990 u14 14) u78 78),Z586,Z586⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6650 u99 99),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3775⟩,⟨⟨Z864,(R (R Z5081 u84 84) u90 90),Z864,Z864⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4740 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1174 71),Z5306,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2175 108),Z6304,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3352,(R Z7735 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z386,(R (R Z4931 u14 14) u78 78),Z386,Z386⟩,⟨Z1554,Z5487,Z1554,Z1554⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6496 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3610⟩,⟨⟨(R Z651 u93 93),(R (R Z5010 u14 14) u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1727,(R Z5728 u117 117),Z1727,Z1727⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6734,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3821⟩,⟨⟨(R Z915 u90 90),(R (R Z5113 u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7107,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5166 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6070,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7445 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z289,(R Z4825 u93 93),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5363 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,(R Z6362 u28 28),Z2299,Z2299⟩,Z3469⟩,⟨⟨(R Z488 u78 78),(R (R Z4955 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1603 u93 93),(R Z5550 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2556 u117 117),(R Z6550 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3663⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6824,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5198 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,Z6124,Z2052,Z2052⟩,⟨(R Z3259 u123 123),(R Z7530 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4882,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5399 u90 90) u117 117),Z1368,Z1368⟩,⟨(R u62 Z2354 62),Z6408,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3522⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4974 u14 14) u78 78) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1644,(R Z5586 u93 93),Z1644,Z1644⟩,⟨Z2631,(R Z6604 u99 99),Z2631,Z2631⟩,Z3735⟩,⟨⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,Z5906,Z1857,Z1857⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,Z5246,Z1125,Z1125⟩,⟨Z2078,(R Z6256 u28 28),Z2078,Z2078⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1445 u84 84),Z5441,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2415,Z6452,Z2415,Z2415⟩,Z3572⟩,⟨⟨(R u108 Z590 108),(R (R Z4995 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1674 1),Z5670,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6662 u111 111),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3782⟩,⟨⟨Z878,(R (R Z5087 u84 84) u90 90),Z878,Z878⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z4745 u14 14) u78 78),Z194,Z194⟩,⟨Z1193,(R Z5321 u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6312 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3359,(R Z7743 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1563,(R Z5504 u117 117),Z1563,Z1563⟩,⟨(R u108 Z2497 108),Z6504,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3615⟩,⟨⟨(R u7 Z714 7),(R (R Z5015 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z5741,Z1736,Z1736⟩,⟨Z2825,Z6740,Z2825,Z2825⟩,Z3830⟩,⟨⟨Z926,(R Z5128 u84 84),Z926,Z926⟩,⟨Z1952,Z6028,Z1952,Z1952⟩,⟨Z3124,(R (R Z7130 u28 28) u99 99),Z3124,Z3124⟩,(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4256 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5136 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1961,Z6040,Z1961,Z1961⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7146,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4751 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5332 u90 90) u93 93),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6324 u99 99),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3382,(R Z7769 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u23 23),(R (R Z5517 u93 93) u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u57 Z2509 57),Z6516,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5029 u14 14) u78 78),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨(R (R Z2849 u23 23) u56 56),Z6785,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4404 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1047 u23 23),(R Z5172 u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1992 7),Z6082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z7461 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4841,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5374 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,(R Z6374 u99 99),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u75 Z522 75),(R (R Z4961 u14 14) u78 78),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6568 u28 28),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,Z3689⟩,⟨⟨Z801,(R (R Z5050 u14 14) u78 78),Z801,Z801⟩,⟨Z1788,(R Z5834 u117 117),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨(R u120 Z2059 120),Z6136,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3293 126),(R Z7568 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1375 75),(R Z5411 u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2370 u14 14),Z6418,(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3545⟩,⟨⟨(R u75 Z577 75),(R (R Z4981 u14 14) u78 78),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1653,Z5625,Z1653,Z1653⟩,⟨(R u116 Z2640 116),Z6626,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩,⟨⟨(R u65 Z847 65),(R (R Z5073 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),(R Z5942 u111 111),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2950 121),Z6893,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4068 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4733 u14 14) u78 78) u84 84),Z158,Z158⟩,⟨(R u71 Z1161 71),Z5271,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,Z6276,Z2141,Z2141⟩,⟨Z3328,(R (R Z7690 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u30 30),Z5452,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u43 43),Z6464,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3589⟩,⟨⟨Z618,(R (R Z5001 u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1706 u99 99) u105 105),Z5688,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨Z2738,(R Z6680 u111 111),Z2738,Z2738⟩,Z3789⟩,⟨⟨Z887,(R (R Z5103 u84 84) u93 93),Z887,Z887⟩,⟨(R Z1923 u117 117),Z5996,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),(R Z7072 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4291 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u67 67),(R Z5142 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1971,Z6048,Z1971,Z1971⟩,⟨(R u126 Z3197 126),(R Z7297 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z247,(R Z4768 u90 90),Z247,Z247⟩,⟨(R u120 Z1217 120),(R Z5344 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2279 108),(R Z6340 u111 111),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3388⟩,⟨⟨Z440,(R (R (R Z4947 u14 14) u78 78) u90 90),Z440,Z440⟩,⟨Z1588,(R Z5525 u93 93),Z1588,Z1588⟩,⟨(R u57 Z2521 57),(R Z6534 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5034 u14 14) u78 78),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1755,Z5817,Z1755,Z1755⟩,⟨(R u120 Z2858 120),Z6795,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R Z4416 u93 93),Z35,Z35⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5182 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6098,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3230,(R Z7502 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z313 7),Z4848,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5381 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2330,Z6382,Z2330,Z2330⟩,Z3505⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1635,(R (R Z5573 u93 93) u117 117),Z1635,Z1635⟩,⟨(R u116 Z2590 116),(R Z6576 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3696⟩,⟨⟨(R Z806 u78 78),(R (R Z5057 u84 84) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨(R u120 Z2928 120),(R Z6849 u99 99),(R u120 Z2928 120),(R u120 Z2928 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z5227 u93 93),Z1115,Z1115⟩,⟨(R u120 Z2068 120),(R Z6160 u111 111),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7590 u28 28) u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u123 123),(R Z5419 u93 93),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u108 (R u75 Z581 75) 108),(R (R Z4986 u14 14) u78 78),(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨Z1657,Z5652,Z1657,Z1657⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6636 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3762⟩,⟨⟨(R u65 Z854 65),(R (R Z5077 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6898 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4080 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4737 u14 14) u78 78) u93 93),Z164,Z164⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,Z6296,Z2161,Z2161⟩,⟨Z3339,(R Z7713 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4927 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1541 126),Z5462,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2469,(R Z6484 u111 111),Z2469,Z2469⟩,Z3596⟩,⟨⟨Z625,(R (R Z5006 u14 14) u78 78),Z625,Z625⟩,⟨Z1723,Z5701,Z1723,Z1723⟩,⟨Z2745,Z6717,Z2745,Z2745⟩,Z3806⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5109 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z6004 u99 99),Z1928,Z1928⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩,(R (R Z4119 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5155 u84 84),Z982,Z982⟩,⟨Z1975,Z6060,Z1975,Z1975⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4795 u90 90) u117 117),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 Z1228 120),(R Z5355 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2286 108),Z6356,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3443⟩,⟨⟨Z470,(R (R (R Z4952 u14 14) u78 78) u93 93),Z470,Z470⟩,⟨(R Z1600 u93 93),(R Z5532 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2542 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨Z777,(R (R (R Z5038 u14 14) u78 78) u117 117),Z777,Z777⟩,⟨Z1759,Z5822,Z1759,Z1759⟩,⟨Z2869,Z6801,Z2869,Z2869⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5193 u90 90),Z1079,Z1079⟩,⟨(R (R Z2024 u99 99) u111 111),Z6114,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R Z3234 u64 64),(R (R Z7524 u28 28) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2347 u105 105) u111 111),Z6398,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,Z3517⟩,⟨⟨Z557,(R (R (R Z4971 u14 14) u78 78) u93 93),Z557,Z557⟩,⟨Z1641,(R Z5580 u93 93),Z1641,Z1641⟩,⟨Z2611,(R Z6592 u111 111),Z2611,Z2611⟩,Z3712⟩,⟨⟨(R Z810 u78 78),(R Z5061 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1831,(R Z5871 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5234 u93 93),Z1121,Z1121⟩,⟨(R u120 Z2073 120),Z6244,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1439,(R Z5429 u93 93),Z1439,Z1439⟩,⟨Z2404,(R Z6440 u111 111),Z2404,Z2404⟩,Z3568⟩,⟨⟨(R u108 Z587 108),(R (R Z4991 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),Z5661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2700 116),(R Z6652 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3776⟩,⟨⟨Z873,(R (R Z5082 u84 84) u90 90),Z873,Z873⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4741 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5308 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2177 108),Z6308,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3353,(R Z7736 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R (R Z4933 u14 14) u78 78) u117 117),Z387,Z387⟩,⟨Z1556,Z5492,Z1556,Z1556⟩,⟨(R u108 Z2491 108),Z6498,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3611⟩,⟨⟨Z705,(R (R Z5011 u14 14) u78 78),Z705,Z705⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6735,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5114 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u54 54),(R Z6018 u111 111),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),(R Z7118 u28 28),(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4372 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5167 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6072,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),(R (R Z7446 u28 28) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z292,Z4828,Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z5365 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2300,(R Z6364 u28 28),Z2300,Z2300⟩,Z3470⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4956 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1604,(R Z5559 u93 93),Z1604,Z1604⟩,⟨Z2560,(R Z6552 u28 28),Z2560,Z2560⟩,Z3668⟩,⟨⟨(R Z782 u14 14),(R (R Z5045 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1763,Z5827,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6829 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5201 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),Z6128,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7539 u99 99),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4890 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5401 u90 90),Z1369,Z1369⟩,⟨(R u62 Z2356 62),(R Z6410 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨(R u75 Z573 75),(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨Z2632,Z6610,Z2632,Z2632⟩,Z3737⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5918,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,(R Z7633 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5446,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2417,(R Z6454 u28 28),Z2417,Z2417⟩,Z3574⟩,⟨⟨(R u108 Z591 108),(R (R Z4996 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1675 1),Z5680,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6664 u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3783⟩,⟨⟨Z879,(R Z5090 u84 84),Z879,Z879⟩,⟨Z1919,Z5988,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4746 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R Z5322 u90 90),Z1194,Z1194⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6316,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3372,(R Z7747 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,(R Z5505 u117 117),Z1566,Z1566⟩,⟨(R u108 Z2498 108),(R Z6506 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R (R Z5016 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z5742,Z1738,Z1738⟩,⟨Z2836,(R Z6741 u99 99),Z2836,Z2836⟩,Z3833⟩,⟨⟨(R Z938 u23 23),(R Z5130 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1954,Z6029,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4264 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5137 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1963,Z6042,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7147,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4752 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5334 u90 90) u93 93),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6328,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3384,Z7771,Z3384,Z3384⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1584,(R Z5519 u93 93),Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R Z6522 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R u71 Z739 71),(R (R Z5030 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6786 u99 99),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4405 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u23 23),(R Z5176 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),Z6084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3210 126),Z7463,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4842,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,(R Z6376 u99 99),Z2313,Z2313⟩,Z3500⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5565 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),Z6570,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3690⟩,⟨⟨Z803,(R (R (R Z5052 u14 14) u78 78) u117 117),Z803,Z803⟩,⟨(R Z1789 u43 43),(R Z5839 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z6845 u28 28) u111 111),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5218 u117 117),Z1112,Z1112⟩,⟨(R u120 Z2062 120),Z6138,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3294 126),(R Z7578 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1379 75),(R (R Z5413 u90 90) u117 117),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u126 Z2377 126),Z6420,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨(R u75 Z578 75),(R (R Z4983 u14 14) u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1654,Z5631,Z1654,Z1654⟩,⟨(R u116 Z2643 116),Z6628,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3757⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1863 116),Z5956,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2951 121),(R Z6894 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4734 u14 14) u78 78),Z161,Z161⟩,⟨(R u71 Z1163 71),Z5287,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2143,(R Z6284 u111 111),Z2143,Z2143⟩,⟨Z3333,(R Z7692 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4924 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1470 u30 30),Z5453,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z6468 u99 99),Z2454,Z2454⟩,Z3591⟩,⟨⟨(R Z620 u14 14),(R (R Z5002 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R Z2740 u54 54),Z6688,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3801⟩,⟨⟨Z897,(R (R Z5104 u84 84) u93 93),Z897,Z897⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z7082,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4292 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R (R Z5144 u84 84) u117 117),Z971,Z971⟩,⟨Z1972,Z6050,Z1972,Z1972⟩,⟨(R u126 Z3198 126),(R Z7322 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4778,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨(R u108 Z2281 108),Z6348,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3390⟩,⟨⟨Z450,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z450,Z450⟩,⟨Z1589,(R Z5527 u93 93),Z1589,Z1589⟩,⟨(R u57 Z2522 57),(R Z6536 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩,⟨⟨Z758,(R (R Z5035 u14 14) u78 78),Z758,Z758⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R u120 Z2859 120),(R Z6796 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4420 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5188 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z6100,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,(R Z7512 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),Z4849,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨(R (R Z2342 u105 105) u111 111),Z6384,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,Z3506⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1637,(R Z5576 u93 93),Z1637,Z1637⟩,⟨Z2596,Z6580,Z2596,Z2596⟩,Z3703⟩,⟨⟨(R Z807 u78 78),(R Z5058 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1819,(R Z5848 u117 117),Z1819,Z1819⟩,⟨(R u57 Z2938 57),Z6851,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4633 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R Z5229 u93 93),Z1116,Z1116⟩,⟨(R u120 Z2070 120),Z6168,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7591 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1426,(R Z5423 u93 93),Z1426,Z1426⟩,⟨(R u126 Z2388 126),Z6430,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨(R u108 (R u75 Z582 75) 108),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨Z1658,Z5653,Z1658,Z1658⟩,⟨(R u116 Z2694 116),(R (R Z6642 u99 99) u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R (R Z5078 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4738 u14 14) u78 78),Z166,Z166⟩,⟨(R u71 Z1171 71),Z5302,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u44 44),Z6298,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3341,Z7718,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4929 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5468,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6492,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3608⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5007 u14 14) u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1724,(R Z5703 u117 117),Z1724,Z1724⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6719,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3809⟩,⟨⟨(R Z913 u84 84),(R (R Z5110 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7096,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4120 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5156 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1976,(R Z6062 u28 28),Z1976,Z1976⟩,⟨(R u126 Z3202 126),(R Z7434 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z285,(R Z4818 u93 93),Z285,Z285⟩,⟨(R Z1229 u84 84),(R Z5358 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2294 108),Z6358,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3446⟩,⟨⟨Z481,(R (R Z4953 u14 14) u78 78),Z481,Z481⟩,⟨(R Z1601 u93 93),(R Z5534 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2547 121),(R Z6546 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨Z778,(R (R Z5040 u14 14) u78 78),Z778,Z778⟩,⟨Z1760,Z5823,Z1760,Z1760⟩,⟨(R Z2877 u117 117),(R Z6808 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5194 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2030,Z6116,Z2030,Z2030⟩,⟨(R Z3235 u64 64),(R Z7526 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4867,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5396 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2348,Z6400,Z2348,Z2348⟩,Z3519⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z4972 u14 14) u78 78) u93 93),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1642,(R (R Z5582 u93 93) u117 117),Z1642,Z1642⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,Z3713⟩,⟨⟨Z811,(R Z5063 u84 84),Z811,Z811⟩,⟨(R (R Z1844 u44 44) u52 52),Z5890,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2942 57),Z6886,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4648,Z87,Z87⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R u120 Z2075 120),Z6248,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5435,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2409,Z6446,Z2409,Z2409⟩,Z3569⟩,⟨⟨(R u108 Z588 108),(R (R Z4992 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),Z5662,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6654,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3778⟩,⟨⟨Z875,(R (R Z5083 u84 84) u90 90),Z875,Z875⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4743 u14 14) u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1177,(R Z5309 u117 117),Z1177,Z1177⟩,⟨(R Z2187 u105 105),(R Z6310 u28 28),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3355,(R (R Z7741 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4935 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z5494,Z1557,Z1557⟩,⟨(R u108 Z2493 108),Z6500,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),(R (R Z5013 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5731,Z1734,Z1734⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3824⟩,⟨⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R Z1950 u54 54),(R Z6020 u111 111),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7128 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5168 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z6074 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),(R Z7447 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4834 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5366 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,Z6366,Z2302,Z2302⟩,Z3471⟩,⟨⟨(R Z490 u90 90),(R (R Z4958 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1605 u93 93),(R Z5560 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2570,(R (R Z6558 u28 28) u111 111),Z2570,Z2570⟩,Z3670⟩,⟨⟨Z783,(R (R Z5046 u14 14) u78 78),Z783,Z783⟩,⟨Z1764,(R Z5828 u117 117),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5203 u90 90),Z1103,Z1103⟩,⟨(R Z2054 u56 56),(R Z6130 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7541,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4896,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1370 75),(R Z5403 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u62 Z2360 62),(R Z6412 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3525⟩,⟨⟨(R u75 Z574 75),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1649,Z5601,Z1649,Z1649⟩,⟨(R Z2634 u52 52),Z6612,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3749⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),Z5922,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2946 57),Z6890,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4716 u117 117),Z141,Z141⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨(R u57 Z2093 57),Z6264,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z7662,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1459,Z5448,Z1459,Z1459⟩,⟨(R Z2423 u43 43),(R Z6456 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3575⟩,⟨⟨(R u108 Z592 108),(R (R Z4997 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6670,Z2731,Z2731⟩,Z3784⟩,⟨⟨Z881,(R Z5096 u84 84),Z881,Z881⟩,⟨(R Z1920 u117 117),(R Z5990 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R (R Z5323 u90 90) u117 117),Z1199,Z1199⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6318,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3373,(R (R Z7749 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1574 u23 23),Z5508,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2500,(R Z6508 u99 99),Z2500,Z2500⟩,Z3618⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z5746,Z1739,Z1739⟩,⟨Z2837,Z6742,Z2837,Z2837⟩,Z3835⟩,⟨⟨(R Z940 u23 23),(R Z5132 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7134 u28 28) u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4276 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5138 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1965,Z6044,Z1965,Z1965⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7153 u99 99),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4762 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6330,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3385,(R Z7777 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1585,(R Z5520 u93 93),Z1585,Z1585⟩,⟨(R u57 Z2515 57),(R Z6524 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5031 u14 14) u78 78),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1751,Z5782,Z1751,Z1751⟩,⟨(R u120 Z2856 120),Z6788,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4407 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z5178 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6090 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R Z7469 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),Z4843,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,Z6378,Z2316,Z2316⟩,Z3501⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z4964 u14 14) u78 78),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5570 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6572,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3691⟩,⟨⟨Z804,(R (R (R Z5053 u14 14) u78 78) u117 117),Z804,Z804⟩,⟨(R Z1790 u43 43),(R Z5843 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6847 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4584,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z5222 u93 93),Z1113,Z1113⟩,⟨(R u120 Z2064 120),Z6148,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7588 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4906 u14 14) u78 78) u84 84),Z334,Z334⟩,⟨(R u75 Z1381 75),(R (R Z5414 u90 90) u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 Z2380 126),(R Z6422 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩,⟨⟨(R u108 (R u75 Z579 75) 108),(R (R Z4984 u14 14) u78 78),(R u108 (R u75 Z579 75) 108),(R u108 (R u75 Z579 75) 108)⟩,⟨Z1655,Z5636,Z1655,Z1655⟩,⟨(R u116 Z2646 116),(R Z6632 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R (R Z5075 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5960,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4072 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4735 u14 14) u78 78) u90 90),Z162,Z162⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u44 44),Z6292,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3335,(R Z7696 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4925 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1471 u30 30),Z5456,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2458,Z6472,Z2458,Z2458⟩,Z3593⟩,⟨⟨(R Z621 u14 14),(R (R Z5004 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1714,Z5696,Z1714,Z1714⟩,⟨(R Z2741 u54 54),(R Z6708 u111 111),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3803⟩,⟨⟨Z909,(R (R Z5107 u84 84) u93 93),Z909,Z909⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z7083,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4296 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨Z1973,Z6052,Z1973,Z1973⟩,⟨(R u126 Z3199 126),(R Z7357 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4787 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u120 Z1223 120),(R Z5352 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2283 108),Z6352,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3437⟩,⟨⟨Z456,(R (R (R Z4950 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨Z1597,(R Z5530 u93 93),Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨Z768,(R (R Z5036 u14 14) u78 78),Z768,Z768⟩,⟨Z1757,(R Z5819 u117 117),Z1757,Z1757⟩,⟨(R u120 Z2860 120),Z6798,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5189 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6108,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3232 u64 64),(R Z7522 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4853,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1352,(R Z5391 u90 90),Z1352,Z1352⟩,⟨(R (R Z2344 u105 105) u111 111),(R Z6390 u111 111),(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,Z3509⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1638,(R (R Z5577 u93 93) u117 117),Z1638,Z1638⟩,⟨(R u116 Z2599 116),Z6582,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3708⟩,⟨⟨(R Z808 u78 78),(R (R Z5059 u84 84) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1822,Z5852,Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6860 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5231 u93 93) u117 117),Z1118,Z1118⟩,⟨Z2071,Z6236,Z2071,Z2071⟩,⟨(R u126 Z3306 126),(R Z7592 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z5425 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2391 126),Z6432,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨Z583,(R (R Z4989 u14 14) u78 78),Z583,Z583⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6644 u99 99) u111 111),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3764⟩,⟨⟨Z859,(R (R Z5080 u84 84) u90 90),Z859,Z859⟩,⟨Z1888,Z5974,Z1888,Z1888⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R Z6936 u28 28),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4739 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),Z5305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2173 108),Z6300,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3351,(R Z7733 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4930 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,Z5482,Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6494 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3609⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1726,Z5715,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6720,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3818⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1935,Z6010,Z1935,Z1935⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7097 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4356 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5165 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u126 Z3203 126),(R Z7444 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z286,(R (R Z4822 u93 93) u117 117),Z286,Z286⟩,⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨Z2295,Z6360,Z2295,Z2295⟩,Z3447⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4954 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1602 u93 93),(R Z5540 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R Z779 u14 14),(R (R Z5041 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1761,(R Z5824 u117 117),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6818,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7528 u28 28) u111 111),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5397 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u62 Z2351 62),Z6404,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3521⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z4973 u14 14) u78 78) u93 93),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1643,(R (R Z5583 u93 93) u117 117),Z1643,Z1643⟩,⟨Z2626,(R Z6602 u99 99),Z2626,Z2626⟩,Z3715⟩,⟨⟨(R u1 Z814 1),(R Z5065 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1855 108),Z5898,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R Z5243 u117 117),Z1124,Z1124⟩,⟨(R u120 Z2076 120),Z6252,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3322,(R Z7609 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5439 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2411,Z6448,Z2411,Z2411⟩,Z3570⟩,⟨⟨Z589,(R (R Z4994 u14 14) u78 78),Z589,Z589⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6656,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3780⟩,⟨⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨Z1899,Z5984,Z1899,Z1899⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4744 u14 14) u78 78),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6311 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3357,(R Z7742 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4936 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1560,Z5498,Z1560,Z1560⟩,⟨Z2495,Z6502,Z2495,Z2495⟩,Z3614⟩,⟨⟨(R u7 Z713 7),(R (R Z5014 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5736,Z1735,Z1735⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3825⟩,⟨⟨Z921,(R Z5127 u84 84),Z921,Z921⟩,⟨Z1951,Z6026,Z1951,Z1951⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7129 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4393 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u23 23),(R Z5170 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1987 7),(R Z6076 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3207 126),(R Z7448 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4838,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5367 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2304,Z6368,Z2304,Z2304⟩,Z3472⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4959 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1606,(R Z5561 u93 93),Z1606,Z1606⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6560 u28 28) u111 111),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3672⟩,⟨⟨Z790,(R (R (R Z5047 u14 14) u78 78) u117 117),Z790,Z790⟩,⟨Z1771,Z5831,Z1771,Z1771⟩,⟨(R u120 Z2914 120),(R Z6840 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R Z5206 u90 90),Z1104,Z1104⟩,⟨(R Z2055 u56 56),(R Z6131 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3291 126),(R Z7547 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4899 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨(R u62 Z2362 62),Z6414,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3531⟩,⟨⟨(R u75 Z575 75),(R (R (R Z4978 u14 14) u78 78) u93 93),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R Z2635 u52 52),(R Z6618 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1860 116),(R Z5926 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4065 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨Z155,(R Z4719 u117 117),Z155,Z155⟩,⟨Z1128,Z5260,Z1128,Z1128⟩,⟨(R Z2105 u43 43),(R Z6268 u99 99),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3326,(R Z7688 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,Z5449,Z1461,Z1461⟩,⟨Z2425,Z6460,Z2425,Z2425⟩,Z3577⟩,⟨⟨Z599,(R (R (R Z4998 u14 14) u78 78) u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5685,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,Z6672,Z2732,Z2732⟩,Z3786⟩,⟨⟨Z882,(R Z5097 u84 84),Z882,Z882⟩,⟨(R Z1921 u117 117),(R Z5992 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3019 57),(R Z6996 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4749 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u23 23),(R Z5326 u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6320,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1577 u23 23),(R Z5513 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R Z2504 u111 111),Z6512,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R (R Z5019 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5752,Z1743,Z1743⟩,⟨Z2839,Z6743,Z2839,Z2839⟩,Z3854⟩,⟨⟨(R Z942 u23 23),(R Z5133 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1957,Z6031,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34100 ok34100)
