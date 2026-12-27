import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85769423388683) (lf 57349) (lf 57349)) (node (lf 1958055) (lf 8043699245025388494892) (lf 1958055) (lf 1958055)) (node (lf 101553310987325458780586000) (lf 1026943867457142880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 112161729912964) (lf 1117015860944044043) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 12691900403601361141784) (lf 137999715434516) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3285391) (lf 7969786155846221561878) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897477251082) (lf 116555749425176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747322053) (lf 7517061178) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 1130517866820010022) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 8191210146121038413866) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1035937872975020104) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584129097) (lf 6493884492663606050824) (lf 7584129097) (lf 7584129097)) (lf 3318163))) (node (node (node (lf 1335443) (lf 1008906378532012043) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 8412724198492798189612) (lf 1466531) (lf 1466531)) (node (lf 1794259) (lf 1117019159479058534) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 8191120057635816423436) (lf 974903) (lf 974903))) (node (node (lf 3288604689) (lf 1008892084880637976) (lf 3288604689) (lf 3288604689)) (node (lf 106115691389105) (lf 100063075188790) (lf 106115691389105) (lf 106115691389105)) (node (lf 50033349713947) (lf 1130514567211335702) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 7453340374375221149722) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663780156267462668) (lf 126451354222616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027628456416746422278) (lf 9150503900445091135552) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141302345441441) (lf 855780694075883568) (lf 141302345441441) (lf 141302345441441)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 126456052375714) (lf 8486484144393913319452) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921869) (lf 9150566957436944203852) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535279146) (lf 7674521149379438624776) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 981890277923356679) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 981884780365168694) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960574963908) (lf 1130494775062216712) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200232120) (lf 738672804676943892) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10182728842672787832836) (lf 900819985864507416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5033746499) (lf 1035937872303685690) (lf 5033746499) (lf 5033746499)) (node (lf 1810525) (lf 1130522264061280282) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 6494001601647080685604) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 7084369465202851627036) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 1008911877164236864) (lf 5436416071) (lf 5436416071)) (node (lf 1035953273856082082) (lf 909831586185822270) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260743)) (node (node (lf 10994736881380117200906) (lf 1116978477548830748) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 8412697198885266473044) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 6494001586253917896712) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 13422895236) (lf 112157300195339) (lf 13422895236) (lf 13422895236)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060246) (lf 720652914045222924) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7449862207) (lf 101166210138132) (lf 7449862207) (lf 7449862207))) (node (node (lf 48929945346069) (lf 1035933474257109016) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042021443) (lf 1117009263874179130) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305037) (lf 1130494776941264932) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 7969786164642314584102) (lf 3522845) (lf 3522845))) (node (node (lf 15033704604) (lf 7379562406379015110684) (lf 15033704604) (lf 15033704604)) (node (lf 119310502125765) (lf 8486457146985404858440) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 1130534361642156102) (lf 6912794663) (lf 6912794663)) (lf 3375445)) (node (node (lf 97318390243469) (lf 1116987273641410604) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 7674701293364533772296) (lf 62129856716849) (lf 62129856716849)) (lf 123151744958475)))) (node (node (node (node (lf 548869) (lf 94561892663307) (lf 548869) (lf 548869)) (node (lf 4362477613) (lf 9150503889449974857772) (lf 4362477613) (lf 4362477613)) (node (lf 123159329734856) (lf 1035951067114553440) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056371) (lf 8191048000041778364428) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 1117018059967332363) (lf 253969) (lf 253969)) (node (lf 4228341815) (lf 981884781439172662) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 138001460477972) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023))) (node (node (lf 119857237680274) (lf 119853881704472) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907571875973) (lf 7822320312737077985344) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600452128) (lf 1130500274902138922) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 936849889374634032) (lf 3359031) (lf 3359031))) (node (node (lf 15369281699) (lf 918820093004709916) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 1117002666804641864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098313) (lf 747672307484491784) (lf 8121098313) (lf 8121098313)) (lf 3440993))) (node (node (node (lf 1089541) (lf 105557411708939) (lf 1089541) (lf 1089541)) (node (lf 12416606373) (lf 1026915280154820652) (lf 12416606373) (lf 12416606373)) (node (lf 14698569875) (lf 137998776573974) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 855785093665898508) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 85769423388696) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744801) (lf 918839882200645690) (lf 141300197744801) (lf 141300197744801)) (node (lf 12765561280206010400794) (lf 1130534358420930582) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 136347495825432) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 954868681233039424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191840) (lf 1130514568956166192) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 1071971072872398928) (lf 3473729) (lf 3473729))) (node (node (lf 3288653833) (lf 8412724189696705167388) (lf 3288653833) (lf 3288653833)) (node (lf 59928551661581) (lf 1008918474234003532) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 6051252706886319079432) (lf 7584194667) (lf 7584194667)) (lf 3359091))) (node (node (node (lf 188423) (lf 1035933474257109003) (lf 188423) (lf 188423)) (node (lf 101717107859607) (lf 100062672142390) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716441) (lf 855758703843328008) (lf 16577716441) (lf 16577716441)) (node (lf 761917) (lf 855766396733407252) (lf 761917) (lf 761917))) (node (node (lf 1237015) (lf 100062672109592) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 954875276826345530) (lf 13356277955) (lf 13356277955)) (node (lf 6241869853) (lf 1130494776672829472) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 8781397866791225835556) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 1035933474525855808) (lf 4899528713) (lf 4899528713)) (node (lf 107598678076771388835266596) (lf 1130525565012131902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195211)) (node (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 8412724220483030745172) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211051) (lf 8781397851398063046664) (lf 7584211051) (lf 7584211051)) (lf 3539325))) (node (node (node (lf 614411) (lf 116555346771979) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 8412616117599299239990) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 114361557975060) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143619751945) (lf 954873077803057176) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128261) (lf 119854284357690) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832738461) (lf 1130507971080994852) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 8486484168583169130568) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720846534) (lf 1130534361910591562) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178841)) (node (node (lf 1062946280693907620) (lf 8265006130714777223212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 1008926170412744794) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 7969876220142187741192) (lf 958563) (lf 958563)) (lf 774704900767711243)))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 548875) (lf 548875)) (node (lf 4362477585) (lf 954857686116761644) (lf 4362477585) (lf 4362477585)) (node (lf 15034097864) (lf 1117015860944175200) (lf 15034097864) (lf 15034097864)) (node (lf 1126035161941164210) (lf 7969714092754625363980) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9961593097067841011718) (lf 7517061131) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12886466742) (lf 1008906379203444790) (lf 12886466742) (lf 12886466742)) (node (lf 123709622493385) (lf 1130488178931875862) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 123152416636952) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8486403099391829803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 1130512369530224682) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 8781505959779352690736) (lf 3522871) (lf 3522871))) (node (node (lf 15369281669) (lf 8265096193911231774748) (lf 15369281669) (lf 15369281669)) (node (lf 119860459299010) (lf 8486457149184428113996) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030211084363) (lf 936823494652624904) (lf 61030211084363) (lf 61030211084363)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 7114014727) (lf 1409392645) (lf 1409392645)) (node (lf 1507492) (lf 1035922479812231212) (lf 1507492) (lf 1507492)) (node (lf 102762974726248130400632900) (lf 138002266234954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 7453340366678639755276) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 900814488306286616) (lf 5570256915) (lf 5570256915)) (node (lf 141300197630113) (lf 1026926274868150330) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245066907) (lf 1130496975293464602) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7010555469509138186272) (lf 3326223) (lf 3326223))) (node (node (lf 120956816408716) (lf 7527046286976412385308) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503777987) (lf 8412697187890150195264) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 8781650082664010203198) (lf 3178821) (lf 3178821))) (node (node (lf 401445) (lf 9150593952646429409308) (lf 401445) (lf 401445)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7969714090555602108424) (lf 7584194661) (lf 7584194661)) (lf 3408249))) (node (node (node (lf 1677860873) (lf 918844280247222283) (lf 1677860873) (lf 1677860873)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577667223) (lf 1130514566271811592) (lf 16577667223) (lf 16577667223)) (node (lf 2056413) (lf 972862187813158932) (lf 2056413) (lf 2056413))) (node (node (lf 10256524826167014998022) (lf 119852807700504) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 112157702848570) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 855771897982861344) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 7010555471708161441828) (lf 3244315) (lf 3244315))) (node (node (lf 53328528744465) (lf 864776894657544220) (lf 53328528744465) (lf 53328528744465)) (node (lf 5973286981) (lf 1116998268758081600) (lf 5973286981) (lf 5973286981)) (node (lf 129757741859012) (lf 1130517868833275972) (lf 129757741859012) (lf 129757741859012)) (lf 3440973)) (node (node (lf 90673421238059478307651620) (lf 864785690750566444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 9150593983432754987092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 7969786148149640167432) (lf 7449960551) (lf 7449960551)) (lf 3441023))) (node (node (node (lf 80999653353768227677749252) (lf 1026940568519524363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584834534455803985946) (lf 7822338321638029361206) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865737) (lf 1130514566540247052) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 972881979022753812) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10330573015638421454868) (lf 109958679560216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 97926681115941660810297348) (lf 123152416636986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376087631) (lf 1130496976098770982) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013001) (lf 8486511190180933402696) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584145509) (lf 1130534362850115672) (lf 7584145509) (lf 7584145509)) (lf 3391835)) (node (node (lf 1450155) (lf 864785693971841068) (lf 1450155) (lf 1450155)) (node (lf 1712209) (lf 1026940569324912730) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 8191327221019652587528) (lf 974931) (lf 974931)) (lf 864776894657298443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953460909) (lf 8486484153190006341676) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 1117018059967381604) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 85765799510040) (lf 5435957261) (lf 5435957261)) (node (lf 1441187619047702560) (lf 9150611981338590085174) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1117015867454554312) (lf 1130500273559961622) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 8781415875692177211418) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 125351439925272) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890961569) (lf 1130525563669954602) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473723) (lf 891817192172601406) (lf 3473723) (lf 3473723))) (node (node (lf 6912663591) (lf 954848890426392604) (lf 6912663591) (lf 6912663591)) (node (lf 119860459299010) (lf 8265123241897275113548) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459)) (lf 3506539))) (node (node (node (lf 4630814725) (lf 136347495383051) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578662) (lf 1116987273641852972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237829) (lf 1130485978969063432) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200477912) (lf 8191264172823892541452) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 94565516541976) (lf 12013756563) (lf 12013756563)) (node (lf 1153027619828400288) (lf 1116998268757737530) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9224371956933029675162) (lf 1130511268944838682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 7453340377673756033056) (lf 3277077) (lf 3277077))) (node (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 9150566950839874437184) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789635) (lf 114361558278224) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7969930297422576746566) (lf 3342661) (lf 3342661))) (node (node (lf 58827831877675) (lf 1035913683316555804) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 112157703094348) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613)) (lf 3187075))) (node (node (node (lf 13422895236) (lf 109958276907019) (lf 13422895236) (lf 13422895236)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 14966907031) (lf 1130534357481406472) (lf 14966907031) (lf 14966907031)) (node (lf 140754267504860) (lf 891800691847462932) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12282159251) (lf 136347495383064) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 1026937269984591930) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 1130517866417356832) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 7969903257133114802212) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 1008892084880883740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852041) (lf 918844282663174216) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741613220) (lf 1130514570432561222) (lf 129757741613220) (lf 129757741613220)) (lf 3211601)) (node (node (lf 97318390292645) (lf 981879282807029804) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1035944469642133588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958118) (lf 891813890416492552) (lf 1958118) (lf 1958118)) (lf 94560952975371))) (node (node (node (lf 112710479093893) (lf 1117012562409111563) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094124061) (lf 8265096208204882935862) (lf 4094124061) (lf 4094124061)) (node (lf 53332287234073) (lf 1130534357749841932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 7969714098252183502870) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 1117004865827602456) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7969786166841337839658) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 1026930673317609544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584145481) (lf 5903588682303826657288) (lf 7584145481) (lf 7584145481)) (lf 3539291)) (node (node (lf 1400999) (lf 900814490588217388) (lf 1400999) (lf 1400999)) (node (lf 62127843418185) (lf 9150621008329054142554) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 792710503452540940) (lf 679987) (lf 679987)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 90117) (lf 1116978477548142603) (lf 90117) (lf 90117)) (node (lf 1958079) (lf 8265060173910305767468) (lf 1958079) (lf 1958079)) (node (lf 101553901283135817486237712) (lf 1026943867859796064) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 112161730035853) (lf 1035953265466703883) (lf 112161730035853) (lf 112161730035853)) (node (lf 35738356244535) (lf 8265123229802647207990) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987383320) (lf 137999849668628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 136347495776314) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 1130522264866586662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 7969903260431649685546) (lf 3506477) (lf 3506477))) (node (node (lf 6778363941) (lf 7822338307344378200092) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 925797) (lf 675614712372822024) (lf 925797) (lf 925797)) (lf 3342687))) (node (node (node (lf 1597587) (lf 100063074762763) (lf 1597587) (lf 1597587)) (node (lf 1466515) (lf 1008900881645305900) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 136347495825514) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1026906483658555416) (lf 5436088337) (lf 5436088337)) (node (lf 106115691389089) (lf 1116992771199942710) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765570287955625001034) (lf 1130517865746268182) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293453) (lf 6125057710773940551712) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736230924) (lf 1117019159478976536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 1130507971886301232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375425) (lf 936857586492899398) (lf 3375425) (lf 3375425))) (node (node (lf 3288653861) (lf 981870487788011548) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710789) (lf 8412724216084984234060) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355929156955920744490) (lf 7969669054559328321544) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 1008906378532044854) (lf 105015777091751) (lf 105015777091751)) (node (lf 120960776315076) (lf 1130496974085505032) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056411) (lf 747680004065902612) (lf 2056411) (lf 2056411))) (node (node (lf 83418980732527781374738436) (lf 954863182198259736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5570617411) (lf 109958276907066) (lf 5570617411) (lf 5570617411)) (node (lf 6510321755) (lf 1130525562596212762) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 7379517370382741323804) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130514569895690302) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 11544125602) (lf 819749694074175532) (lf 11544125602) (lf 11544125602)) (node (lf 121510062301381) (lf 981901274113589332) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307430383788) (lf 828753600028393480) (lf 130307430383788) (lf 130307430383788)) (lf 3441021))) (node (node (node (lf 106507) (lf 112157702848523) (lf 106507) (lf 106507)) (node (lf 34638710399003) (lf 7527172402059630149686) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004269683425430) (lf 1130491476795719692) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 210014640652382) (lf 855780690384781332) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619768329) (lf 105560230330392) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 1008926169741606970) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 1130496975964553252) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 855785095410728998) (lf 3178785) (lf 3178785))) (node (node (lf 123158188531868) (lf 7822284264148849655836) (lf 123158188531868) (lf 123158188531868)) (node (lf 110514274869385) (lf 954873079682203720) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 1130517869235929162) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1117009263874408532) (lf 7449747535) (lf 7449747535)) (node (lf 7583965233) (lf 7969849198544423469064) (lf 7583965233) (lf 7583965233)) (lf 126450682494987)))) (node (node (node (node (lf 155655) (lf 864785690750451723) (lf 155655) (lf 155655)) (node (lf 3288702993) (lf 8043735273822407524396) (lf 3288702993) (lf 3288702993)) (node (lf 123159329734856) (lf 9150621011627589025888) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 126450951569419) (lf 647185) (lf 647185)) (node (lf 4228341791) (lf 981884781841825846) (lf 4228341791) (lf 4228341791)) (node (lf 15101272265) (lf 138002265882644) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795))) (node (node (lf 14631010459) (lf 119854284357656) (lf 14631010459) (lf 14631010459)) (node (lf 125908377247941) (lf 8043681241621995257920) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944727638820388896) (lf 138001058709546) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408183) (lf 7453340386469849055280) (lf 3408183) (lf 3408183))) (node (node (lf 11611185285) (lf 918820093407363100) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 8043735291414593568844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991345) (lf 792708304429285384) (lf 991345) (lf 991345)) (lf 3490145))) (node (node (node (lf 872488965) (lf 112155286781963) (lf 872488965) (lf 872488965)) (node (lf 12349489316) (lf 1026915280557473836) (lf 12349489316) (lf 12349489316)) (node (lf 1744981) (lf 137999716098084) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 882806691430170636) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 1116978477548142616) (lf 1812111379) (lf 1812111379)) (node (lf 106115288670369) (lf 954868679756480570) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610379350171) (lf 1130491477735243802) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 7010510433512864399392) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 774704901707366428) (lf 87971467575436) (lf 87971467575436)) (node (lf 13490512067) (lf 954868681635692608) (lf 13490512067) (lf 13490512067)) (node (lf 9445746397716005126304) (lf 1130517867491098672) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506497) (lf 7674728344649111994430) (lf 3506497) (lf 3506497))) (node (node (lf 401447) (lf 8486511165991677591580) (lf 401447) (lf 401447)) (node (lf 100344237589254090412032012) (lf 9150593979034708475980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742821) (lf 6125039683181291503624) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 319495) (lf 105560230330379) (lf 319495) (lf 319495)) (node (lf 135802102669479) (lf 100063074795574) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054487) (lf 1130507969201946632) (lf 14967054487) (lf 14967054487)) (node (lf 1711431637323710524) (lf 972859988789870612) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 30238247673875) (lf 100063074762776) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624713411) (lf 981896874993221690) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 1130496975696117792) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 7010528450110397169700) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732825) (lf 8264961085922410414108) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 1035933474928508992) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497681061) (lf 1130534361105285182) (lf 130307497681061) (lf 130307497681061)) (lf 3244363)) (node (node (lf 24741897609229) (lf 8043600165833586163756) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8486511196778003169364) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 6494019600652427411464) (lf 62129856929871) (lf 62129856929871)) (lf 3359103))) (node (node (node (lf 1155085) (lf 116555749425163) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 8486403093894271664182) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332425) (lf 1130500272888872972) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 118759604551700) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 1008916274136809496) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042021381) (lf 1117012562409111610) (lf 55531042021381) (lf 55531042021381)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 936849888703545382) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013061) (lf 981894677043822664) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108016365720846502) (lf 1130522267685158992) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227993)) (node (node (lf 1062946280693907596) (lf 8412580083304722071596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 1008926170815397978) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 7674737322161552801800) (lf 958547) (lf 958547)) (lf 819740897712504843)))) (node (node (node (node (lf 286739) (lf 1035922479140667403) (lf 286739) (lf 286739)) (node (lf 7583834161) (lf 954857686519414828) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 1035953266137808996) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 7010501415318493364236) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 136347495776267) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 1008906379606097974) (lf 1581121) (lf 1581121)) (node (lf 136904298930389) (lf 1130491477466808342) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 6494019610548032061466) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 123152819290136) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 900825485704495168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345490641) (lf 1130514568553513002) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 7969885249331675054128) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 954875278302806092) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030211084331) (lf 972852292208459784) (lf 61030211084331) (lf 61030211084331)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 138003608412254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7969849200743446724620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1008900880973791256) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231119024) (lf 1035933474257109050) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 855785095008075808) (lf 3178773) (lf 3178773))) (node (node (lf 120957017759884) (lf 7822194192156302082076) (lf 120957017759884) (lf 120957017759884)) (node (lf 126457260597442) (lf 8486484164185122619456) (lf 126457260597442) (lf 126457260597442)) (node (lf 7181475939) (lf 104465953628222) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205))) (node (node (lf 303113) (lf 8486529180390187106332) (lf 303113) (lf 303113)) (node (lf 121510062301387) (lf 1035940071595622476) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 6125057697579801018376) (lf 7584194637) (lf 7584194637)) (lf 3424633))) (node (node (node (lf 4899151881) (lf 954873077803057159) (lf 4899151881) (lf 4899151881)) (node (lf 9076653869361651925142) (lf 7822284278442500816950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005383) (lf 1130517864806744072) (lf 14967005383) (lf 14967005383)) (node (lf 2105581) (lf 747685501624123412) (lf 2105581) (lf 2105581))) (node (node (lf 10256632912558071889926) (lf 125351036928024) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161600707) (lf 1117004865827602490) (lf 14161600707) (lf 14161600707)) (node (lf 6241820701) (lf 1130507970812559392) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 900805692213379100) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 1116998268758130752) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741858980) (lf 1130522266879852612) (lf 129757741858980) (lf 129757741858980)) (lf 3457357)) (node (node (lf 90673421184014633310388236) (lf 900814488306401324) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 1026937270387376212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833871) (lf 8781442887394336833544) (lf 61030076833871) (lf 61030076833871)) (lf 3473791))) (node (node (node (lf 81000833945388945089052676) (lf 1035947767908483083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584825526706189451290) (lf 8265060179407863906358) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48933972287513) (lf 1130517865075179532) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 6125039690877872898070) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421438472) (lf 1117002666804314136) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926681115943860034904068) (lf 123152819290170) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913153249393756454942) (lf 1130500274633703462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 7969849215037097885734) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211819716) (lf 1008916274808094792) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121016421) (lf 1130534363252768862) (lf 8121016421) (lf 8121016421)) (lf 3440987)) (node (node (lf 1450151) (lf 9150449846254446313516) (lf 1450151) (lf 1450151)) (node (lf 44535523156041) (lf 9150612001129799385178) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 8781623031379431981064) (lf 974899) (lf 974899)) (lf 954848888546885643)))) (node (node (node (node (lf 1204357) (lf 100059450884107) (lf 1204357) (lf 1204357)) (node (lf 12886352044) (lf 981879283881033772) (lf 12886352044) (lf 12886352044)) (node (lf 14698586323) (lf 1117018059967430756) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 7010528436916257636364) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 864776894657298456) (lf 2214731785) (lf 2214731785)) (node (lf 11806208975238779502624) (lf 1035927976967716918) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 125351842578456) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172895966150788) (lf 8043699256020504772672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890896033) (lf 1130534359763107882) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 936853188446388286) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912192639614982) (lf 9150539909450900865052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14631395522) (lf 8412697194487219961932) (lf 14631395522) (lf 14631395522)) (node (lf 58830516477995) (lf 6493929528659879837704) (lf 58830516477995) (lf 58830516477995)) (lf 3539307))) (node (node (node (lf 9463472261) (lf 900825483422728203) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 900819985864540214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217476) (lf 1130488177992351752) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754200477880) (lf 8781559983183671934988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 1116987273641295896) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 981894675969933370) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 1130512368456482842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 7969849211738563002400) (lf 3326229) (lf 3326229))) (node (node (lf 6375612447) (lf 774704905331245084) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 8412724209487914467392) (lf 4899528773) (lf 4899528773)) (node (lf 15369789603) (lf 138004682702958) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7969930299621600002122) (lf 3162439) (lf 3162439))) (node (node (lf 10994520700901422022666) (lf 1035913683719208988) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 1117004865827848268) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 7010501413119470108680) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 13422895236) (lf 981896874993221643) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 16577519767) (lf 137998104690700) (lf 16577519767) (lf 16577519767)) (node (lf 7986864223) (lf 972865486348091412) (lf 7986864223) (lf 7986864223))) (node (node (lf 12215050386) (lf 900825483422728216) (lf 12215050386) (lf 12215050386)) (node (lf 1613893) (lf 1035944469373550650) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1130522264463933472) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 85769020981276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416009) (lf 9150503904843137646664) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 97318390292621) (lf 1008900880973905964) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1035944470044786772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211053) (lf 936849886690279432) (lf 7584211053) (lf 7584211053)) (lf 100059182202891))) (node (node (node (lf 112711552966797) (lf 1035951066443415563) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575917) (lf 8412670160794827784246) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769369) (lf 137998775795732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 7969732112650693017622) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 1008922871206674456) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 126450951569466) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051105) (lf 1130511269750145062) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 936849888971980842) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 8486403079600620503068) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819656) (lf 1026930673720262728) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 925799) (lf 6051162634893771505672) (lf 925799) (lf 925799)) (lf 3162463)) (node (node (lf 1564843) (lf 900814490990870572) (lf 1564843) (lf 1564843)) (node (lf 62128917192781) (lf 119854284488794) (lf 62128917192781) (lf 62128917192781)) (node (lf 13651122103079349665842) (lf 855760899175251980) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 155653) (lf 819749693805658123) (lf 155653) (lf 155653)) (node (lf 1071961176731369638) (lf 918828889097732140) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553901350691461298454544) (lf 9150612004428334268512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 918828892453707908) (lf 125351439925259) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592315) (lf 8412697182392592056374) (lf 4362592315) (lf 4362592315)) (node (lf 15101272277) (lf 138000118136852) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1008926169741606936) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377215173) (lf 136347495825466) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 1130525563401519142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 7969930282029413957674) (lf 3522861) (lf 3522861))) (node (node (lf 11611185315) (lf 8043699236229295472668) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 109958679838792) (lf 58829979607107) (lf 58829979607107)) (node (lf 991333) (lf 720650709317615624) (lf 991333) (lf 991333)) (lf 3375457))) (node (node (node (lf 1597603) (lf 1116992771199516683) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 1008900882047959084) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 137997837049864) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 7969786150348663422988) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1035913683047514136) (lf 5436219409) (lf 5436219409)) (node (lf 141300197744825) (lf 1116992771199991862) (lf 141300197744825) (lf 141300197744825)) (node (lf 12765570287955625000986) (lf 1130522263792844822) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326221) (lf 6493992592248802672672) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 7517061144) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736542807803314182) (lf 8265096213702441074752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445746397716005191888) (lf 1130511270421233712) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 1071965575314260038) (lf 3408193) (lf 3408193))) (node (node (lf 2617548809) (lf 981870488190664732) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 8486511192379956658252) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164155175485482) (lf 8191029983444245594120) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 1008911876090232843) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 1026920777309962294) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 1130500272620437512) (lf 14564352199) (lf 14564352199)) (node (lf 958557) (lf 792716001010696212) (lf 958557) (lf 958557))) (node (node (lf 10182981044251920580612) (lf 981884780365135896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5570650179) (lf 109958679560250) (lf 5570650179) (lf 5570650179)) (node (lf 6241869909) (lf 1130534358689366042) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 7010510435711887654948) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 5973286983) (lf 1026926275673751616) (lf 5973286983) (lf 5973286983)) (node (lf 7315693637) (lf 1130517868430622782) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 981901274516242516) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7010510420318724866056) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 221195) (lf 1117004865827602443) (lf 221195) (lf 221195)) (node (lf 33539064422427) (lf 7822320307239519846454) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568620961942) (lf 1130493675819008012) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 210014640652350) (lf 972874282441244692) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48930482233367) (lf 105560632983576) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 1035947767908483130) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1130500274499485732) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 882806693175001126) (lf 3211553) (lf 3211553))) (node (node (lf 15033958561) (lf 8043645193033766928412) (lf 15033958561) (lf 15033958561)) (node (lf 119311039013063) (lf 9150539933640156676168) (lf 119311039013063) (lf 119311039013063)) (node (lf 127008828350631) (lf 1130522267282505802) (lf 127008828350631) (lf 127008828350631)) (lf 3424597)) (node (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510795824) (lf 7305793433487435923464) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 7516389387)))) (node (node (node (node (lf 548871) (lf 954857684640038923) (lf 548871) (lf 548871)) (node (lf 7583703085) (lf 8265096202707324796972) (lf 7583703085) (lf 7583703085)) (node (lf 14027423944) (lf 123152819372128) (lf 14027423944) (lf 14027423944)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 126451354222603) (lf 253963) (lf 253963)) (node (lf 11732417495893935570974) (lf 9150566945342316298294) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711950553) (lf 138003608223764) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567))) (node (node (lf 119857237680274) (lf 1026943867054456856) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747289221) (lf 8265042170506912530496) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025212113) (lf 1130507971483648042) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 7674701315354766327856) (lf 3424567) (lf 3424567))) (node (node (lf 15369347237) (lf 9150503880653881835548) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8265096220299510841420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925769) (lf 101164196724744) (lf 925769) (lf 925769)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 119852807700491) (lf 1409359877) (lf 1409359877)) (node (lf 1507506) (lf 9150611975841031946284) (lf 1507506) (lf 1507506)) (node (lf 46734814781461) (lf 138000118751274) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 909828289194442764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 819749693805658136) (lf 1812127763) (lf 1812127763)) (node (lf 141300197695665) (lf 981890277923356730) (lf 141300197695665) (lf 141300197695665)) (node (lf 121510733373595) (lf 1130493676758532122) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 8191120068630932701216) (lf 3260687) (lf 3260687))) (node (node (lf 120957017759898) (lf 7084324429206577840156) (lf 120957017759898) (lf 120957017759898)) (node (lf 127007083520195) (lf 9150539929242110165056) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397715736690848) (lf 1130522265537675312) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522881) (lf 7969876249829001691198) (lf 3522881) (lf 3522881))) (node (node (lf 319497) (lf 1008892085552283676) (lf 319497) (lf 319497)) (node (lf 100344827939109294114947084) (lf 1026932872340865100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 6493974564656153624584) (lf 7315742797) (lf 7315742797)) (lf 3252619))) (node (node (node (lf 581639) (lf 105560632983563) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 1116992771199549494) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577667271) (lf 1130511267736879112) (lf 16577667271) (lf 16577667271)) (node (lf 2105595) (lf 855768595756695572) (lf 2105595) (lf 2105595))) (node (node (lf 30238650343447) (lf 105557411708952) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161584323) (lf 1008918473160097850) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 792721503199559712) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777241) (lf 819740901605031964) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 9150620994035402981440) (lf 5436416069) (lf 5436416069)) (node (lf 125909316706469) (lf 1130512371275055172) (lf 125909316706469) (lf 125909316706469)) (lf 3260747)) (node (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1008922871877861460) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 828759097586614280) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 24740152582149) (lf 1117009263874179083) (lf 24740152582149) (lf 24740152582149)) (node (lf 11584834534455804051498) (lf 900819988549009462) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769429) (lf 1130507969470382092) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 882809985133166612) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 1035937872303685656) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 1026943867054456890) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338139) (lf 1130514568150859812) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 972878685722574886) (lf 3227943) (lf 3227943))) (node (node (lf 3422904355) (lf 864776897476165660) (lf 3422904355) (lf 3422904355)) (node (lf 114912455598217) (lf 981894677446475848) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108012517094375590) (lf 1130525566220091472) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277145)) (node (node (lf 1062944631225090188) (lf 8486367059599694495788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (node (lf 958515) (lf 7969885227341442498568) (lf 958515) (lf 958515)) (lf 85765799510027)))) (node (node (node (node (lf 548883) (lf 94565516541963) (lf 548883) (lf 548883)) (node (lf 62126769446929) (lf 9150539918246993887276) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7969732107153134878732) (lf 958565) (lf 958565))) (node (node (lf 2214731789) (lf 136347495825419) (lf 2214731789) (lf 2214731789)) (node (lf 35738356162593) (lf 9150593966940080570422) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762026697) (lf 1130494776001740822) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 7010528444612839030810) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1117015860944044056) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 900825486107148352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025113761) (lf 1130517867088445482) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 7969903263730184568880) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 8486457122796149047324) (lf 1368103) (lf 1368103)) (node (lf 13691871426) (lf 954875278705459276) (lf 13691871426) (lf 13691871426)) (node (lf 59930564976683) (lf 5903633718300100444168) (lf 59930564976683) (lf 59930564976683)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 7516667911) (lf 2483200005) (lf 2483200005)) (node (lf 34638307581975) (lf 94565517049900) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956299961) (lf 7969876222341210996748) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 1026915279751708696) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119008) (lf 105560230330426) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 120410684874907) (lf 138001058578458) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 981890278997311552) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7969903274725300846660) (lf 3227973) (lf 3227973))) (node (node (lf 401417) (lf 1026906484464451612) (lf 401417) (lf 401417)) (node (lf 130306155323595) (lf 1035940071998275660) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194605) (lf 6272631650169745866760) (lf 7584194605) (lf 7584194605)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 1008916274136809483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076626847213796245654) (lf 8043645207327418089526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161600663) (lf 1130522262853320712) (lf 14161600663) (lf 14161600663)) (node (lf 2105565) (lf 792721498568917012) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856673923078) (lf 7114014744) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235342531) (lf 981901273039798330) (lf 15235342531) (lf 15235342531)) (node (lf 6241755165) (lf 1130512368859136032) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 8781442902787499622436) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 918820090991296540) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899512329) (lf 8265060189303468556360) (lf 4899512329) (lf 4899512329)) (node (lf 125909249589412) (lf 1130525565414785092) (lf 125909249589412) (lf 125909249589412)) (lf 3490125)) (node (node (lf 90673421238059478307651596) (lf 918828887084318764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1026937270790029396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 855785093397463048) (lf 7449960527) (lf 7449960527)) (lf 3506559))) (node (node (node (lf 81000834017446539126980612) (lf 119853881704459) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575931) (lf 918834387058524214) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865689) (lf 1130522263121756172) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 6493974572352735019030) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1008918473160097816) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 1117015860944044090) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321435) (lf 101166210785318) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 7969930299079227113608) (lf 1008916275210747976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 843877) (lf 630578715964833800) (lf 843877) (lf 843877)) (lf 3473755)) (node (node (lf 1564849) (lf 8265042159511796252716) (lf 1564849) (lf 1564849)) (node (lf 53331750412365) (lf 1035947768177016922) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 738667307118788620) (lf 811091) (lf 811091)) (lf 981870486713761803)))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 981879284283686956) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 126451354255462) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 900805692213133336) (lf 3288473609) (lf 3288473609)) (node (lf 1441187619047604256) (lf 1035927977370370102) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 51133398212635) (lf 1130507970141470742) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 7010555466210603302938) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280084) (lf 1117018059967332376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167501956) (lf 8265060184905422045248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345441489) (lf 101166881873968) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 972881985465417790) (lf 3522875) (lf 3522875))) (node (node (lf 127005875298467) (lf 8265123215508996046876) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 981896876067078220) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535475786) (lf 828744803935240200) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 918839882200645643) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 918834384642457654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960776315090) (lf 1130491476527284232) (lf 120960776315090) (lf 120960776315090)) (node (lf 1153058410315055288) (lf 7969930265536739541004) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 945853788618670227) (lf 100059450884120) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4765294659) (lf 1008916274136809530) (lf 4765294659) (lf 4765294659)) (node (lf 9224362949183415074970) (lf 1130514567479771162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 8191210140623480274976) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 10994736873683535806474) (lf 9150620974244193681436) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 1117004865827897420) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7969732104954111623176) (lf 15906676941) (lf 15906676941)) (lf 3375485))) (node (node (node (lf 13422895236) (lf 1008918473160097803) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621060294) (lf 1130485979237498892) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7986864191) (lf 855774093314916372) (lf 7986864191) (lf 7986864191))) (node (node (lf 18143619768341) (lf 981890277923356696) (lf 18143619768341) (lf 18143619768341)) (node (lf 42336097181763) (lf 116555346772026) (lf 42336097181763) (lf 42336097181763)) (node (lf 14832853149) (lf 1130525562998865952) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 828759099599880230) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454621) (lf 85769423634460) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286921) (lf 8265096218100487585864) (lf 5973286921) (lf 5973286921)) (node (lf 7449927751) (lf 1130522267014070342) (lf 7449927751) (lf 7449927751)) (lf 3293521)) (node (node (lf 95119232770189) (lf 94565114003500) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 7584211025) (lf 972878683709308936) (lf 7584211025) (lf 7584211025)) (lf 3892510731))) (node (node (node (lf 94568470126724) (lf 123152416636939) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362575901) (lf 954863183674900534) (lf 4362575901) (lf 4362575901)) (node (lf 66526426767385) (lf 137999044263956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 1026937269984591896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 126451354222650) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 1130512369261789222) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 1071957877793341482) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 900805694495195164) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 9150611991234194735176) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 991335) (lf 6124949611188743929864) (lf 991335) (lf 991335)) (lf 3211615)) (node (node (lf 1958059) (lf 9150485875051465343020) (lf 1958059) (lf 1958059)) (node (lf 62128917192777) (lf 1117012562409242714) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 891789696731086860) (lf 2056439) (lf 2056439)) (lf 85769020735495))))) (node (node (node (node (node (lf 286725) (lf 94561892663303) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 918828889500385324) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1035951066711900256) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 7969687071156861091852) (lf 2056403) (lf 2056403))) (node (node (lf 139275) (lf 125351842578443) (lf 139275) (lf 139275)) (node (lf 4362592311) (lf 8486484158687564480566) (lf 4362592311) (lf 4362592311)) (node (lf 14564368585) (lf 138000520839188) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 10470252690) (lf 1026940568519524376) (lf 10470252690) (lf 10470252690)) (node (lf 117111478853765) (lf 7527172407557188288576) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517664) (lf 1130534359494672422) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 855785096081817648) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565667) (lf 8265060165114212745244) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1117002666804592712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827465) (lf 738665108095533064) (lf 827465) (lf 827465)) (lf 3408225))) (node (node (node (lf 106663500726404) (lf 105557411708935) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 137998105485324) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 8781442889593360089100) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 85769020735512) (lf 1204243) (lf 1204243)) (node (lf 106115691323553) (lf 900825483422728250) (lf 106115691323553) (lf 106115691323553)) (node (lf 12765570287955624935450) (lf 1130525562327777302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162383) (lf 6494001599448057430048) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 136347495776280) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106405347334) (lf 8412670166292385923136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8302034753247350751392) (lf 1130512369932877872) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 936859785516154954) (lf 3440961) (lf 3440961))) (node (node (lf 319525) (lf 9150566931048665137180) (lf 319525) (lf 319525)) (node (lf 44535388872717) (lf 1008918473831350348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 5903651732698609958920) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 73735) (lf 1026926274868150283) (lf 73735) (lf 73735)) (node (lf 135802505339063) (lf 1035927976698921014) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967054535) (lf 138001058430984) (lf 14967054535) (lf 14967054535)) (node (lf 893021) (lf 101165136265236) (lf 893021) (lf 893021))) (node (node (lf 10182981046450943836164) (lf 1035927976698888216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6644392003) (lf 1117002666804314170) (lf 6644392003) (lf 6644392003)) (node (lf 6241869901) (lf 1130493677161185312) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 9150611986836148224064) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1130522266477199422) (lf 6778560549) (lf 6778560549)) (lf 3162443)) (node (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 9150566961834990714964) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7969741112153366380552) (lf 62129856929895) (lf 62129856929895)) (lf 3506557))) (node (node (node (lf 352267) (lf 1035944469373550603) (lf 352267) (lf 352267)) (node (lf 34638576115739) (lf 8265042165009354391606) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568218308758) (lf 1130494775330652172) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 210014640521278) (lf 104465953177620) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346057) (lf 1116998268757737496) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 119853881704506) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 138001058660388) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 891813892429758502) (lf 3244321) (lf 3244321))) (node (node (lf 123158188531868) (lf 8265006121918684200988) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455614601) (lf 8412697192288196706376) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805189808295) (lf 1130525565817438282) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 792728653582860428) (lf 8043645201829859950636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 7674728314962298044424) (lf 974965) (lf 974965)) (lf 136347495104523)))) (node (node (node (node (lf 155659) (lf 981879282806915083) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 8412670155297269645356) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034097868) (lf 1117015860944126048) (lf 15034097868) (lf 15034097868)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1117019159478976523) (lf 647199) (lf 647199)) (node (lf 12953575607) (lf 8412724203990356328502) (lf 12953575607) (lf 12953575607)) (node (lf 16711885001) (lf 138004682096660) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7969714100451206758426) (lf 3383707) (lf 3383707))) (node (node (lf 14631002258) (lf 1035951066443415576) (lf 14631002258) (lf 14631002258)) (node (lf 125907840311429) (lf 8412616123096857378880) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 1130511270018580522) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506487) (lf 7969849220534656024624) (lf 3506487) (lf 3506487))) (node (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8412670172889455689804) (lf 120410282221763) (lf 120410282221763)) (node (lf 991305) (lf 855758700151996424) (lf 991305) (lf 991305)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 126450682773515) (lf 4630585349) (lf 4630585349)) (node (lf 1458340) (lf 1035922479409578028) (lf 1458340) (lf 1458340)) (node (lf 48933972254741) (lf 138001460928574) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 936849886958714892) (lf 2023607) (lf 2023607))) (node (node (lf 3422773267) (lf 864785690750451736) (lf 3422773267) (lf 3422773267)) (node (lf 141300197695649) (lf 1008911876090232890) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245066955) (lf 1130494776270176282) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 828759099197227040) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084556) (lf 7379472334386467536924) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503794375) (lf 8265123235300205346880) (lf 15503794375) (lf 15503794375)) (node (lf 9445746396616225063072) (lf 1130525564072607792) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3547567) (lf 8781623061066245931070) (lf 3547567) (lf 3547567))) (node (node (lf 3288637449) (lf 1008892085954936860) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 1026932872743518284) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 7010483398720960593928) (lf 7315742765) (lf 7315742765)) (lf 3375481))) (node (node (node (lf 1122313) (lf 1116998268757737483) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 7379562420672666271798) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564253847) (lf 1130512367248523272) (lf 14564253847) (lf 14564253847)) (node (lf 2056429) (lf 891797393312530452) (lf 2056429) (lf 2056429))) (node (node (lf 84022336846697872777953286) (lf 109955995090968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 1035940071326974010) (lf 15235326147) (lf 15235326147)) (node (lf 6510321693) (lf 1130500274231050272) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 9150404801462079504412) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 105560633327680) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497435301) (lf 1130514570298343492) (lf 130307497435301) (lf 130307497435301)) (lf 3375437)) (node (node (lf 90671650296583557193433100) (lf 819749697698054188) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 1008922872280514644) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 7010555456314998652936) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 1008926169741606923) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455804051482) (lf 9150485880549023481910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287332377) (lf 1130512367516958732) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 909831583300042772) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233353) (lf 109958276907032) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681079912863791333380) (lf 1035951066443415610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1130534359360454692) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711))) (node (node (lf 6644129827) (lf 864776897878818844) (lf 6644129827) (lf 6644129827)) (node (lf 119310502109321) (lf 8412724213885960978504) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870067985174806694) (lf 1130534362313244752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 1062946280693858444) (lf 864785693569187884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947)) (lf 864776894657298439)))) (node (node (node (node (lf 548899) (lf 1116987273641295883) (lf 548899) (lf 548899)) (node (lf 11216124835161333661712) (lf 8265123224305089069100) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933395) (lf 125351842627684) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 6494001588452941152268) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 774704900767711256) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047702576) (lf 1026920778115612726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904298930377) (lf 1130496975025029142) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 7674611231267590848538) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1035953265466703896) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 9150485886046581620800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 1130522265135022122) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 882809992917844030) (lf 3440955) (lf 3440955))) (node (node (lf 3691307043) (lf 954848890023739420) (lf 3691307043) (lf 3691307043)) (node (lf 14631403723) (lf 9150539935839179931724) (lf 14631403723) (lf 14631403723)) (node (lf 61030076801099) (lf 6051207670890045292552) (lf 61030076801099) (lf 61030076801099)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 7516667915) (lf 4630683653) (lf 4630683653)) (node (lf 11437260579116744491030) (lf 1116987273641803820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400518164) (lf 137997836255240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956054201) (lf 7969903243938975268876) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 94565113888792) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231053472) (lf 105560632983610) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9224371956933029675210) (lf 1130507970409906202) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 7231979448788838760480) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 8264916049926136627228) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 981890279399964736) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 7969930296323065118788) (lf 3260741) (lf 3260741))) (node (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9150621000632472748108) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 6493992579054663139336) (lf 7315693645) (lf 7315693645)) (lf 3506553))) (node (node (node (lf 1122436) (lf 1035937872303685643) (lf 1122436) (lf 1122436)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 1130525561388253192) (lf 16577716423) (lf 16577716423)) (node (lf 1941725) (lf 855771894291628052) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 7516667928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 1008922871206674490) (lf 14161633475) (lf 14161633475)) (node (lf 15101305051) (lf 1130514567882424352) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 855785095276511268) (lf 3375389) (lf 3375389))) (node (node (lf 87046200935750735069642768) (lf 981870486714007580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973352521) (lf 8486421118188385828936) (lf 5973352521) (lf 5973352521)) (node (lf 1062975421309026468) (lf 1130534361507938372) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178833)) (node (node (lf 90673421238059478307602444) (lf 954857684640153644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 9150611997831264501844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995278) (lf 882806691161735176) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539327))) (node (node (node (lf 95118293049477) (lf 119854284357643) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094124077) (lf 8043735279319965663286) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 1130525561656688652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7010483406417541988374) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 112157702848536) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111478853827) (lf 125351842578490) (lf 117111478853827) (lf 117111478853827)) (node (lf 15034212570) (lf 138001058676774) (lf 15034212570) (lf 15034212570)) (node (lf 3244331) (lf 7010555475006696325162) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121098343) (lf 5682227753418909384712) (lf 8121098343) (lf 8121098343)) (lf 3490139)) (node (node (lf 1958065) (lf 8486403088396713525292) (lf 1958065) (lf 1958065)) (node (lf 53331750395977) (lf 1035947768579670106) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 747674506507747340) (lf 811059) (lf 811059)) (lf 1008892084880637963)))) (node (node (node (node (lf 1597573) (lf 981884780365135883) (lf 1597573) (lf 1597573)) (node (lf 1499315) (lf 9150566939844758159404) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 1117019159479009382) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 7969759128750899150860) (lf 974951) (lf 974951))) (node (node (lf 5435957257) (lf 981870486713761816) (lf 5435957257) (lf 5435957257)) (node (lf 1441187618913386528) (lf 9150620988537844842550) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 52232909840411) (lf 1130512368188047382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 936849887898239002) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 126450951569432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 918839884616663104) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 138001058758704) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 909834889216999492) (lf 3211583) (lf 3211583))) (node (node (lf 15503646887) (lf 8412697168098940895260) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 981896876469731404) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475754) (lf 7010438362724686807048) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 954868679756480523) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503480342) (lf 954863182198292534) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118761551708356) (lf 1130493675550572552) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905708208312) (lf 720658405899026452) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46731190542357) (lf 864791188308672536) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 1026930672914726970) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956382669815962) (lf 1130517866014703642) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 8781505950983259668512) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 819740897981153308) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 1008911876761583680) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 10994736881380184383498) (lf 1116978477548781596) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 121509793849485) (lf 8265123246295321624660) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 8781388844198808289288) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 1638537) (lf 1035940071326973963) (lf 1638537) (lf 1638537)) (node (lf 16711688377) (lf 864791191529979958) (lf 16711688377) (lf 16711688377)) (node (lf 999917878626533526) (lf 1130488178260787212) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7986733119) (lf 792724797103849492) (lf 7986733119) (lf 7986733119))) (node (node (lf 13745439023113) (lf 1026926274868150296) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128323) (lf 116555749425210) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305045) (lf 1130534359092019232) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 7010555472807673069606) (lf 3490077) (lf 3490077))) (node (node (lf 12886220956) (lf 1116978477548388380) (lf 12886220956) (lf 12886220956)) (node (lf 114912455614661) (lf 8412670170690432434248) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1130525565549002822) (lf 7449927719) (lf 7449927719)) (lf 3342673)) (node (node (lf 130303739125901) (lf 94565516656684) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 116555749605460) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 7231979435594699227144) (lf 7584210993) (lf 7584210993)) (lf 105557411430411))) (node (node (node (lf 112160656171140) (lf 123152819290123) (lf 112160656171140) (lf 112160656171140)) (node (lf 4094009373) (lf 954863184077553718) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210304249880) (lf 137999446966292) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 7010555464011580047382) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1035944469373550616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1117019159478976570) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 1130514568285077542) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 7453340383171314171946) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 900805694897848348) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1035937872572366920) (lf 1663051) (lf 1663051)) (node (lf 843849) (lf 6272523563778688778248) (lf 843849) (lf 843849)) (lf 3277151)) (node (node (lf 1564839) (lf 7822338316140471222316) (lf 1564839) (lf 1564839)) (node (lf 53331750363153) (lf 1117012562409291866) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 972854491231715340) (lf 2023651) (lf 2023651)) (lf 85769020735499))))))
set_option maxRecDepth 524288 in
private def p30747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428e08c811518f9428663f8cab022e318a84fc203213d41de83b8c91026a324a84fc207212d338e04886790de91bce3dc86f298cb338c6328c68a13b0fb41f483e320fa414c6388d6321370d9c84cc03b00b5425e0d5867ca12b190c6898f971a21424e321839720fa0e740158072a11f05ac2b1819aa10f037c067507f813a025c61a4ff3834606a461f4ce3839a07246714675848a3fcc148829303f619d4050809720f23ff463146759fea40dc33a80db0036015c0d48c42a0471b9c34ac7ad0d2919d633a8ff501b6006c02b81a9187519d67fa86510c86036c00d802300ae0e6c09690230cea1b8c847907f035230da83fd08720fd423e0d48c3ca10f190c08980e901d6314462a859908963ddc4d1507f835230f40898154a047012c353809107d20fb40d487fd8c8631447cb8c4e8cfb40140ff908720fe19f41228ff305220a4c0fd8cf101b63fd46578cc9026a422c328864300460e6c641812d19fe044c2cc87fd1346024424f86a71a0a19d427b86e309f2056233ec1ff20fe421c8028643192a19f409b813d028a33246578d051fca40ac7ba81fb0046408c6338d0119e20e6c0e485e119fe166451a507f80ce07ec678467d83fe325483f8049200a422c04886ab0cfa1b048478cc905460a441198682a11f423c848c0dd1905423e83f908d80920342845c64307d20fb4844ccff1f2e33f2341c0490d05421e04e809718823ff4633507f814e02b483f5085814a0242841c7cd0e25420628f8164a0ff3f94657507d8c863e5c1cb8c6f076e356a83dc55d183941e6050809d187941de09b813d195531960e38c64a0eb33fc2b18d58a0e71eec34e50718c8602840528cc91eea34027afc5fb0c963d7c3d4506f8cce41b63258f5f0f9541ae6ad84591ad941a6637845918ed419e020807ca0cb0d9c82c50638f761bd2830c15d0571417e09a8115012201cc35387b90d35417601d807ca0b7172457d505980b2415e3289055807604c2829c3e907da3562342c74501221a1435850518cfa413e3558090a09b1eb439f504b8096013467e50499a4e410e2b19042a08f190c7ff50458c9a18242fe825505720a42821c2c1065140fe119903f052141068158ccea07f0a8c68f503d8c860fa41f6903b9a523e5c69350399f2e357a10bc21707c6314a640c057007a3202383c7ad0d811a0e04886ab0cfa1b0406b4217a06a314c04885e10d5e085c3418706a06f01940338cb0a06b029404e8c52a06718241165031996604f464c502f8f721af280ac04920293fb60488fed0d2140b63ce86d2a057049480c5029835234c2813c1f5204540963dd86cea047193c0fd81ea9efb0e743218f97077a0edc6b08d571ade01341ef82bd066e407c6b984f709f23df2810c7b90e75407e1ef804d02820244355867d0e9b1cfc19046818d9e19e63dd86a8801b03fc36786d30cf21a04354874d012200341c3501d8dc6055a80dc0911fda1b8a80cc6430215405e0fa82b8a02b02b4809c09120231aac807c67d0d820342806c1a91a0d402e0aa80c120131b94803c7bb0d6940160ff81f52007341c69881a9034631646779001807a015a7ffc3b7072d3ff601d80569ff71f3c7fcc7c10f293fde12280da9feb190c7f74ff3848a3fc615182909fdf02cc0874fed8f721a9a7f5c64307d60f9c3d2cd611f2e35a2344c6890f493fa601f8f729fcf1944303830508753f96321810e8e230c04272843a8d1b1a34388417b82f205ec3084fe3892a18e27f0c4330ece18cc345c68b0f6d3f7e267814d0a0d3f7639182989fb703e408e4fd98c36199a7d6cfad0e253eee10f822c8a13192c2848fbb0f7d3ed610f8fb49faf18a4336825d0c793f563c5868b0e560a627e9c15311691a3e34787229fa31c8c7e7c68f0f963f227e6c21314553f2e20c848908793f2631086669f8f10647e2c4e708793f0e3918fc18f9a1c227dfc5051f7b1d8c7ddc7c10f0d3ee630986329f6f136c32c4fb584b608b23b2c7b50ec91dbe3b787cd0dad3ece05c86108d971a2c3654fb18eee1e3438d4faf8f9a1dba7d6c7cd0f5d3eae0ae852e8d0f1a1c386823a9f53008401185409f4f13942de830b07a13e9633586389f4714147d0c7b30f6a1e227cfc5510cae10ea7cec621050e08e27cdc01b00460c527ccc2d107253e5e168839a9f2b15f457e4ded9f2a37bc1a08dec9f2b0d5c1a28dea80030024002800107be0cfc19080d11f271d047c8c79d0d853e3e0ba81770c21117e315833308bd3e3631386389f170dc402c4f8989c20f5a7c3c5ff0c161182320c66d0c813e16312863e9f070dbc02c477b8f721dea7c0c4e107b53dfe2e086589efb0c842008f7b8e763de63dc875688cb1194300845e8a47148c28d86588a27144c28686589eef314424f8c569ee30b2c7b84f758a2a13da7b9c36d00b13dc61d883929edf0d9c2084f6d884610943078f6904553dae32582970f7e1f043924f69832206240134f678c3a11ec3194f6589d219627b1c4c7070216b47b0c4a30c961dbc7afc7cd0f793d762d683810b413d6e0e88f598c961c043d387c49eaf17047aac4e10cb13d4e307822c9ea3130c2524f4f8cca3d363d78f4b8f9a1f2a7a4c6130c3a18ca7a3cf4704ea09f44ae4f4792de09e455b4f45883a107c0134f43843a0a0c7a0c27504d93cfe10785b503a13cf61fc83fd1755) (ReplayFast.packedGroup 6 0x2b4067471584d206ea345c067037518ce11e87130c661a2c48447098f960242345cff50c1217f4327902b204e095c0fc81f303d518ce86f87131fea08f432186090c0a193c85d90a9032618cc4848149045a1c2412d892716a22c0c5fe8a3700a62c4c13d90c1050a2e1c39287c10e2a1d8c13785ed0bf2154416d830517c21314218463392121c4c30d8ff5047a1824302864f029208b438485510d161c9c3da87b30c6606d40d681f5048633ca345c68b13dd18ce30485fd04ae186c30986330afa2c4c0cf891e962703b40738c7a8d170b6c309864318b6014c8608b3516260c145948475082a1314319868b0861430613d8209053d42ee321801b021d316e46a8c5b11c609dc14c49ef93ba42ec4f78275053142e613a8285052d425e327909183de406e0f881ec921308f4384890899b71f3c63fc7c10e2924263898c7d18b623544718275121206d414b49098c86242446a87131fea194432687250e4e1cb43e087b50e5e1c543d987d704de17b42f9866709d6432c2768927122218cc234852898fb3fd463e8ff51926037c63f4c7d81d2038c63d47138e2631f265ac75f0e421a92351c6fb0f021a8a648c1e120cd1c4e65a8cdb195a434c66d8cad0e2608f464888d511c60a1465b82431fc306b46574fd9a1921c9a648c65101be03a46488cab049232bc0d48cb302be04c40f0821a99b718240c0822e98b7235414288e29193415c02b4713847a1c263048259045908f638988c918b631f411e8709198203a461d4c5b8e2623240a4823d0ca2190c66d810b026601ac7ec87091982316c61b4fd98e2608f44648cdb01ba1c2266dcff518f63f9400d870900ae435a646c64b0f621f043df48c9919208f41448712919323243218a890e2642cc85c8cdb18fa042c0ae8a9109da13dc6464cdb8e2608f43848cdb216642e406f90c305563f640da8cb29fb3190c5448ff50216057454884ed09ee329a66dccc10e26190c54490b3217230ec085815d152213b427b8c569983182402b803d045d23263288643195631fc7fa8c93119230f4614c057003600ec099810c9193037c46448b7a03605623e5c79d0d591ebe3d78c9301de30e23d7c0e701ca30f23b8cca519b6038c62a47098512232211ec8b7047a324438990b3217219443038c7d0e12330c3b88af1089610f46608add08de23523b8c7af0ee22b723d7c6510f9604b43d747cb82ba1ebe3d788d48e1308f463e864315ce1c4c85990b9050219842768cc515e21c2446a877102ba2b743d7c0bf12b51dc6328860721791c2632681f7056d08f6321810b116e3fd46148a490c42190c5738713216642e414086510c9a181c7ec843d08d2122458187cb0c6632543d887af0f821f340f987710e120adc11e815d0bf22bc42768f508f9712245818469185218840ca819915f618cc3d787cd0f9612143218ae70c0a17f457884ed194e198c22385c50add3f667fa8add116e430c3218ae7098a10546148a490c421c4c85990b904be23545818475194a18cc3d887c10ee212942768af10916163c5614a5d865e119a45bc713149208d485990b90502193446a88b714ba0ada7d0c613082a11d42628fe08d171a2c3b34a5d83e6424466448b7949223543218ae70e2642cc85c8609029222dc085815d045a2bc412f84ed09862c0c309847b1ece3e8428348b78e26292411a90b3217232d465782ab04024302389d0330e26182411788b7218e322486688d4916f182411787130522235486c90d48e27194432190cf0e2629747ec903305460a8445b8ff51fca042c00d8203026601ac4648057218922de52e82a1040622da7ecd0c70e26437c64490cd11911c4e86790df0e260a448638c89219a238a389c713206522de84b8cb28e27437c321825f21c2431c65b8c89219a249c3898d23021e006c02b81b518951c4e8638c89219a032410e85fd0c0e0aac45b826f0e261c743e6872f0f5e1f5c7a48fd908d213ac23048b78ca209dc13c88b7114e078409950e1a1be188430285fd05460a8487090d903fe080c33e81990ad6247a33ec67d19e5438610e865121aa04b465988a704f2317c137804100ae1c5c61d87b503521c3411c50df8c1208ba86ec7cf21b71f043b850cda19a037c01e8c4aa1b33fd4328864305460a847f2810b003604cc101805700d643168628c5b212e3112862cc93218a435e0748c38a1ab32dc63e82a3195603a4869d001187543461098296a19f09d4867821d04de1c7439787d705260a4469a90c7019209847e490cb04ea087413787130f9a1c8c863829901ba3222865c4eb0c8617f4303890909da432c48850cf85260a4465b90c70c862324087801b1912433606f80571895432e24684609fbb429c38987cd1fb943263da87b2a18f32dc7fa8c9ca18b31ec7fa8c7ca187326c7fa8cb4a16b1f043b150b3852642d485950c1998a32cc321866119863dd465f90bf8bc22c0285ec485087942ee4ee828513dd42e685a8ab4a16f33143308cc2a16b0a241428a5c8d1f0a5c3478712a1670a1c52450b182ba0ada857c55b0bb142b66a183e91a9542ae0e190a980423f92853c21d051209ba62dc0e301be31fc8158c5a8d6b1ad43dd8692a14b32c42cc8cbca14707fc84f81ab19ed3dde7bb8c3aa143181c2fe8466a1130fac1f3908899c306bc6704c5fa142428c62d811318bd)) (q (ReplayFast.packedGroup 6 0xb04862c0470c8613dc1908347068643128b4c3430641459e814901f21d607c48b3901f027e019402380910d561eb4360916922d7011c67e8459192a02b422380d101ce340a8b4c04701221aac3d686c1050244f422c84470352035602390a91a5a326407380d4a2cf04fc89d8065008e024435587ad0e7e190c160916309ee0c841a3834322cb340c2878d00a2c70b0402380910d561eb48aec73f22b943ae032813f008e024435587ad0e7e344c67891631a2211648755163808e410a8aec563065140a68a08d1b03f2341c86c9028a2b7143c27b50d99a3607e468381a521b1450610081f703fa4522897c13f00ca11640fe8cf121d7414464b50c59a2a143c68b5051815a08d4341501fa282407c8628d551a9241448754d55a25e019409f8d54a25f024c04f912e9aab35540da8d2ea2a717842e88b009aab190c7cb8d551ae6357c1f6804701221aac3d6873f03e635cc6af83ed008e34142b183269aab190c7cb8d5f067a0d0c6aa8f711ad943168a0901f1ae6359c862809d1a5e07d46a481f11a32166413481f31ae6454c2e68b00a2a718142fe856b15f544066828d730c0a17f46af90f38ade433e2b18afaa18b407c6b390c51a92433c875c1ff1a09433e80f905183ea4142862d141203e35cc1f48065008e04fc04886a90f761b3c37a8749218a07e468c859904d244040e0801301f943168a0901f1ae60fa4032813f008e024435487bb0dea34148628d190b3209a40b581c0a18b407c68281f120a306a4697501fa282454c80f905121e64314049809f03fe43aa862d01f2282454c82890f31fd6050403280470c86024435386ab0f721eb434d87570e7e456c0ff8d232222431486790eaa2b707cc82850f3828201940f9915d03e619847f5804701221aac3d6873f0d4e1ee43ab869b0c863e5c6b08d31218a190c89690cf8392441c8aa5051a2a645048799051013a024c04f90eb03ea456a828d14122a643cc6a5864307360b2c15d8f971fd60504032804701221aac3d6873f219e07d489f90510ac6457a867d1411a96011c8888cf9219e34f2879c64307360b2c15d8f971fd60504032804721e60244049809f0cc244b2879c6610d561eb439f8feb008e43cc6b05161867a0c828afc67d19ed431602383430c8613b4190840105760e741cc501fa03e43140fc81ff1a19431680f90c503f607c48acccf9225706a4691510f8b92173482d80f91371352e8028d4aa18b407c68681f52291407e8a991411fd6050403280470c86193c1cb839b073a009400f82bb059643140fc81f3221e343c684901f005e0cf404e912b012201ac35381eb0f721a6c398807505de31942a18192a18b43140f89158a2bb027404f915ba29a411c6955159a28219848abd0291a0d43168a090c4a2ab00ac03a5153893e454c6a181ff03ea44ea8a9c49f228245463308d68a28345040fb82011a5e453e0d48d04a297011c1a18322a283450410081f7093e05040328643228a3e5c1cb904707620e6c15d914d0bb2156c89f9051808e0fac828914aa29b02740498c6aa297011c39f8323067a33ec0d48d24a29334248a3c1a919e1451610081f72275450610081f7093e190c89d8f9707360aec8a091439a0206a46955141a03e44fe67e913d8352349a89dcd29227306a467f513798e207ac89ac1c921d144ce00a8320a03f019404f8343203d44c628f8410a25f31dc8238d6ca25b31e48238d6ea1d735246a28c6d093e43aa895cd1918d2345424f90471a2544a66548d4b015a09a408151279ac2335482983e3022a41f2892cc9d1942448e87b838ca1af198486b5121a212343288fc6b1012144763308d66a20313241348599093e128487b81bf03820e24619865d04fe440288dcca7093e328288ccd73093e1e9288bcd610cc2357a88acca907d23282889d09507d2346a3d2c6430f4944463218d3f1a923e5c24f8d42a21f425424f8d18a21b1724574510b863e4282884d0f11a35441e1ce8396a20b037c0685103808e038c068510182de05b42dd8f5ea1ff18cc87ed0a519890e362cc838ca1f71a543ad4953822a254a87cc27f1ebd43de1348015002e040c1c281c0a1eb198469750f386420cf46ab50f18cc23462877cf971acd414e8298d6107ca35a2876c6a7012143ae8238d42a1d30a5413489d0a1cf09a457150e59f2e34fa81cd0391acd438e65781a9196532b60ec81a51959433e2b190cea18f16645734d0b8c860fa41f690c699cf342c0ec8ce68f571f043d585faa1970a1c8654a898c8629541448aac8b972a242e58a8a851b09a414650e18226320a807c11102aa403c37350d99a36076467750d78b32359a86ac02d1905434e023802f06aa0152844c6432111433e19e8322a19b14042024feb87de3faa865c643050a2902863ccd71f2e3352862c6611a35331e66581d9198d430e1448828a1770f9c04850a99a4608d464c45d3826e4064321810f014e04440b58067019e1af436187b90f3a1b8c35686ef02ae02440cd84f90c86174c27b81f71fd635ca33cc019012219e433b46af8d5e06ec37dc7810df5409e8138cc483b305cc0ec502784d2346a39ac7ad0e691d16390874498b71aa4048468184d2024434080fc966b1ad406049ef9a1209a469149099fb20a7a0ecc1d903851dc63d787708f97011c049807100aa1ece34a869e8ec7) (ReplayFast.packedGroup 6 0x13dc27c807500ca011c1ef834301ee08046a581ff1a461784202875b0ebe1eb4390873f0d620c9c04880fb22a503de1a183df1ad6190c80f84f709f201d403280472126352c07b80fb01220dd41c840f78bfa0c7c302856f01ee416a849c20322b135ae0f98d6a9ef7156c7bd4d6b80ea407c032804703ee352c1f68d6b1efa1cfc3d686ab012204d484981f519a5424e3218f7503ea35127bec3ed063e190c27b80471efa0aec160907d20ea0b0c193507d8c860e6a7bec3ed0c8613dc023832106520d1c2b191649ad701d40fb8d4b1ad6158c0fa8cf89ad7011c80f864309ee13e403a831f03ee352c1a18d6b07220fb42fe86050ade01947be905b87da416c7bdc3271ef610121c8c3ed063e190c35386ab0f721eb43ab873f08020c84193839d05760e4483a4d6b868601d418f81f71a960fb42fe86050ade190c80f84f709f2019402382c106421cec39f87b90f5a1d5c35584051ad63df607d80909ad717348624d57835233f21bac6ab0f5a1cfc1a1804705820c8207bc56322a633ca03ad01f0c8618242fe828100ea026c04e8093013e343c67d826901ee07cc83e83751eea335c66a8cc908b207dc12b8c9319be354e11a859914910dd614084eb0c1217f46b1906b1862340412b823503ee29242cc8d6e81ef407c03a809b0126027c6a9809d1a1e33ec134804f0c8618142fe831f09ee07cc0fb80f7225a15bc823839719b234041de85110ac6254c1ba8ac09aa7190c6398f7518c503de18f86430c0a17f40fb856f01ee3dd466b8cdf1992166486740f79ac635bc2cc80f69a1f190c6678f751a5533ee3218cfb1eea07c46654cfb83e234520b7c1f11a3505b636786f50e9205b207bc31f0c0a17f48798d0080eb407c3218cfb04d205bc1bf8f9700ea03dc68781f31aa208048a285d50f4935461f182010f49343e321901f1f2e33f468781f72279343e3218f9706fe03d432886050bfa1e942b783e320fa356c0358f75224e04bc887895c81ef01d480f816f19f609a41f683df01ee080446ac64307360b2c27b839704d206dc140864d0c9e07dc8a190471eea143c20381eb056e23544a98ac513a6083c5534953868e0cf46a948d58ca203d40978d2518d6333c19e895281ef190c80f839b059613dc1cb806501ea19446ab8f7d225a35bc19e8f75080e337c097895280eb190c80f816f09ee13e41cd82cb05760e5c1ce8f9719f604fc032804701221a9c35587b90f5a1a6c3ab873f0d8223546a6802f01ee45ac0f98d27160241f40e4807496030d3c20040f782de190c80f839b05963e5c27b8397073a0aec67d8065027e011c04886a70f721d5c35587ad0e7e23546a6802f0d521eec33b869b09f205ac6138019193e03dc22590931aba0d6420048d5808e343c1908347067a354c2878d5082df33ec134813f203e0194023864302de13dc27c8f6111aa356422c84471942359405680e701a21af436187b90f3a1b8c37c8b01040235a41f18d631eea335c0ad829503e634a2580ccff02d607042ea81a91ad207dc69448d5a03e33ec0b78f610c8613dc27c8269027e019402783e907ba0e0c46a820120a640a46b78459088e1af43618f750f721e7466f877116021b8c37c81f302b606fc1078d3091ab0a0430485fd11aa07dc8298c2b1a0e116411a82571491235614084eb0c8618242fe864d228a1164223825721662ad415b8f7511aa30c40738d6aa28b0a04321864d1ab6349c7ba8cd5056e414614a8ab49ec30c7c1f2914520a505be67d813f203e019402380910d521aac3dd87ad0d9e1bd43a486c102de3d840b68d5908b23284056844701a2039c6b24f6182de019409f804701221aac3d686c1203e40a41008f60a053011c6b08c2b088e02b406880e71ae13d8680f8065027e011c04886ab0f5a1b040d6916a986341ac6514c2b9ac211646544c27827e0194828416f99f6019409f804701221aac3d6873f0d521eec3a486f50d9e09a480f84eb0c8640a40b68c3109ee0b0c0b7832085870d1c1a18d650a1e358a0b7c6f50d9e019400a8017058603f40e081bb099209fc2c98f6082db09a409f80650942127487b8599071207040df839d0b76004c0b4816f02da071432e80fd022209fc0378f5f184e30ac0208084a18b416c57e5029a18a40a41008d68a05333ec032813f008e024435587ad0e7e1aa43dd86f50d9e407c32190f7040213dc1908347068640a2862d0c522ae44ea3cac7950f82459e3e78662a2af33ec032813f008e024435587ad0e7e1aa43dd86f50d9e06dc14090f7040a42bc19450c5a18a07dc6b450c599f6019409f804701221aac3d6873f0d521eec37a86cf203e190c87b8d0f09ee07dc6b783210a1e42561a38d70a05335bc2878d709a1f011c8b44cfb827e407c032864320523e5c67d8d0f03f207f40f8913f07da455a687c64307360b2c27b839706fe0a0407a86510c9a425468783ed07be0cf468d8d15208e3dd42038c69025e07dc66582b7022a342414a896099f7190c1cd82cb05763e5c02390c503f207f40f880910d561eb439f9157227e011c1908329067a158c67d50c58c860e6c15d837f008e425434290c4a0534504814916707da0fa488981f9211606a40f88d28a2cf04fc80f8065008e024435587ad0e7e1b048b381f91a2645b48b7cd1108b2325c056844701a2039c68b516d83f2))) (q (q (ReplayFast.packedGroup 6 0x1eec36781b700ea27bc33e47af8f5e07f48a347af802e1dc60fe8d088d7b350c2cc8bfa8cbf01d4032864302062ba4009820d037509ae32189ef04d634c232dc64317f617445fb45cb9a461984698401783e6005a1c8c04722dd0e2e3218d5f1a3235cc7cb8269218e359a163c07500ca35cc68c8d551ace0b16160838c84d744345734265827e05046a4401783ea01d43218391002e07dc856859b21c9005e00b839100ea019402382651a920dd409a81f70b36024469f86ab08b21eb464e86c11a6d09961c88c2f19f201d403280470c8605040fb8d4b01221aa43dd86cf0dea1d242cd8d3f1f2e350c0f88d0d02d616641c68ae7037a0e2c00a82c5058e09ac132865b0b7603fc26a8f5e8b37352c67c86430c0a17f418f865e8723005c03a86430c1217f409f83910b3613dc0fb84f90ee22aec7cb8459088e095c88a90cb0d7a422c11a85ca8d7b013c3218d6f205235c47ba86bd0f5e337c3dc91029577190c27b807501ea19448298d5b072e411c7b88f750a1e101c0978d4d224e35741a989748ee3190c27b807501ea0c7c1f690531ade0e5c7b8850f080e07c44a990271575166e32181f71fd635cc1f683e921de445a1c8c13f002e0194023859b03ee024435587ad0e7e1b041c88f7d22d6166c00b813f00ca011c03a81f701221aac3d6873f0d820e447be86a70f721b8c32184f709f213ac02786090bfa309c6188f750a1e31bc22c825719261dc4865815a98df33546ae80ef02ae0694088811519d6324463743918c8613dc0238d6f2052143c84a83908cbf15bc32f459b83ee40c409f8065008e07dc04880750c86166c18f8f9719ce411413490d715cd339e09f8065008e024435487bb0e921bd4367807521b21e94134816b21ee0e1c08081bb073a01bc08881c5010631e22cdc0750c8618142fe856f222e166c32fc56317ea17245fb459b8d521eec367813f00ea019486c8269020616560558c8e815f0e1c2ca859b0cbe135405880af21f1005e69d8ce719f2005c03a8065008e190c27b81f709f2352c6a386430c0a17f418f8343198e158c2b7873b17ea1ee42e487570809407e39e8d6b8f761d22673cce71a770f7c1f183dd03ee1e92673c13f002e01d403280470c8607dc04886a90d561eec3d686cf0dea1d2439f86c1198e339c814916b1f2e1164613912503e243aa673c64303ee019409f804701221aac3d6873f198e1aa43dd87490dea1b3c35387b90eae13dc27c8cfd1ac2309c64f844b1aba0d64200839d19ce0e5c6ac4ce780ea01946b5838d03e23442663c04706860e4233ed1330205005e33e8675002e1bb60d68cf88ceb190c1f083dd2071005e33e81f7222e40c43218f9700ca04fc02380910d521eec3a480750cea0d6400b8ce720b604fc03280750d521eec3679129089e35c200bc33500ca04fc02380910d561eb437686a90f761b3c03a82bb002a005c199903f020519d63218f970d521eec3a486cf027e01d40328cc719ce09a4080811120b619d480f8d3a99cf411486c4cc78d521eec36786a70f721d5c348813f00ea01940238009002a015408180ff034a09a40888ce721b2407c663505b871a4472822c66103e2346281fc55b0512066a818cd050cc2341a80fc2ab02bd331e1f886510c8619342958cc7029a2fa42e484049ad704fc03290f71a2206940ec8cea8cfb019402383df068607dc6b58d49028219f26b5c1f706860f7c0328047027e19f604886ab0f5a1cfc1c8467587e21934328852b00ea190c6b98cdf21b214048734391863e0c8419382bb058241f483a8d6881ef07c46864075a03e01d407b809b013a027c1ba81f51a1d03de1c881ff072203dc03a86431a7e3e5c10090ad1ad50e461c880f70c86407c27b80f52062171481f905b22863dd4287867508b241dc822867d21e606a481e51038dc6056a879c065008e024435587ad0d8206a46878c991a6f02b488146758bfa181c67e8cd51a4e118c09a86751a6d416e0fa903fa062171407b80750c8634fc6b58f97215940c603a8d4b0406407c03a864309ee0e4407b84f900ca013c67c8d3f1a8a416c1ba8f9708b207f47ba87af026a350c64e8d0d1ad60e0c056816b22061af436187b90f3a1b8c37c815701f207021c8c075072208046a583e303fe35aa1c8c3f101ee190c80f84f700ea194432683911a960f8c6b581f5227e1164223852f206240fc09e81a9192940fe1f18065008e024435587ad0d8206a48b5503180ca03d48188c99015a40fc3414d6b81ee407c03a8065008e351e69f8459088e32746a380ad027a039c809439183ee080c03a915881ef407c32184f700ea019402380f7072208046a581ff07da416c1ba8347026a03bc04886a70d561ee43d686910e7e01540048320872303dc6b58075203e019402386430722352c1f68f7d0e7e1eb43558091026a03ec68790f31eea06a466450f38bfa0c7c302856f1a0224be2b190c486eb190c1ba439181ee190c80f84f700ea43cc6b580f707220f9480f864309ee01d407a86510c9e080c0fe8d451a46350c68690471eea0e5c63681eb025e334c2038115039224ba1c8c0f7203e190c27b8075072243ce1a3820320b735142878d46872303dc6b58065008e0e4404886ab0f5a1cfc19082bb058241f489d439180ea407c321813504060dd66a28f7519a503de6b58643203e) (ReplayFast.packedGroup 6 0x2aee288846291ab026c04e9041229919de16083e500d2190c08780a71fea011c04886a90d561eec3d686770d82452446a8c95220a320a46ac643021e029c023816b003200b40d48c868ddf080406980f7802e438a069c0170c66190c0fb80d3196e352c087802301ee16640b7c39b1a8503de07b80d383e6005c321816f01a63e5c135c39b1976008c08740d383ee005c31980470c8609ac7fa810f014e07c446788d50b3233fc6508c8b02d608d406f80d30d861e74377855f033523567fa8d13192e050c2e948cf835a341a2e9c643021e029c7fa80170c66011c03483e90b3233c46428c9701be08d406786c30f3a1ab4048809b0126332c8158c6884d707c44ba416f802e190c0b7839b00463f947f0416f8c8609ac27b831f03ee005c31986090bfa181c46a8ff504ae118c0f8850f091614440b78c7d0ba6197c1a182c30b32345232fc8c10512233a2e9cc7d1fea005c31980471952346c6838cdf046a174a135c1f7002e190c135839b00463f9485b426b83ee0c7c00b863320a609ac0f8910900ce435c321810f014e3fd400b80511952341c11a86830136024c32f4975802e43fa46ac0170c6633146578cad214919f6330867c91a3050c6548ca10ee3166464b46ed846a421a35ecff52215197e66f902b18f10b1668d856319e109ae00b90b682df005c04d8093013e3364639902b197d01d6810869080a3050c0a38ca71fea330a00bc017013a014416281f500a3005c04f809d013601d40b781f300a21bb206accf91a96190c30285fd0ade34fc2b18bf480a3014400b809d013e01d404d80d502df343c67340d581ee005c04d809f19f601d4822816e80eb07dc00b809d0ee2348c028c269002e01d4321805111a1005e00b80d504d6197c80281ff0cb606a4845465f840609aa1bacd2907ce34ba135c0d5002e01d4321864d0d7a0dd47f5865b0cbe09ac1348ae70baa35cc7ba82b719be1ebe14a8aac84d703541ba8feb04d6190c8568d4b1a923e5c1f68aba86eb08043d78c2f06ea31bc3d786bd002e01d432186090bfa193413488d51eea0adc5448aad04ae0a5422c8cd491ab23548a787ae91ab03543d781a921110dd663787af0d7a0354135807501ea194432183e507d623546a48d4309ee0dd47ba90471ee20e5c2878407025e31b44a9811512e9235606a83eb07ca09ac00b807504d233ac46a8f6099d706dc321864f1ace411c0f58c77198f07244ec4c6f8d7a035413580750c8618242fe8d45040209a46808c6f1ab63e5c6b183e7186241ac11a8257148131be06a820104d60f941f58d6311aa35b23d7c201002e348c1358d2b0d7a035403a86430c1217f432687af1a4e0e2c1f38d2f1eea116415b82571513432c54447af81aa09ac00b83e507d634a446a8d2e8d7b0354135801700ea190c30485fd0c9a45047f5865b0cbe19d41f683e9222607e433e8f7515760adc6858f9708b2095c6a18295151119f632190388ceb346c0fc900c8cbf03547f5826b0c8635bc6b683ed07d22aec7cb8d628cb740f469845cb8ba20ca206ac1b501a90b1e1ce840c81ab005c162801700ea01940238d23027e196c69880910d521aac3dd87ad0d9e1bd43a486c1058e349c1c580d503f2448c68440d59a4634c409f80d519e50b1e00b8d23027e0194023865b01221aac3d6873f0d521eec3a4826b1a56190c32f81f91a1219f42e58347058e456c696465f9a623df4673465b802e348c09f8065008e024435487bb0d9e005c691813f00ea01940fe89ef020602ac643426b802e01d432186090bfa09ac1ef83e307ba19d43d28d5104060e2c32f8f9708b2350c67f865b2281197e1ef8d568cb7095c650839184d208d4520438b8c8640ea135c0170f5e09ac0ff838b0352457a1c5c01704d60b160ff865a84d71ebc162807500ca011c321826b18de07e435e813f01221aac3d686c10cbe17843308ae9071609a41c8465f8f5e31bc0fc8065008e01d4162826b0d7a04fc04886a90f761bd436780f50cbd31be13587af058a01d46638ceb027e04f4637826499d709ac6178065008e024435587ad0d8209ac1628ceb0cc206a48b58d0499d71ebc806826a8d7b190c6a58d3f1a1a17847cb86bc8cbf346c813865e998f18142fe8d610ade33aa135c0170f5e0b1403a8065008e348c6938d3104d604fc0fc809119e61aac3d686c101ab43d422c844701a91ebe1018201058a1ebc09f813d04ca34fc637c45919391ebe3768065008e31bc04886a90f761bd43678d3b0f5d31be00b82010cb706b467942c5802e01d432186050bfa0c7c63782c503fe40142b78ceb0cb633cc2b185c917e90b1600b8c6f068601d40238643198e07e413582c5027e09946a584f70bc233ac27c8f7a858b31bc66381f900ea005c135834300ca011c32180910d4e1aa43dc87bb0eae1d2469b8d4b1a1a17841628403220e350a69bcc6f198e07e4032804701221aa43dd86f50d9e1a9c3dc875700ea005c13583431a6e34ee134865e9a6f190c68d85e1080a198427c84f71a31331e00b8c6f063e01d403280470c0a17f42b78cc7012204fc6a58ceb1a45331e35587ad0e7e331a675c5e10cb5339e69190f51a6131be1018017040231bc09f909298df0d0c03280470f5e024435487bb0d9e1bd433e865f04d230be0d48cf88cfb0194023801701221aac3d6873f0d52)) (q (ReplayFast.packedGroup 6 0x14bc6498367012a016c01d8c5c80db127c88d82351a0900a613486431032290452483830cbe16641c280ad1a0e05ac61380d70d861b043ce87ad0cfe1be43688019037603f4014806d038a044403e8c78858b098c0fb85d30bfa005c302856f058a166c62542c58bfa07dc302856f04c6174c304808d04ae09a41628cff194235a483a8235148d0b1613181f70ba609a430485fd011a095c85082670c8617f430384f708c6122c02f428b927e0a1c4a84267802e310461c8d5318b1098e0fb85d30c1217f40468257002e190c6218d0d1a2633c464b8d1b046a0fa413190f1184e099c7ba83671996025484c8c6884cf005c62186510c9e345404c8c690076099c1e8826b86c6016a133c03b119201fa131cd1b185a190c30285fd1a2215bc1628a47150e2a6c0e0c26704c6128424e865d0b2e16447af41018c1217f412b80170c86310461c8c4b1eee0e42046c6510c9a02340fb85d3038209ac22c828b0202113c0b2815f20ca1492145c08d03ee174c1358459063e0704321828b1a86334c8888d4b0b3219dc1b390592132268c08a8c6c8cef352466986510c8619342958d450a022fa2145c459063e174c81b828b0cfa09a422c831f0192190c1f4859910622b9c24f816d19ba1eec3548091012a028c63b909b18610a2e1348459063e190c66f911905160d9c82c909912ae045463c428b9ae61944326828a84d7070413581010c6723240af41018c1217f4080426b8bfa18142b781c104d6166e6a18cf91a7e352c2cd85630b322bec07c88c9137109ae2fe86050ade09a41358cff1ab224bc6b4426b84d217f4302856f0ca2190c326826b09ee112c29786330b322bec2af855d19f918ce2fe86050ade190c6838d611ae20d142b08ae515f62b041c08407159d09ae134826b0b321984880426b8bfa18142b78d611ae6127c135428b8a560a2c6b745d3a1fa1c4a2cac59501f90a2e32182690cc22b8c2808cde84d7190c134866115ca158468341c1802e190c30285fd1882312c6288c5904d216645738f7708b215bc8678c4e82030aac12880f781b602be00d805680a31d2437a86cf093e005c6208c4b184a05ac13490f70382014408180af0201034e00b8c3d0146314a046d037002e190c6218d1319e2012c0fb8d1b07d2023406980f71a25034e04891211eea034c68a408d9a2607dc68d83e919e2012c00b8c43206e332c07b8091012a023207bcd1b07d233c402586ab0f5a1cfc89084591a220b04162832880c300fc03040d3813202367fe8c6880a306ec009816b020633fc24f8d04802f01440ff8643002e0e2c069401780a207ec0468051002e18cc07b90a3058505be3ce86b881ef080c02840d381ee02360fa8051802e190c0288cb7021e008c0b7801700a218cc0468cf903f234342cc82011a950236069912b00a3034c00b80470c8602347cb828b03f208041358089011e04e402884f720fa0e5c61782bb05960e747fa844b196632ec6628cab12a614541908cbf0e763de433b426b8c863e5c00b826b0c860e2c2e94677868619d62f084028ba7005c0238cb3206e331404e83ed01221aac3d6873f20fa0aec165916119710a2e069828b01190e2e087837580460e6a145c01720fa008c7f290e2811b005c319808d06ea07e44ba8ff511a202341ba81f912ea190c08780a701a623547fa80170c660a2c023838b0f4a32846458d1301be019c2e985d50121174e0239010871702341ba81f912ea190c08780a701a623547fa80170c660b0c023864d00d2197c1c5809107ce0fa41c183dd191e35cc6b780df1eea0adc66f829511b90e2e00b863303f2197c02386ab0f5a1b041c585990ced0e2e35587ad0d82011c35e43758516023406980170ca2190c32780f71fea0dd40a1813900a232646548c9f1942324c7ba902b088e328c1eb8c5d194a17841d08b1311ed0dd6069828b06ea44e41c54375811a034c07b8375036e174c32d83e90ce9174e85581c500d2190c08780a72032044446a8ff5008e024435386ab0f721eb434d86c10ba606a486a807118ce077467045d3808e326464386ed19e50dd62e988ce8517023406980170c660a2c0fc89751fea2354468837482ab0a540aa437592ea190c08780a71fea0c7c82980170c66011c1ba806901221aac3d686c10cbe1a0c2cc86bda20a323a341c0470cef4414642465f8ee232a21bac0471a263284645806701be404a161cd291a121664698428b863e0234069828b1fea30bc069808d0516190c30485fd1fea095c46a831f20a6181c1ba84f708c61444245850f18fa197c1a182c31ade3404034916286eb023406986bd05170c7c2fe86050ade414c00b8cc5197a32bc2b18375051643121bac069002e32cc04e9162811b080433b80d3002e190c07b8ff5203204440fe8375011a050c0a3813900a230bc64c8c7b192e324c223802d20563dd46528c5d18622c4c0e483590f950dd606980f71fea2354321810f03fa029c0238375035a33c464a8c8319fe019c06f80d10d861e74356868301211bbe11a80d68d0718242fe825701a6005c31986430c9a0f741c1914315123dd415b437581a60dd40da8cf286eb034c07b8ff511aa190c08780a70352034c69490a919320dd403486828cef080418f86ef1fea30bc06988d503fa19dc89d4c2f802e190c2fe8607028604e40288c9309ee) (ReplayFast.packedGroup 6 0xa541088661186631dc131c11512ca25440e0896c8423190c6b98c79093e04544b2420b99e6333c32d8d310cc234bc32f804b027e0194635809501221aac3d6873f184e326422c904882db005c62c8c43187a166413490508203190c30485fd058633cc68489ef0cb634c44188ae7156a1984143816d216634bc3dd82570dd611648478d2680a307f402840d5834633b2028c029027e019400b805118a233fc689804b02d609a406a8ffd1a2634a400b8c510ca2190c32781eb18e2072404b89d903761bd43dd86a9012213c46b38f751ac60f5c1ef89d51ab20fcc1d389d306c6353a06acd1304d2005c6288d290ca2190c32682b719ae0a5406a803b020213dc132852f00b618142fe8367072104063218aad002e3144328864d1ace13b455782650a5103566898d290c9e44da028c0290c8603541318f750b2e166c0cd8ffd04d2190c7ba813f00ca005c62081011eee315c025816b07ce01443dd86a90e3e024410582111559082e134813f00ca0a4c146823301b6029c08186d30f3a1be410581ba833709a4014813f00ca190c32781eb0cee066c0e4809713b2201c4ee849f07063414048816b0d5d19de00b86431eee331c61a459b84d2190c7ba80170c9e181c6228d2f093e40040f48ce513b2072c635803b010201647b98f8b0e22321c6928d2d085e2b522cbc6431eea04fc00b8c431a1233c468c804b07ce127c7fe80171886190c7ba8d1900ca31a404b80910d5a1e743bf88c902c213e42794263805204fc03286430c9a0adc1318cf119e6332413482950142209c55a8aad0706127c0488d050d4e13dc3dc84f90dc643840ac42638c9a00a415b80d50c86098c27b84f90b2e166c13486771ffa19f2341c40700b519f628780170c8630f462a9079052a2ad4556838107062aa461383c7080e30e46268aa708b20ce4627467780520354131864d056e190c27b84f90b2e197e00b8ffd1889166e00b8ffd1885165e025813f00ca194432781eb025e166c134816b0cbe165c33b8c630392025c4ee81bb0706338a33bc67704d2165c328864f052a43a455a8c65070200f45548f7307b119de00b8c3d226a30d232fc2690096019400b8643188a333c6358095022a24ac4ad895703960e041c1905f006232022cdc13f00ca190c6848c691996045404b8295094305644b689650dd20e0c38443858d5a0242131c64d00520adc1318ffd0ca2193c0f5812f070a09a42508597093e337489a8c768b2f190c55689d9052a072463144a18c86333c6358d2f022a127c4ab43858c8634246348ccb1a32045414a849f12c9098e00b86431886311461e8f7704d21eba06ac02904c6035467882691ffa33cc6788d010ca2193c0f583d718ce0e840e489d481ab00a413180d5058a3ff41c2449d87ba42121c8c56d0bb10e1632184f70a2213e4275804b0ca2193c0f583d7072209a41c28d2b18e607244ee89d9070227521c2c04b027e01941ee849d18d631d40528091184e1aac62e87ad070a41a224ec3dd04d2012c09f806501320e8404889d50d4e07240e587b919ca1d5c01e8401066a01621c8c13f00ca34246348d151a2e025c1ee8091225e1aac68887ad070b0b0419f874c858b3ff432886430c9e07ac1eb82c504d2066c1c28d2b1ada072424f89d88337193c0f5864318d631dc24f819b13b10e1632183a113aa2b2c0e4849f1a5d0b1632781eb0c8634246348d191a2a127c1d08a010337400463240d58052098c32886430c9a0adc06a803b033613dc133c52f04cb122c02c419b809604fc032819b04d205ac13386a90f761bd40dd81c504c9099e1338d2b19b235b405090ba84cf0f7404880a50146333a132c03b0ca217f4327860720ba020482c83d106de0d8c22e419b8c9a194429586431a12332c68c8d15052a127c2808b2e81ab193401482b70ca2190c30485fd0c9e0f5c097819b09ee14bc225825701a9066e32781eb0ca2190c326852b04ca09a40cd849f12ae2b2c5718aad13b201bc0a78c6284cb1934328852b1a1231a46658d191a2a0e8414a85011639098e09f8065002e31046298c43188a012c05283dd04d205ac04886a90f761b3c37a81bb038a07240e38c35187e010461b807d0156044407e40fb9a8a350c328864f18da0f5c09783a1022a262206ac6510c9e0f5c097826304d2035413282351a02332407d8c6684cb324c65180fb18b9098e68a8ccb19e231a464b83a1022a08d44a2419b98ee33746b680fb822a0e844aa40d58c86292452083811479034600b8c59011b198462b402983e200a2036c01d00ad00a630285fd005207dc2e9813f027a09946a18cf91a1a352c64e84590b3215bc69f80d50ac603ec57d4029a06e005c32886430c9a193c04681f70ba6098c16280291896350c6a585991a6a01b406884f7088e14bc1b3805b007a00ec82b8c5f03da33a463681cb1271034600b8c4b063e190c888867706ce016c01d905718be268a036c2ab0c6500a630485fd04ae09a40148cff194235a4025816b015a08d452485d103361bc43c086c501ad00a613486090bfa095c321802900da2b9c32f8599046a341a036c26904ce00a4321806d09ee111c1c28d07192a422c681859902da012405690b30f7633dc55a86bf055603440728cc8870b09a4328864d009608d4654865f222a326c0b690b30f762ad435482ab0122)))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc37046cd8f1a1e2a362c78d0eed1b0e3c687668d831e343aa46bd8f1a1b7a35cc7a70f2d1ac63d387528d5f1e9c3c845fb8f9a17ea356c7cd0f251aae39087828d531c843af46a78e421ce234ec7810f3d1a0e3ce877e8cff1e743b6467d8f3a1ba233dc7bb0e65192e3e4864a8cef1f1c32546738f7e192a32fc7bd0c95196e3e2864a8c671f0c32545fb8f5217ea00cc67f0031174e33d80188b9719cc00c423d826a08f22cdc6251fc5165e2738fca8973190c25c44bb8c8612ea25ec643097912de32184b6897f190c25f4017802e1ff22cac03f1f0513c600b8c588943005c62a449d802e314a1f9c01718890e4600b8c428707005c62042c5802e30e2161c017186d0a3600b8c3484cf005c61d4265802e312a131c0ef02ad08f603280ab022603f210bc6710cb108463d3870084170f2c29141c18cde3d520ddc48f1f19012e09f804b046a1d8a07dc5190a421962048c51102c102360fa802880a31ee4366402981f600a400b864300a2043c00d805718a2312c0349019022240ac7fa80170c86311461c907f186a30dc024814300620234038869d0f761aa424e809118a60f9c7ba8c56811b005c0e281c92156310a028c029002e023407d802900a23fd400b8c4520f230e461e8143052a30dc05480dd002e3fd461c8049201e40620cdc023063503ee0f981f100523fd430485fd04ae190c087801b01ea03ec11e416d802e311a07dc057002e3144621859903ee3162046cc4b00a319443218c288053014401481f90402174a028c051005207cc6918017189607e46868d430ca2193c800805719d207a401d9057007e071c6448c6d02da34f2028ccc100a203ec01481f90402005c6228c510c8631640468f7504c905b61ec8117074a24c207dc02903f2005c327805102da312c6a18d231a1a08046a5859901f6066c02d803d0076415c0f48c6518be24e20cdcd4b1a46005c62586050bfa0d9c2b48d3f0bbe41ea07dc16d1a8600a40fc8d0d0402352c2cc8cd3002e312c7fe80fa82db193402882b7005207e40b68d2919ae344c14a8269156a08041088d6882db00a4028864d056e05b40dd81c10336193415b81f91a12346c665829504160d9c84c8ccb185a1944321812f04c631a2105c1f91a12332c14a86611a3202841f4813f206e190c688804d01221a9c3dc86e304160e0c27b420b87d240dc09f8d091996028402680910d561eb439f82c1052a19440978c69022a172c4b641c18052014432682b702da07e40dd81c1033709a40cd80568383190c6848d1b185a332c68a82950bc22d3c59b81c1156d06ee100802883371944321864f0076415c01f8c5f07b2255c4ad838112a905b60fc8017188a08040b64101865e118a068c03f00ad01460f980298052014465781ab19650146028802901a233e206ac03d00b503460d58d2280a300a40288cff1a52005c06a8c5080db2adc1448a5e80a300a4028820b01a2190c7ba806d0376040413383e9027e019400b819b042e31048388d010bc2057c0b2905709f2016419a84050ebe1c84358849d050a20d210bc065027e00a4028820b0c8603447ba806d03760404133819b0c66012c1f486431eea005c30485fd206a314c04885e10d561eb439f821704ae30e411a82851495085e00b86431eea314c02583e908b2313c0b282c10ac60c8c288833f18a9066e0cd8216820300a4028820b01a201b408086431eea06ec3198264837704fc0328d311a0e35bc02583dd014a024435487bb0d9e1bd40dd8017033631620ddc01718b204fc0328d1b204e05ac0dd81c5039231e482e81110b2901b63218f75027e01941499003040a099c10b8ffd2002193c0364217802e31040258217038a070c0b98ff284cb005c6218c5304d2166485f419ba0020a3402b40d18052005c0688c5119fe34a406ad00101a90346014805103360994068864f011a4004036c1ef00da070a046c01701190996133801718b240041324267802e31148008267051b007401d90970385099e00b80571889066e02880d10052082c133805103364482133c017188a34242cd82c484cb0b0c683420b8c9a00a415b8051027e019400b86510c86082c6288cff1a5235a466b804b052a02848a88d6704ce01ac01d84f704ca14bc1c186e90f3a1ab484e809084cf34a466b80a100ca19443218c71025e04544b684f70baa13e445b42118b922ada105c64d00520adc028820b04220a3413380171ffa30f2133c13f00ca005c32886430c9a0a5405082671a0e3104845803b09ee099429783830dd21e7435680910092412c22c8c9484cf028414a813f00ca1944321864d00960e441f480910d4e1ee437183f3007613dc1c1826687e704fc03280a100960fa404886ab0f5a1cfc00b8c27187211648218c4e8723012c0508295027e019400b86510c86193462c803b09ee099429783830dce1ba43d6879d0d821ab404883e5185602b4377438389f200ec0ac81110d0601fa161c1a319dd0a36275813f00ca1944321812f09ee13e41468cc919be342c631804b012e024461386ab19261eb422c873f20863352146c13f00ca0a5405082c318ce04543f7828c858704fc032804b051a045463c83e9184e024462e86ab20d21eb4160915c851b190c25042118052014410880d19ffa0342108c64d056e1944097821119be198466e42118c86) (ReplayFast.packedGroup 6 0x2124109888c9627215c622886707561d4443d846b09961be457282e51106314458982e310be31b420883da98db0edc0338f0503ba1562572c857188a219c3a8887b08d601a40318f351c6a22341fe8f37076e102237cc85718da215c62288670ea221ec409846b09960eac30b8c5115ca1be463c8c7b0aa11be64dc888f00d2019c29886050cb2222c33685af0b462124446879b0da61be263dc857188a219c3a8887b08d6018c0228c7b18fa0ef41d88b131c7931f603480631c6e0f1c5898f3a98f7215c62288670ea221ec235806900c60c5416580811c6d31e603480631c2a3b642ac8c7780860ef4638c2cb06292b964dc888f00d2019c0c08c710cda222c424827b15ca1682638c6390bfe154a3a8c857188a219c1d589b9111e0194034866b0ea2233c439864318e2196263ac60d0aad31ce361867698e3215c6228867075601a40328751119e21cc3218c6b1372223c335861718de13d4206852498df169c2e0894510261ae462a865a98d7134442f8c6b0b7a31b64468581110531ae4dc888f131319ac32c4751911a1dd435c806900ce318a1d5c4c1075621ec4ba84e109ae138c3b9885f10e61fec3b282e3082a1f8c21a43ab89820194034806308d631ac467898910e61fec26d885f07ee0b8c1d587510eca10dc3f1c0bf0fc531ae260806900c61dd43588c6b10e6136c42f83f705c60eaa635d0db0f0e11ac26084ed16261412622c06500d2018c61b88731876130427284df10be21ec1fb8afb0eea1ac462283ac98d313b42618506986f136420d843c937326e461b48d58b562352633c419217926e6034806713721ec47fc8c65911a318e4458c318b5230c262fc41b08813176142827098b3191c324806300ce268a62bc18d045d315613b882e98a701940318c29023d2b9e032806900c6314c5738afb10e6136422082db060a0c2c42b885f07ee0eaa629c4c109861334439885f083630ce1858440937326e442b861b186621ec23b8fb88b4316bc32f86ad0b41312e31782529373186c4dc8c4a98a301a403385a70b7a217c4468c4f911624fc6158c30989730cc43d861b1f7211b44338c43860a30f620c843e986730f46218c4b1866313618284429897186c4dc4c478cde1492622c5b31119310e26f8c3390ce30cc54d4c41850e08ea61ec61b10ae30f47dc4c3f8cb61ae42d14c3d88d211c443384df1877106421e4c398d5a1bf261bc585110530d61858556986711d43f14c318b921682617c7650e2d30b6337815d056930ae356874e985305343f14c25860a3e7a5a7c85716270ff44464b018a76009a57dc4ed094d2b9e03280690826106c254887295cb17244464acf8eca10ca54dc61b1f711e263c38789216a432421985f11f712a260a9850a94930fec520c5b30759280629d8539004d24e6267893893df1ab432f49dd87e214124eac46d08620b6c09983db02920fc428548cf898a233a4dcc4691f71268e10781d492eb019403484c109ae137c4ba498980ca01a427384dd12eb21cc467886692a7420c36b49458b7a222c46a8882927f01a4031893e91ab01a403388d4927f0fec1d6493980ca018c13e814f023d24c63b9892fa1923ee246ac5330b4523463378658919f105425448c980d20fa437548b789b612f241ac04300fd20c61cb839b05963e02413d0730e792066817869a900f138c09947fd805e0cf4191807500a91fbe01d807e8f9b02cc083452d8b820f62293c52d0caa149a11ac0b9020d033e0a18235019d1f2e21084d709ea12da3e4c193044208b23e3c107021602ec25b47c586e2017a3e1c5410c211f06273865885a70b5416986108d03019c34047bf8a3e10223ddc1290f761ef615886588f77148c10d807b081d1d360f1874c8f730ab432c47b5843e08aa3d7c3e10dd51eb628a81648f531ecc03947a79f860a5a3d2d02f20391bde37b870700951e7e27286588f3b09a409f80fc8f2f121c20c87108f270af419047918ab60cca3c7c15700e641cc372424f89a2192a126c24f049a18423c6c6b70d3d1d9e3b380c08f171c1c84647338056024c3994783815603023c0c3a700e51dfe28181568eef08a43084019a11a3e4400c41e583ca19623b8d0830cbd1db616483148ed73e3c0c94767a05e1aca3b1c6eb20391d7e21780c28eab0b24199473f8e7e036a3a9c2bd06451d361e580808e931b8432547478b6219ca39fc0b504591cee34f86b701811ce61e380808e6701c435181bc8e5f192c396c6e105310b3616782cd0c211c8602081e5079e020238fc6770d9a141206bc0ad01ad1c7631782508e2b050480a400d80d2003222fc45f08c11c4e03387148e1b027c580470987c243321c6c06907191c1603187ca8e030f7c8a546ff80c6455202ac04700a9152630a854881fb019407e41bd80ce06f207fc06501fd040e0328102864b01341924323809a0c8a038c06300e10e260348388864301341904329809a0ca2193c04d064d035e02480d6819f0124067438780d20e1a039c06300e510de30b8436886b185c21a44338c2e10ca218c617086106fe03381be8df309ec79f46f58f6a1c32364c7b50d911bc63da878e8ce71f0433946ef8f821bfa36cc7c10db1174e3d685d28ddb1eb43b546b78f5a1ada375c7b921d9172e3dc85ca8dd31ee43a346e18e5e1cb236fc72f0e391b4e39787048d9f)) (q (ReplayFast.packedGroup 6 0x182c2b64d27853e142c692c6cd0e55346e2de8f649a330ec4206451d8a3a145c32c4d17828a423268ac3b11ee230dc18a4d13841e09ec14f4d0786aa341a688c119012a01ca687c031022e030a686c6b70da11e3601880950f19342e30584409a13139420c844099e733cc6f2834d1bd533ce1a08cf29a0f0d6c79946ab89e61aac3634d0583723d0a681c35b1bb1320e2628c829a030d6c1ae8f3899ff143c208423f8c4e08fa67ec741209a3e44827800f211933ee29b855299f3182c2ff846299e70cec6f3478d82321e32678ccf11d1a045c7074cf18232044c7024c33883213946194cef896613da676c5c100f60f6a675c2c1070d33a609e901499cf136432c4ce599ca35e408b8da699cb04640898d768f1b01cc3c680c28cf300bc02a82ef0cf61a4a066c4c320dd032e06680cb0cf1209e413807284bb18a412e8c9699c716fc32c4ce18c4e097c64b47518cda1d4266fc213053d1ff615e87fc834b068c0d28dd099bb366c0708d8a99b319ec1764cd7850e3f2466ac29719a71b843eb4ccb999636ac0d58dac999f332c6d581a71b51332e0d681b51d4d332626e8658998f362c0d68e5e998706a40d28ece998316fc0c68c75045532fe2df85588df714dc2b646d58d2e1d041a1832100120152350c4dd02651a2e15e8339064112c61de82cb072503f604b904e800f12c4087400584d2072400380fd000a004c34540078daa40b437d86a10e26001c03840d7827a035a16cc2d9072932e635c87748edf1dbc08f4cb78c5e1842659c4e30a5532b621084b715ca119a3cac5a909da32b42fa85f10f2a1672656c4ed0b52219c652442d8bea10b42a44cab8a6e1542638c5530aa201146384ca98c5e1172653c223045d329626184ed0945328e2e0807b03d5328617c8309004d066e00d819a969f0a1c5a74c9f8086021264ec627192d0cf66e18ee5067a3b9a64dcedb1dd216647784c998c4a325e336863a991f132c30b8c8e992b0fec38f4507911e141a31ec48d0c79323e10e8c8e9927101c2974c8f851205fa1ebc4e907ad31ee2df8c7a820318ac0804c6789be319a497c92f0c6532360e581c71c45322e70981c91da1322631990c91535321e1c084a2990b11bc641c41508653206064823a98fb1ae438c4c7b831a07b263cc1b913df27bc2cf4c73a0da19920bfc27702fd31be32d86890bc9318e306822e98bb318c62e8e57022e3832343c6870fa1318e6318e8a98db1a1c38b45cb82d6172a635c4ed09491ece01580550f661bfa567cacf0c653196639843098c7393408c8e0298bb044c08a8dfa98b3045c7084c55808602020bfc5af0372197c841826c82fb05f40bf861098a70e541cd8c5189b60b8a627c06907ce1baa614c1db0101187e30f8664969f09ec14c4ae78656009a4dcc4e318cd25d62998548928b184c7a4827b191924fe13d820f1ed508fe2468fa4846f08dc2f9823e8d4700ac1d080728d17072403886a30d15223e36686768ebf00dc3af46b586a610bc02a86b5018522361e5840e911702e408748838092404a43dc045004d21ce316861086470fb42ae832290cf1b143ea87750d7217242ce86638bde198a42fc1e30101215e1448f491e9a199a417c4e900f604ca3fdc5070fc71b343ea47118eca1f4237cc0e91bc50eae3368658863b137c21d42e3884212e214dc29b0ff60b8c13c882e8603172433242e3863a1e64388831d0f321f8c17183ab0d8a1b0435c86f910f625d4180865b0c2e219a3f1c31d0f3226e4447866b0df221ea171c3ab0d7a018c14d87fb00ca047c0a486c50e220b8c37c887b12ea14bc44684070b66217a388c3ab0d7a018c14d87fb00ca047c0908711185221ea37cc6bd0df11c4614d87fb1372223c24987e310cd1be61d5829b18a61fea1d5c29b0ff626e444784d309aa133c264886710be21ec439849308361c44171429b853621ec4dc888f0cd61be40dd82e285370a6c439806500d2019c2618afb07561dd2424c43b0c161542180c2e300d2018c2218c4d05b60c04441885f0b6e0eba37cc29b10e61be443d84ed08d2130c034806515f6436c3c385051372223c2478b4e8df326e4246888e853726e4447829b0df221ec26588671027122461b46f98536191c26e86431372223c3358c450cb2219c63584d110ae217c24b84070b822514297888d10261e6c0ae86d318b2212214dc88d09ba190c4dc888f00ca019c37c86590cda2b9c4248133029220bc13a828504e231fc392821305351be62d386f9111621ec628893f1106217c30a8c6e91171be42d389b9111e01a40318067111630c435c8c4510ce185c637865b10be31541d7881305ce16fc4414c45892630da37cc06900ce1be2573c9b9111e01a4033866b10f62b9c409807b10be16cc62746f98df21d3a589c27518b92b9e4dc888f0cda2124335887b00c6019c2da8c55041e075437e87030da63ebc360864b0c2a185c4418ae710cd2b9616883328ea3097c31ec6270c791be63568c6287571ae4632431d80d2019c63243138626007c18e42e385c6215c62288670ea221ec2358063075631dc44683fd1c7a0ec420443ab85c6215c62288670ea221ec235806918fa217c1fb84091e750b8e42b8c4510ce1d4443d84cb0df211ac1d589b9111e01a40338ae505ca0b8c441885f18a22c4c6b28f030a5a19640ed866d1e2a) (ReplayFast.packedGroup 6 0x35ac3ac50b38c4a42b633584970c7142a685484c5098e2e5a854cbc709a22e82172c2e516b542962c58c02a143131c5d3509d8c5618446a5c53d1a950bee17d8440a07709ec81d509b890e30ea84ac0450ed541ae8358296a127160c611508f884614f47bc508b8b062ffa844c4210c213f3e2dc85ab146d1d867e78760a10f17245f146f18c2a1bc2842c26104593cd614385c91e691a0e1c2868309e53e1612d8f8492eb09ec4ba47fb8ff6199a331c6630b3d41fe23788e4a0f7160c59b488f87f6223a79fc48f0c7d28ae13d8f3e945328a42d485af0b5628aa83cc4cb141541de299859ea0eb132c2618bc4a0e3132c2618bc0a0d71c9437781d08de31bc4319506989ee11827a7cf4f1f71419623c8b64a0bf108c7b4505b8426278a82cc7252181415e2be8bda98df083c13d8c6e9e6709ec0a98f330c95414e313825b0c7d41462118610a097162c5b15049a00e1cf2822cfaf09491dce3b987651a5d410e5df8043026141062e489d4a07f0c242aa4ba989a22ea281ec20d042627a281dc20919ad40e63399166a06b14dc81a502d8c5640b26a1c56d0402350a81bc5370aa940d61978d42a0630e842f2502d865e15b279fc153053d2e2e79f8b8a9f473e8c7dc502ba05616ec2d68a10a0572e4c2d789fe977f02040984b8d803a009418a4b8b971a13342618b8a971b2e342638bbe90e714dc4394931870224c2635c41518d540a68018672a03b4074235447188da11c423a88eaa04f1884332501d88de11cc5bb4bed899613145f6501b84120a5a80ac4cb098a2cba235c91511e611ac48150138b1623c2808c4c3178d171e29a85c70b3d24be309892ea01f0594096500d87360f62804c0c32012055a64ac4cd1929401616583948f2b0e043ca4a35946a16b42d785a9140d400e8018bfb0b5e2872801c5a90b6a286a60bcc170b5e16a451c4ffb9ff616b42d78a089ff728dc2dd8bba9feb33543324e138b7a384a7f9c9d5050e33527f5c0f509513f8e2e4859d0bde19927f0c421065e38327edc6731fa31c9414f4c17984616d451b4bc38996130c5e14a35982e2ee42dd8a349f4b05342834c178b6616d45024a29982e16d42d88a28982f305c2dc8a349f43036c2334b9d899a130c5ce4f83951a0a1c59c4f7d9efa2fb426489b09efb130c26789a69ef72d0c26789709913184c6444f798c5618427bbcf77131a13344d84f7789aa133c5d54f759fa20a627b9c2871ed525d61048f6a8c3f17444ba8ffb0c3d282e50584c31419263e4c784c3099226424c7cbbf099e263a6b0cd6108b93d9e2dc86729ebf134c7af4127824e07b23a1c69d0e853d8626284cb17d13d7e26284cb13393d3620a8c649e7f131426884cb17313cee31386109e73134432d494b8996252a580c5590aa60c3c5804f3599aa2752799c6e121813c562108ca898cb185c6324f0581ea0472781c62b065e117276cc5c513a925d629a85d10b391bc6378897493073b647818983099a2642781c4cf09aa2e3276cc4d10996134c4c34e8f808201fa746c99b09aa2e5a745c14f0e5d393614382989c7b0b441ca4e0f86e600fc1bd472d8e5a1f5a486c14f029624326abcd5712d1229e0a788a6861b139418684409ac3182c2b4490992123ee24eac621050e1992366c4e90f621edc85a86cd13a932e63378e0e987f30fc2f485eb0b4632e42544c3f8cbe30fc7d78d609263186c2368931194938de236847116e938d630585ff08b9384e1818caa9c2302cc0844e0f880e1492703c5371c0d38167028bde9c1b189c247845c9c0f18942b44e058b9a2f626fdc5c90ba22e026f6c5c90ba230226f5c5c90ba22f6a652c4151949379621286109b4f303c2768bfc9af302fc7d045a58a6a17442d24d77850a2be25bfcb7f170935ce20384970a4935c661885c90d721f4c3324d6f8b9a187a6b6c14f111d35a62d8864a9acf16a460d4d57829a237a687c6151a1d35362d485ab180535262d485ab17a9343e2d58d0e9a231ab46184d0f8a6630fa676cc230b62306242bc62110ad1a0609f8680991b00dc6ab46d5813e1b52645cc8d191503f603180fc84c7026c13149758b5625d2642c2791a992bee0558d0e90cf131464247958b921e523c0c5a910cd1c2604c87808e0b130c57d43e981461c221c6c3e907190906015870482f305e41204cc587ba352265ec0311a2132ee2748cec99630a1c7e44caf8166036a37fc0930dfd158e032864300d232f47cb8cbb00ce32c40fc8caf03fa331430285fd0ac535963098f668c7b19ac31e41df8782077c0408d63803e0e526b0c5f50951158e2b1856f0535106e03280690826106c254886e9abf05746594d5d9eb207526adc4870875356637781d49aaf10bc062424184820682695c17103410c9615e832492eb0b9c4ba4bad9a56355c2d985b11759355e6958c170b6e2ee2695c5a90b5a16ac5d74c599a5631647474d5589be10f25bfc5cd0b922dfa5c1c58b0af62e0a680cded069234026a9c58d0b162df2003c0bb000d35461b890989a9f106c25c4d4d89923f6a6a5c53f004d352615f839f070d351e80d821a807300e41a6854705dd35160598ff69a8718ac2b44d3f82c223440af4d3d89d204ca69dc21f045d34de092807e9a63423435f9007018934be26284150861223e447850a9a5b12cc0844d2b8232044c7034d2988c6))) (q (q (ReplayFast.packedGroup 6 0x16f45804d0b8c0608aa61ac5bd0aa122de272830b1a1630d2213c023084e041c45b4963964a133c4b150a19336132c4d84be9899e132c4c94959899a13544ac4b9d973a42845f451a180fe07b20c3c53b030e30d285dc285217644528cfc27f099e19ca8ced0210ed101d603a9152a3370edc206519982ba14a28cbd0731979465627c840ea3270f1c41a48278132454c1d08826a323050c73c4f67813e3d9a47fcbcb08f623fa236c46d08ea243a8c7c46d08ea244a8a5c0372295095e3168256a31b0a0c8c5c2751ed502d605a90ce83a309dc0e85189844208aa8c3c21b230b16fc0c68cfaa30716fc2a9443b89ca0c2c21d5109a212009a871c19921c50566280815899cf190c6735181823200c404a80710b7632f2804c0a9026e4022084c4d709c604228bfc03b010145ee0208080a23f44441658028a0db0a2410e826c9d9f17242cf4e598b7a15626adc4e708812ace20c8d5a94b72acc1448a5a8fa704e4051911e8b3b16a43e986b90b3a3f8c2f4906c8fa71f4c32d85e70cc91a3e7a182830d1d394672881b1034e3b72728cecf03563b0a727c4e508852d3e4ea8cd3169d37fe30b84d30ce537f67278dfc822b37fc72881151cb5393e72c81151c9d304e8bd857d0b0a162c609517ba2f645f660d857b182945ee2ba91798b063082740c5871835366e6cd80ef01c63a026cdd17b1b3540161d890049cf745e40778e7aa2f703946e851799b7a03946cb5177805601c28bac0ad21193c4e0da8f12a2e71bb423f512f80560152722c21d04dd362e722912f1b1545c603380651c0100e61d38cbd0072351e35386a492d7194c6a348a5935622940a9896a8eff028c3bf40b782f602dc06d47438e86175a8b7c47509a624ba8b6c3dd0805141e26785069e7f189c79f516b89a602fc21b51699412162c50342d98c160b6425e516784fa39328b2c60f0c0611828b1c4f301fe40943be4463884a118a8b0c2591f75457e13c8672a2bb09643da4fb78c863eda8adc0451b453ec61db840e894b3ec425246878c421a1c7e4417b82f60682896c02d0156044c04d80ff225a01528acc1451cf1455e1f5868aa2ab0f7c345515387ca0b041905151815604d407f514f89fe04ec131514d816634b235ac02d0d690aa61548658a2970af419c9149885e0bb28a3c3710a1e102a8a2c3b700fe007c1c94e4581d2038c7224d4f89b2353a73dc0e31cf545062668672a1c7087411c4d7389c235ca36ac3df0da941de06e9140820b1374082452d80f614b27afc5ab20ed357e3378d5e931f3d7c4c74c358b7a30d277cc4d71df1428e26e90e299fb16fc85140cb8092032a3c5c0e10f151c56032871487ab012467e43d387aa195c1e95143806a0d1415e8547085e0bc28a0c1371cf13d9e1a7802f00a933a60328ce88fc718547b345058a0a1f8c333513f898e18ca743c2131ed539ae7358c230b662eea735c5a90b5a2ef26eece6b1bba037c743513d843207ba89dc4ed1f9144e6021812aa26f0a147fa513581b20952884cb5d221144ce29c82ff0aa1001604b80049e9b13147a6512f81d203746cd512da04a1a4a895c15d100d22f614288bca25318b42b650f5862243d2851c53b030e154a828c62f20a132960c890f08ee71dcc65241d18372074277cc4f505c53b3685183f29d970bfc20e84409c4b3d2c2f3866695972b2c57184c715992b2e26184cd159537963158de49c37386c5e884cd172d386e26584d11755322e6458ef71c3607347654e159c2a3be471281cb1da5387e141826e9c2b38540e381cd1c3d385670a81c91d99270e14382851385449e142826ea24b0fcc8518028a247279426589e8a24313ac1714b198996133458c4105820a04c2871c10521c532de2108cb6a23b06e4136511b808a1542384c0330e11392e0b981c29b470b2c0134d939b46396c6c980e31c9539e6054908c9b4744646d180e91cf1446606e80df1b6106f62cc81bca22341f401442d785ae0e4a82fd1112212417a80dc27b2035445e087812ca22b09d41428298a22709d48535111843e32da887c277214d10a626e8429020a0e5425e50f7a1ee39c2878d101045929868788a6094770a1451d510d805a015280ec2c92201330e80e8db919863b0a885cb2d050a2b82681c3411a0544263178de4a20f318c2a951018442088c01350f585fe440a5aec22516b91ce60218738a0cb108425b501da20243d25aec227004d23ae47588e908f62d72475c47508da23aa7a7c61b1e9d298655c828914c111ae80e846b20ca2f42882c28504ea199c66d8270a207329c1178221004d44060d781a31b8543fe3178425044e184287ec231045e087c13050f9831a07ba1ebc07b07ad43de87b8e889e830a147a050f781be378a87acedd19863732879caab0512294a878c287050a29323e8c6f50fa143be2718988a1b3436476e81ad1b9914b6274852ca1db2e0c5c0857d171143ae32a812c896f137425b4f9d843a06647ce50e98426335a05ac0b508c5439e1428d6ea1cb0fe452050e3885212e2870c4d11ed543660d590d7836a370a7c4c4e311a120c64188f88a1ab18ac2b550cf81b6118a707c37b1c1e015a866c32f09160de2863c62d0ad50b9617382e49927122c64950c584f6188414385c9041e3fd285fcc3903a942f612f82b4a177334c332472d8c920a1c39689d4a16f) (ReplayFast.packedGroup 6 0x3f94011907c941328245d885bb145928262dc85b714113f3e7e78a2d0b5e3062822d0450dad47b68f682989f3b18542d8915e8f4f0a0c3d38f9ca40f122421d4f5198fe436c13785f91ea13f761418fdca40b363c0738e489b0703946c1520381b202f267cc33319f1129626980f9082a12947224f75850e3dd2145d2030515001608b8004a4070a141448940863b106418e520182be14a2745c4cf1d1547fe141872ea3fb02f46a54955959a133c4aa51fb829e459a8fcc1532229258e0a79114924b258c26984cb12cd2466608846f17c52446488891b0b562492488c5b10b522462251c4a3167e26b40a58910a3d3244c472814f1151472621082e30f9a117a8e2c2891f913d0e2628f429fb3054c7ec512d826a44b28d8c0a32361109e1c784269d9f16a476741d18b5e0742002c13f000933ae1f28ceaa3670e7c8e24e878cde3a1a8bbc3df239136de2e08fb68a7b18ac29e450d8a1a36da17dc4e505f544be049912ea2eb03848ac515182264542621c487188535ce3358d72a2e3018c8b851279fca008c0fa91108f1702a43c546f18b6e1bc27f1c5a91fc531be2da8c6ea233038488c50e384ea449a65bc643196d324e2708c9294931334524507989f241e2635c4c518d51aae3558e789e9b04f48ba48e3839245da453c33b23650f4627085bd080e0c0c1e844a3894605340a9896c8947229c47143a38cee3d3436283a309453f6688a8fd923d1349e0a78d269f5b13347d64e078c4e122431c46238c46438a1e1c3c30f71141627685048df7189470382010df532c60a78cb08ad314dc37d82010ad1405e337901718593eae2718faa9ac318ac1978d60a333052c88a48ff8c2e23fa22ec32f0c56106422e4e8789c64662669c27d1d0d32c66588cd322cd47de2bd897a8b9b173461085d1184517362e485cd183d36d66da8dd49eb31c7406d41d784fe01bc26a8f5903ad2d7e30a861716bd3de629b8f78a3eb3b6c1348ee2a3e70a4478351f184b61ed28f7c25f0c79417e10f905ea3db3f0c11c47ab843a1eaa8f5c3df0805351e01982ed1a8e01ca8f4c47b153537260268dc8a3cf03ac3bf51b781d61d7a896c0e9225942f633690bc9cb30c0c72c4ae7a36e32a406c8ae692573d7c496827512553d7e13d827712a10f6e13f827913c10e6e1ed84db07360f4a376c5c91ebd022e23f87690dda40843738321011e022c0ab471f87d613fc190919d08fd1c4e39e86930642022c02a44f387ce13fc27943a3873e0e8c38f46b581561ad237bc041026105ae0b586f70e2547960dc85c6a3c7167c63e826ca3c328040c6855698eb06343bbc65721ea31d4117463b8eee18ea8efd10122221842764cba10b76287a6e4d1b307da1a126d5cdab1b9206cc764455598c6155281fc537207d2b3e2f884d3159d14f629e83310ad1477619786faa3b70b2c1cd51d984fa09d44ab48ff89a623fa723c32f1be7122c23248ff817e2b3a236c46d11fd37762038f809b3b3a1473480df1bb536366ee8d8d1c8e03b46ce4d8d81ce03846c64df19be237cc3308de2a3af1704206443b883210ea8eac22318ad171e2d485c68aaf16fc2ab51d383720874144827704d94746143901aa143062c1175011a142134c2678bd097db2fb48088bd0a39f1954329807d07b10f5e2e083d69bf30f840a386ea9bef028482748bd917a0a1c14488cc91d7195409947af81461eba23ec47d11d51d4e1ef83370ea5313e09d8c4e9aeb13e420048eb9bf207cc6fb88eb035a35d22b3c5650ace18428e6c4f5021d472e04d80ef00a90f561ea8320a3930cdc3c945778aee120a347c2750d1d471e3638745064d47161ee82bf0711470e1698332a383044408351bf80ce413a43dc2cd10f546f605285e3080946ee1b180609beb12cc7cb4abb873a0e5223ec1b5036211f46ba48fb814e036a475c1a708fb40046fa44719576119a235c46b11d611c423e847711f52ac623a847b1791296e6bb8b4694b3291452c82891561291614382851489291e52d8287050a291a4e2c44d088a18424e1c9c3138a0a244e851b994ae0a245574e3f81ce03b40778e3e87730ee43dc51b78c5e11828dacc0f08de2f828d9c2bd064546c61ef8503067e10128d7c04506351ece04987b2a3530e7c8b685990eb235ac1c4516d873e45b2759c09f06b2101487d8054996b32d42014d2784fa133c6934d6d84fa35b270bc88307aa36e600a83209b0336040d681a71b71360676181b31b8535f670b8d81035635f270bc1ad036a385a45fc4ab021522f645e88be9b6f0f242054dab834e06b46df4da99b563a8c0d68da89b5706cc0d38daa9b670a141438a42998f331c75981ab1b1135fe8d48d7f1b6646a46bf8db6a35b10bc19c88e8a357151c5af4a3b850e28ea8d4c1b10366069c6e04db3835636ca388c7111a5d469e142918aa34b10647bc488f899a223a7d6c3fb0a153d0e20a80bf086531667a48fad1e85045662c811495670c145594c4d89be12446264ec18c961b8488a4eb3835a06d472f4c9984be3262741c64309ae19626fec5c11ec9372e301860d0ad124fe2da893e9b6b3acc0718e829a0f0d246834d7f835a06d40d98ec09af7133c13c814f1fb533c68269152839b33c46fe41c7839a35fc6bd81c71b0135fe0e481cb1b6d35b62678d6c839b35fc6da81cd1b95468e21084be9603)) (q (ReplayFast.packedGroup 6 0x2f432c8f6509b6042a92dc58b0afa2f6c2658c08a4af0e645c19257153545061cc8b8315364504181840ea2830e645c18a9b24ae103c61a914101b22a6c29c8f68a4b330742d78a30a4af39642074b838b1e18c45c1857d17010e6654d8399249f18b41978568a24b111c2b443999536461454d85370c62087c65b924f234a193c2a8925322660c2c8b0839904364492927c537093211ac6c880d5249d36468ae90fc99cb162c58a41cd839a0d241a08ce51b2102360468028940332845008550a4ab22940a5814f121d49263178419249145063069140a4a703540308558a28317fc8a052519ed214e482f524f8942417a8a0c25503fe094a67cc53919f14296268892e9723132c2668b909f533ea487f49d18b6e4502495c92b214a09e413f89d0a49b009400f8192a49713445e4446d8afa11b2924c6110ca210f2046c08d1d99491e0a98908a48b09ec4ed50a584fa24aa571c4c509962b8a7d1c60b0aca119a78ac61b098613b47d14a9b8b0a18c460986311aa6162c852848b065e3c545f88a9b18ce2f5254dc91b08ea2a6c3d8821f216a08bc69782db20020de278ac4f51e29075e2dd81d6a487082485c50a5a14a162c92191611689490e48d8fd915ed4906273909a971f13342658b8e911f16cc447523f9f6e2fc291ec5b5041e469a91dcbe909a626a291cc27d1bfd48de211909ca46b11d4478431780ee0c5a804c0dd20113d4613c8289227613b407c8f510f9d48ce0c58026a46313d40b5522f89c214ba916c0dd086d3fae7f58d54a45703d4914c4dd05c5117e21082e320ca1264657846508be0cc457240cd89da0332913cf751fba13ac07a8d4ea44b19c47b250b18cde42c2890c0f52241405e0ae90169e8713a47a14f1fa43e2de65bc8b7a947728ec5278a3b05122a9a716c17d03851dbe3b784a896ab106484e49439286133c533497392e613542678b5492e725dc2668972883b11048e3841f083a062c0c2802696f3487c2d48b789c5738b41d0839f1c5538b678f83a71c59488e0878130a44306e43474b6596ca2a9c13d89d2a01f32bc8074feb8c1e421214fc27d02960a7a172cb8916b60b947f58b76a43f16ac2d88b84a23b09dc4974c6598ca17c44974feb87f63cda7a1c07b0a5a04c41bf8fea985f03e47a18c2f1c8907b62e0807b03d93f5613b911c96cb09dc13a89e285cb2d941728b7c995b32bc656450b9faa142a7c0c5bd1f01431e0ce90c6a43b13ac42b521b8b7a0702830c66f20c1471e8e3822ea43308bc3078d5aa42f08bc307843ca42b188414487fa894b09e42525213854a196273dc1e52255366e35e812298bf136462f4ccf999e366c07780e51cf6068c6cc520f999604646be520d87be0c828fec49b01fd471e3078440a36716fc3e0515f80f617040f74d259a4a0a72884c08900a93d4e7a98d5aa0cf13248af5051835e371a6e5c27704f224f22b6c60d0c0615b41008dca9ebf01143e44f29860630d2424c305092a18e432986551091309627384428c0317fc300849518493a060d0853b02e2154a294c66f0a51354e74085851aa6163c5bd4e819e523a045c44f298b06354a70bcbf309da30121eace1700220f52257c4b3021d0b5e25782d69e4f471c846459d8b921672791c59923653c26104821314713bee30a861717ad3ad6248831c9d3f3d142204e8d85122ada742c5b3231539a682891089c5f10bc01b82f09bdb096c79f4baf8b0a2eba6cec60b23f934e62e08ddc931b0a1c13e872e8ffb2d142c28b52846b0f8c2f0840483bb135c33584f5240107661e68834837f37b4606417583f207ec128416b8842118205cce8d09a613444c6404b845a088c7dd80db009639a474280a9017207647848fbb046208b475a8175044607140ee82351df63a7c09e8ffd1bb6367404e8d3902d609a47758d2b0ab6080479481bf0d7e42320dfd063204a06fc081859909363c9c7cb915b1e463c841f687fc83b302e402580cf992208c205cc2311cd238bc0188e850152012c0ec8f0903e63bac7af81f51e36033c35f9007017203020ecc1d90096081c83381fb02be058433782b2a0cf38bc734804b1df6419c05cc1171d3e041c05c822ca0cf072404b8e6900623a1405480710d3e1adc0608f5fa002367275ac04b20cd07667348e851d6a03740258231045a07647178c911e1208d40508e9f02263ff46ed802d242634e60d492151e35076609b80dd015234e40188119012a030480592130d6e0a4c34f86e700e201cc8c081571ebe13349068f6a8097012c11682230f3a3ff40ec501fa41e04aa0ecc04b1d6a04447348ddb005a03a404d81d91e36484c80f8e84a42704e405480c120161acc14a902f1e12033c0f98eea8f3b04ac2e5c13309ba043a16ecfbb0521012e90b804a83b307d478481ff03563baa025d01f1cd2376c01681111d0a367405481d901823a7c359902f00a20b74775804b03523c6c0fa8f0885bb07fc0fc8f1b0f3a3bea0ecce69005a044405480c102de1a5c35b869f0d66011c1168231024a38bc0318093225e01cc90692131e123c840ec81f305ba3bec2e58eeaa42f4004118521583fe3baa909c045203a48461a48f22a41f1a847f7520d8152025c01880c10d661adc817869f00e2072477d81f903f63bac0678f1aa03f08b47dd822301b533ae675901f22a5482e0a590baa413) (q (ReplayFast.packedGroup 6 0x13d44a5452b9122235444341c18a8a0f4431881c119ca304c54b8d030c3a11d42b48c8709963594295892f0b4e28a42c2807b0d9a104c20a8bf1065e190c082856d214242722b4cd0308ea18c460983d109160cbc29584071c1d14ae54b861d175a42945d741c187a20704709856906e611b42959185125e0f4405e86130bde187455089cf149628bc81a490983c202022b4c0bd07a207043188cd5065a42142a283d11212070682b8a9d18f211d430e852b0382496c49741c1953a31e430e847507a202f4318852b125e13442b48303186a39642de86050a72070453a490982ba33548c28e130102201a2b4c57d176915162a2856918860f423fecf45090e0c1421f45698a8a14ac1e8861b0ad222a44cc8be908ea384c5ca892e8ad3186c2a2852b0ad21ff48b790568ffb15143c4cb1f07a115a62a283d1163e31e2295c3d10f1214ac2b4818d1cb11e2670991851469151668189b50a8a1e241e887b789be426a3c4ca970c3a0f4464384cf08f624bc3cb8bac88bb121c22e45458ffa33cc4da8ce51a0611d454b861d017e18c460983d10a8a3d243c4866f0f621edc64390b50d9605347ef843301e213ac20980c90c5629722a2c0bf1e9235e43d890b5086e24bc2d38bad0a8a48fa3fec61b0c621ff44da8ce5121211d4681c58512352426269892f1f7224443db80bf02961b2c07981b5121133ce4da84d319cb16145ea4cd5832240fa643c58518050cb62b6832d22012fa62c58be898f315f44904c65884213d478149b58b0a26d24cac9950996134c4d549959796133c4ca4c1d8986261a5cacc1d17292c7e81a8201163d2fa62be89ba953b02f454e4a97817a161454b4bb9977226642678bce9773132c26989ae953b15f454e4b95972a13544cc4ba9890e30f25d1c46106c2119a500c18914012e3e59d84cb164d2e0e20a8c8695232e3c9258ba294e709dc5574a7194e229cc2688a7894fb2a442658a7c94e313342658a70929710848518fa0816b183c05a4947929629e4267894696b3088411745f58c560cbc69445498bea152258fc62b23b92b465f4923b17910f461e88b82945f171463c43d18c620f448c28d52928b06247a243d1945e251431883d11aa510f62738ecb242e10f420f8f6887a3139c29b84191876356c2ca831121ea2e441e891a4945f25142c786311aa628bc568858b16b213544bf4ad18b1e25145d48ad10c3a2e1458f892e9753162c4fd827f12fd2c7e3188d530a6e11a420c8f9f062201845c891a50c9e0f4467d4ad18b1e33524c5cad11316131c4d24ad189aa13245cf4a2f8a6e28ba55bcd0719e5281e68192111bb5277e76682b6928b2ecc8c289450b1e412a4a2cbb30a6e163c50389df128a11d4809494599ca2e1405e8ab70b1629b44fd8b5909a2251255bc631017a2b9c53ac2611949277e2c78a07176602f481b8cfb0b7a162c16d8b85246a277a503c58b017a163c5368bb30c3a14dc91a8a750cde27ec5c28fb90f6242d455b8b5909a2281a55bc5bd186a3edc16d8d2f16d929d64fd8b851c6e2dd42658a07a23a2b124f8c56d045d277e4ef84d11772281c53a8b1f17522b424efcc6513e209d413d89de93e327c413b8ab6991316f47db4b8599122e142d789fa99ab02f462c4c898b5216d44fc4c598b1629b260ec4d309a2262a4a5c4d312952ece3188d52975306e462c4b918ada0cc48804afd8b7e06342ac4a0ba0f2282c2628a1695cf0bf461a45698afa15a254dc041026515a62b492588a5715f42958c1d0b5a2ed2517c30b186924c666a8300925716fc46845698b5216d4517453b9226132c480452b8b5216cc5d944b797222e942688bca88db11b45e784cd172911b62658ba886e7463c5e7847b120102f605e8c6715360dcc2df85bd0b4e11b425b915d0b1615f45ed892114622ed45a5861b08ea09ec85244b78c9e152c82f437388da2e0c05e8a9b0c2618bc245858b0afa2f6c490861b08ea3ee43d890c9216a12dc0c68189032228c450080d922c230749188b4b0b5e0dcc5fb827b227e2ed225bc48b0aa61564305853b05b60c245738d2f09ea2fda236ca9b0c6211b4327853720be3642236ca9b249e2a6c67d8537230a494c82f83d19c960e442c5858f170a2b140dc89fa86e70c0c20383d11f2e0dca1cdc3950f950df681b837d06d60e6667d86570ca614bc892852a86fb33ec32b8653206e14bc1af8568817b0df480080bc86fb0e648ae858b0afa30244908b4b1fb22bf21bbc5bf21f109262be8a30817b0e645c18a9b017a310c23640bd953602f41cc8c43170502f61cc8a9b017a09240c6858b0afa3024518861b06ee09644908b4b041209ec923437795362e0c0c88189043e18bc12a80d924a2193c5004249953602f48ae82490497087c62b4249843635fa05ec39917062a6c644817103fe02f42a68ca1223e43fa05ec2490732092c54d8c8903fe02f492d8b830c620df41bb818d03220964338832b088a111c88891df0a960e6c71e892b096e24c2495ca3512550e6e1cd8f6500f909261cc8c8902e207fc5c18a9b04920e640ff80bd17060df41bb821f089e312a644c7b5073205e4117492b92563222498c58b0afa30745da8bdb181224c45fb424986120be45ae8ca101b2312a05ec39917062a6c318914102f2092492b840f060616f461a860b0c0a14e47b482590ce2) (ReplayFast.packedGroup 6 0x181463880288883071c65f81890322031c0428c670452097c0ec840d07fa1464468854f0a9643b44e28ab687fb43b41abcd010eda06a65bb835d06a20d5c6f34085818e19bc15b81c7197e063412f822903fe064404287770312076487680af0352227a172cba714c506a69078cc6818f097c063849908d6071c0d4815903221024876855716ed06a612f80c7093211ac25081c7045206a40c8818903b314dc22441a984be031c24c846b02b3102417240c782c210640e3822904be32fc0c8818d010a1ddc57b81d90a9a0bfc3088f69014e43b406382b70caa30ec4e2845102b1031e12f81c7197e06341148191010a1ddc57b82591a5610640ec854d21da0bfc7b480a70c22153c204842b05260a949098ce70872340422d84570352331c6be8ccb018e04640768477115507660e38cbf031a0644042825904521ddc57b8d2b0832097c14984410cae195489982b71ed20a040538c3d08d2317c204842b11422adc22784470353331c6be8ccb018e04640d483fd03b122862ec85611e9e316244fc57f13791dde32689de85cb0c4c17244499bca48dc013415984b2071c695842b04be0a4c3bb84490812031c6638d7d1996014c08c88a90b1622aa063ccc71afa332c08c8031018e1acc35b902f0dce41dc6d281591b411dde61b84f708c908060548d308353080406f80e91ce606a473a4201840239540d48e528403362c07181a91c85076645088ab1e2a227a0e3c777197e071c86f921a838f32fc3bb825f045e15545ac86090c1a07640e18c9f015e35fc1008c590b1a071a67ccd0121d932fe12f8d529767008c18c477784be2ecc24c8d5306231ddc1884bb384be32fc2358cf9055e2eca67cc25f045e32fc2358cf91aa6183415b86530aa533e60ff81a4997f096411786030446183c61b80db20d10b965bb82e4889b11348e14bb399f20692479c8f10b1623ca172cbb308120b925bbccbf069a0d546f74b5b97122d6c1fd8b7699f305846524cf38306075a62ccb8713fa2d6c4c08b89041a01bc2e48e269227316453748f588122f0a1fec3fd12260fe447a43438686370a5bfcab721d923de32785508ac337ec5bf43fd87ee0ff447b455f99e6157c2b08f2499e73b9c2ae8ef086873b9c1a18eea99cb044c80542b984be19b415c4cbf9e6e0d6c6f44c9784be342c64b4ca583e607fc15b41a5994a06946de81a91da5329677090511d8d15f6476857d11e5072e7618e1903963b6a5d3c19916ad0ace0f981ff0565155e18a8409059234020ecc5570b7e23440ec913c88fb26a420442a7854e2e9a015c02d005611f2643c045046131e62e68daa838f24a451c8053038d2f0e5e1835b069a375a63ac0d504611e7e2de879e98cb170469f4c5783722852617c4d3098a269a60ec3f717792fa613c8c2e97cf34ac86c4bc39bb60d547904ba7857207d415a49cd8812012a4e4cbc5099226620c3c187116d139626684c709aa26720c3c30b09ca16f4765900d00823a7c0c3807c930f13242638986935726ac2648be6935b272426589cc861b0c3426584d3135929d653a84d109962e9a5dac5b11801273e4e78d2e975f42646e1489d913a09d492243d187a241c42628be4975b0a0c86843119d96471c1889102940713445014ac9899a2b22184c18d198208ac17c830922012e560c2910297270c2c62f4a7398ea063465f8c571d960c4488049e985fa44024d4c8991ed226a244eca7313d111de450847711390bee17d822c952f2a8454b4b01829a27a257bc53723492b9e43f893910012b8e0a5890c95ab0cc424c90ce959f035487e4ab5893202d20f6d15f03e207b2550cf5305fe18c254eccbb1b460f5a54bc2311ebe3d4a53acb93099a2f3252ec603016928be60e8984921b25bc0a989ae8c3b18744868d57167528a629b8cf8936b17fc7d14235814a08d20eec48d03b9238e04988e282b3028c0ac49a991322c024cbd0f5125d25a63378faa92b714fc8634429804610a2466c6510265226629c8ae68c27184c77d47b787ba46a23d8c5e7159d1ebe0a0916289e704ec27946b581da1ad23c4c13b0f5d056609d81588de313443784631994a08c230ec9691146054c4d4461b8c36279413b8aaa8c3709ec13a89d68adf15bc13e8275113115be44d8279119915a62b48ab504f225b22b4c27d04ea256a21bc62b0c1a10dc880447b8f9638f42b444759526132c53f4437866215ba219c64308424272186cbcd099e265a17dc60f05f60c32209ca7b09962a3a186c30d2201070650581c11ec206e457141c1838206e456a84c315ad0f468388bc883832f0c5e640af815e0704124c5bf031a154c3068c56838307041e8824904ee162c7ca43d18f1202ba124c58b049102be05e847b0b16186c1e886311826070468180af0d9a339423a8fb90c3a1ec2057c649136a340c05e86311826186c245832f0c561edc67280bf08ea3ee43d890b5086610dc20982db219e02bc866461d8c3a2a5a23dc47b0b162a5a4e7c2db1e851eae3e8830088f718c460983d10382162c6818c8708f635943d8861d8b0a18ac19780bd0c3a184c57b8279136a49045ea87ab139e2fc23d5c62b082a1eac2988d42939f48744a54945891631922a2c18916b107062c583d10a8a49040e0492fa432356c0c889448d9b12442738feb242e355475a866f2256181c39086588ad3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181e582858315f1180e66a832c8bfb18346ce41a1834234ac8c441879726061a2e5c0f10d961c3a2c7cc05136e053c5a3445f8c5613744a5832f08bd14be297897104f22ae22becced0b56359a2abc9b7099e30122a7caf31682387c549454b937a13545db41d983b22ef21ddc3bb183115165eb846f180914be13e827512bd14761fd8d268a17362c72a8dad01be39d2250c0e31c8111460a98450893b272426984c5134912661fd8d6c88fb132c576447b95e6132c56f4477955e132c555447189a22b5a22dd07517d613145e74451829624da226c5b70c9511066d991b8815b02b43d7443782a6142a158c2b1086e054c4d844399b5e037c73b443791ce0ac44b84433850a0a1c5254423865637ca1fec07b05ea34e21edd0b524590f4e7368ddf01d23ada1e6cb5104fa26fa1e2c9270b9224a2155c2ab11550dde1c8837687870f0c144828715510f0e51e828514a10eee57c81b914590ee618789e8872309dc13d8ab88707108c79d437793c209d44f9435797c2315c57043319bd63812188c64319910bee5a9827516090ab61568c1b0b6216dc5de42e5985e2f1c264899a858b13d48e442c3a1e60a141438a3e856b3cf45ad42b38c2a185c47e42b1829a052c5a142ad8b6616c45d842ab922a053c47342a7899e2e62150c6150c2e2f52133c919125107661738be2825f1954158812e82b316d42dc8c1a816b28e46118b0518222a946478be28097182406a822e800b017c8b0804b016a001480b41078462062c87840b5800a327400280b50c62008c7b689a9004611f400f804b000a2a8424c83fd004618ac56a40b5800a32746a9409184ee1dc4887404b800a40cc8b0800502b218f4133804b031a354a025c00502b2012c33782b321b1012e00281590cde0a9c002822d04461834301860f04ce05646338c9103e619bc31e82b5020e1cfc77c81f708e202d47cb82a1243606442068437009636341ab857c809702440258bc303b20882150d0d50541099e00281590cde0acc6c04159800a32748b08158838f372c1ed895e82b300140ac81c717ce08c20e3c267000a0cc4118822d0446071a0acc26702b200142088231045a324411180b507a60b440e3426784ce0aac24c90ed08223402155c267000a08b43158ab484cf056400282fa82b345840028c9d02b108867788ee30cc23bba0ecce2b05c905660028159045a076405a88f521d9076613390ec82b30764002862b046208b43078223044205620ecc005046208b411181d91aa50a86926833282b3126423590cf02b20cc40c8802684cf102450341d99ed244cc32b8eca838f3da46a940d3866215b205acc872039005e1d28cea800b096400280b5055605740e380c7054200a4132837f002e07646af849d01a6112c90483df058a07cc1338c27070507663218f970ca217f4303850f208e119c657812e818f031c85841c78c8617f430381c703b10aae15580b5000a097c15684991866354a156cfc708d61282155c0b50c860e5c0ecc029039b0a84063d09f07e502d612f80b5018e486c6a940c7816a0014274825f04b232fc68d82af018e0c2c17e830f093211ac8808d3d025a08bc1e38caf0312364c0ec857d0eaa3402063c5bd09d224bc24c812d195e0b0a05ac005039a0aac1568cbf018e0c447cd80b509c610346af84f5222d02d600281cd055a32fc063831104be126405a4311932e153c3e040b584be001465f81cd018e102415582591f8e3e6c5c680b5045206440ec83fc816b08bc30180b5203a010c2e59138858728a42a8428d803647320e6c005197e031c0e690b11f1207fc2a78d7e839b031c65f825f039a08a40c881890a9a112487680af0b1a15fc61041cd84be001465f899709320964063846b045e3e6c30180b5203a010c06d916509d60ddc5c681c31c2a073448989d310ae27f20e6c0af0b1a28e2063ccbf000a0964063815d09c619bc0968ce3039a08bc301847b1115031e0028cbf125e097c24c8409018e08a40c8818903b206a487641cda2f644aa042c433021d001612f80050542021432180291aa6476c30288f6838f3e5c1ba90ce810b0014155825f04b202140e6828d058632fc7d389a90b7a486c187854508d6088c3dc849903b20f343aa8d01038e04548fb897e85870eec1dc42a38ac217646d5428d878a0f0a0e6c085000a0ab412f8cbf1132486c3cf8c89186a126429b833309ee38d2042ccbf04920212086c18d0c1a460a042c085051a32fc00282ab04be327c1518229032206242a7854d03b21ee44e284391f36126428e84d7021a43b40e6858f113d0a8e0428cbf000a0ab4155825f081a0c4411784990c0632941cc85d9015e31e2146ccbf010a031c1148191031207642268cbf018e0624114819103b2097c2068b7e818f155465f408584be32fc042840d018e08a40c8818903b21d5467c41c7995e22fc23240c7881a021465f8005055a0aac12f91070cae16fc2978c9f045e0c44111846b020e045405789810b1a2702042c40d035232fc2aa8229031206440ec825f21d9001612f81c7010a031c302901904ce0fcc1618777054600a41328d53031a30cc61a8e4b18ee0e44002828c818f02140e3822904be096465f8191031230cc44c921b03b212642358d2b018e43b41a483331e25031e6e881ab1b8d02160638c67010a0a8c65f84410c9e) (ReplayFast.packedGroup 6 0x31345ee863b153e18842b089bd14662bfc10e8289124602fc1628bf917d203e444c910f01ca31b2162c48b1df213d416287cd08460e6a44cc0f9190a254c88745619466158413b8afe8ac328cc44c8561176e18ec3668bdd09a2185c2dd8a9f0c4225fc4aa8e8692ff2264478c48b000922666058a330c762a7c0028c1f15fe323c9208bdc8e231c4489d47d1a482001231dc5cd22ba096431d8c1f15fe1f4451981b90bb23bf23e8c18d182518ee10f82590c5e05d2318c2850ed915860ae866f192600121c9c4b307250a8e26d8cad18a106be44c86308347039c0578b8881cf068c4bf8005162a08fc0738b748347165c0d140e7835e039c5bd8615243e1e7a0d1c23f16ea2d8c2658005047e2dd44788b1502a606bc0738b7b0c2a2b140d1921f0e5d068e13a81a2835f2b1414281a281cf039c47841a3800a2c52073c1af14da001458a8ac5052209d4073820704361e9c0c685bf19f62e02073c005162a06bc536828701ce3c1c10489fb031a16fc67d81a1034506be0028b1501ce28944fd821b04122d145ba815302ca3aba0d2c62104721f447e440ef88de274a073c25b0c4e0a8c329864d0c6e039c29b8cfb195608a40c48de510f5039e5318a6d170215840cc8e81000a2c54536828711e206942df80ef01ce3bcc0fa8ee081df0a446e281af1d89039e31d80e703ea3712073c0e701de08dc7e1829c8c7707a40fd8ede834b2c544fd821b0412406c0d28dc10e4e039c37a82368ac329b45c0819911e2001458a818d1a5603544fd821b0412397c77080ed1b810a8e12d8a6d0c42001458a82870c4e23c431c8a631c0e08fc2348b6316ea185c0a984cb0ff613b45b68643084218ec0bd82a3031a27ec2b08b4e8c77001458a8537230a18ec4fd8cfb0b4e3cca5a2c25b0c79188e144862295c70a248f14a298fae1b8486847ab8c421eac11c49eb94522d1410689ea9213082450e402b805601520d6cdd5035a3b8a452cdaf035a3aaa3a9c00504c11bee37d81b5035a3b7a37dcdcf03563712352c04d00d20f948274039a0021a9401c90fc8d4b1bec12c86a48df7015c00d86fb01b62b8a37dc6a500720984800822f00ae00fc00283690aaa15b460946a59ffa38a404a86fb0f8a165478d8f1700660e9c7338cbd0d3e1a9482687350d52017c19a83691e320af43a946fb9e3a03ac73340398df63ff471488a51dae017c02b803f1e2e399c0758f1d0f8a0da478d8f19057a00e2452c6fb1e7e035237dd001114a1bec02f822f06d215b2452c6fb0c4a3ff40a486390ca619ac3368cfb11d62efa37dc6fb11491d4e3a982ef0ae22d62452c25b1ffa22940a48ae3195e04aa452c23f029242f45e188a51212053459e46fb891e017a37cc25b0df62b8c37c8caf1ffa31744528bc38af6243237dc6fb177f18742c1890c8df32efc37c8e70977f03ac0778d8e95c72b8c06e80e51ce12b8e72480eb1d112436486814d15c51bee31285370c72194c3268cfb0df608a4308900108aa2ada571cae316812ece75881ab1d552e9e54084cb15292e561bf87ca9727122c7434b7f8c2e3ce25bbc8bb03722362294c4f509ae14a222bc45708a63e3a5b3cb5b216e331231fc6270c7d2d6e1ee839f0e192d6619b91ea967f40bc81083eb1b72345a591c1e50ded284e5918a13115d2ca66c98e3f165244640758d94965338fc6c18d849427084c10488b893cb284c109820d13c9284e509820916552c8e106820911c92bde66781a495ab2b546e781b31da124ee49d821312591db6104876c95ab06c40da8dba81c73ac473f80e31b9d2ade87b920501da03846cf4ab582ca04ca555c66b1ead2aa600d8bb2954316f47aa4a6381aa01842aa4a5d808e01346ec4a5182ca23aa525c9eb1fa6288251ecee707d63bba517c1fb03ea07aa514c2091f9928960c687b489e317642784a078b7e4242501cb5d004e39a480c848493ff13b47df8c8293a731a47de8c82926f18bc49b4485844e274a21dc485087525562e689548a6b14d44f7430f89da2d9a17ec2fd061e2d724e8c61513a127f660884cb17c51dce5f084cb181d0f5e65d83d705b60dfc3b949e99682132c5954937844e44d248cc2f50a59167e59684cb168513962cf8a0314190ad615a8c11183a2e220bec17d23410a9e272893712320a9a4d8d0151361277e59484cb167d274e21292029393134459249b19646130c59248cd80f619bc7ab815d1199261e6a2812c884f03e463542c5884e136c27a8cb9058926064c084c3099226ba4c0cbeb099e26924acd009047510d6173843492ab13ac81c494b841a33ca49bc4e5145d24be10f8a5c9233130c4c346018c02212248ac5b319291dbe264876e92270cec6e447b7857e1eda484c29324a90fbe10681d6815b0fbc05648fd8b762e7a305c60b1ab523de0ae84e3025923d61829036915713541d741a39dae3b8c0d18f069143122c4b446ab828a1aaa44fc95912a9222e0d68ee090af28942658a128f87353460647c188d204023dcc5831381183e2de8552859b0b34307479f84fa3a2a304cf0916a63c24304477797622fcc1c08c188edb09ec83547559f1e1f0a37bc6f7177d107620e830705ee2e54013459f899a132c4ff43579ff219cc30b85e917c20d5c2cf470f80822422366c6cd000910f6243843c8d9709d47ee460fa35e08ba304c20d13e5)) (q (ReplayFast.packedGroup 6 0x3b8c19d8dc3008e026403183ab02221c2434d86e903e207dc3758df91db63bc40a1813f1dde3c8c73e8e911dd20f8e05984ae8757039c75481f51dc60cec6e18047074e026403183ab0eb21d5c6b581f103ee1bac6fc8edb1de2050c09f8eef1e4639f4748914d1dd10eae1d5870c83a300cc0e842ef9cfa45dc01ec44f1dcd00ce70c8057007a3b0c730854700be39441d3803306760bbc1f18ee70e6a0da4179842f1dd90f8e1d3809901ce3aa434f875b0e12100408883ab89f20582177c3a700660af417783ab0e610cee1f1847681cf039c73e80dd1cc10bf61d38d4681cf039c6e182fd06761f1477542fd85fa3bb219dc44f0b2a112c7738ee51dde28f419d91770a0241343ad91bd07d211ee76e85dd08ef07dc77844759ffa3862238d04d0f2511b62ca8eec88b70f74774441388b239f21e8c4010eb641348bb43aba04245da1c1c44f1dd90c360768e6085fb03ac73042cf82321e9483b42838cc23b8a12fc0611dc9074686b8edc8383370c1a48ee6835f1ecc0e481fd1db5063e2238eee82eb3bbc086c44b1cf9039e0748e6081cb18542d8865e816302c408680e513d102c60ba80b1031e06e407382090d1d063e086825e82eb11ec086c0b101ce03940868477218a0eaa086c0e7016207142608649021a083c141868f052e07043928c7f19ae4484889410d81ce087405880e5031e1c7422d40e7821a02c40e280e702ea0a140728291043611d41078a7d0372172477b81fd1e2105d608680e508d9043607280b1038a086c08680b101ca26c410481c5038202bc0ba8bec821b06bc086847b015e0e0c2c1841305fa15ec25b41af835e0744086825f0af6139416782fd0b0614b2167c0bd0ee507460588209061a04340e2864301ca086c0dc81750ce2346c0e883d113f907462c1847c82eb18a410f825b02ea3bd20d7c10d01ca27a405785830b3e2e3c12d81ae831f03944ef410d821a02c4072818f041219240e8818123e229c416782970e4a31fc29941d1816203940c7820914ea11c40e882110e5242e2299c0e5031e02c453a8d0508e1039605780e488b706e413643d18b0a116a072cce11c3627f4002857b01ca384c2c183d084db1724323864904da478c36f85ef0fae0c02296cc0109962f4a272cc0709962f6225bcadb09962bba1d5cadd09962bc212fcbdf09963032073ca3f0996290a058c30d096e02c41d580e704b2097c30685ff02ea0864651425f861a02c407383ab0c76092412f8219194607e486a8c12896f097c32484b70b0a2e9c310877307060a2427280f5214e1b7c3eb830113f91396260830d0756039c03d8130896f039c124825f08fb02bc1e8441388fa2b62073c0e704bf02c464e825f01610eae05884e509822e2c321810d0cda338c44c8a90821b02bc70d40b181620eac08643d197ae132c60243ab861a02bc70d85c117da190c912438395c2132c57a410d8162039e0578a150996289a058c0b122463ed44d688570c920eac14190d10e463d2c820860e81630f44186810d049219241c1841301622e3c22d8a450c42039c265821312622f4a073c621049219241098931180102c6209858313d202c426586490aea161c5ed80e70a76054c7ba84eb1fc102c6209858313d20c3408684c1070611ec141821d00f6041424d81110c8a19243108c0d0a6602c439190b9222a15d410381491812328c8af8a9b0c4a352c0fc86ee81633d2c84185fb0cca199c2a780b10baa1eba209c30d021a0e0c12484750b06104a236ca530996295a1c1c07b020a190c31491f1043e096c0c2887b020e0e3c29642cf850611c20c7cb1913922c72086c46d11322a442df810d195615ec25b410d91322a4467e8643061a043445b8ca1031e0b3c1c148b788520c32086c899021a2a420c7c31500ee063c5034471916e11c456648b789962b2244cc58308d91c76144828708ed1bbe0fe856a88b72f542658c0287a3282c22d82490b060f4231dc1f703fa328a307ca23099628421d5c9d70996276a186c30d15a2160c5dc430d861a260c2de84c10c1e40444c786430755183e2c58bb8861b24943078947050e18843248bb904263fd42e4830c8c1f183c05e90108c1f2ee4307858315a1183e4c789830c1e0bf62de86290c8632ac29b82fd2111183e5dc857b1329158631286388a9724348f4449996ba1c72211c5b309310b161628afe87030e042ce42c581ca2d3414285610302108c4de82c51466060c60a899718c62f7430b8c21127e13443078bb68847044431d854b11321c943778a331842108c7ce8c148ddf226439286ef0c762edc0728b4d04ea08242dd806f03aa06e460f489981ca2d34142827521a2308231dcc130c76108c519463b8ac206040728b4d04ea490c0c18725182a22dc5ee8dff0b5e307a211c0e5169a0a1413a8c2121a21c945398bdd084637fa2b0c2c5146603945a6820924861c9437781d1183d1416690918a81df053407744238b52307a072c0e5058b0924609418789861412072cc2101ca302c0c38bb7146615844de806f058a0014491814d08463054182863b01060584630463b87de06042aa44238c2a252a0c3c423058a15840c342c58ac226f40728c0b099e28cc13f863b153e2f7430b8c210b6a0b1457f44239842160c60a439b8cee02fc0a68d9a858b188414485cd18e503960029179182a) (ReplayFast.packedGroup 6 0x39c1f6847081cf0cd4777831500c2039a18ac335059614447cc849b095a0c5468c8eea862b398400683f107c20c5473e86ab07fe14041898ea91c32049441a4315866a113c18f8c3b007e0c52288c33507620ef47758e1901320f841898e7d00c20c7a189c0631cc2003405481451105039e6e183ed066a3984016800d1d220c4c1ce83b1077a3bac18f8e19013239f408b80e700e50c4e57282cb1f32353c17183150626195c0228cfa856b02bc15a43ed866a111c77683591dd63dc41d884b31df2102a1c1ce61022e02ac348869300a241cc1c180fe87d7147c20743839cc2045c09f8ee303f607d41c143e99cc202a408c8031001a1d9c83b404f809e370c1b8840c809f0fa47738e61009e026c1f586910d2e408433e83ed0222046470c9145232612cc772833d147a1e4a1f6c40f001a13e4287815702763bba1f5c09b1cc200b40068055066a10321f4cee7029239840068e910156044c09a83e91b8600b404d83eb0dce1b9434a902500aa03fc0aa833c87d7052477383e91b86026c730802d1d2204d4089800d02ae13e4205833500aa1a5411e43e99d220dc48a3840b1dde145c0a08e19007604b403f40979cc2044c055800d1dda025c3af8dc303923b92141ce61073a0edc65e8e18847b3984368823d05063b740f881f523e90a0e73080ab026a1b4407f849b05063bc41f48f971dcd0fa609a8065009a0fb46fb4283801a07dc1018edd01123b8a0e4c2cb007e0db468a40979cc204d48f38eeb012e026c8a786b51dde3b9422c8f711dce126c1a3912c812f04d473080ab1cfa025c6e1809b0f161ad43688ee501fe055624d8f70812f39f473080ab001a3fa4772875f07d21aca044c0a102a901c627c8e6100621444754851f012e02240a381451dc639f40fd81f501663b6c76e81c90506470403842839dda1a7c8269157200a3b9204bceed00c60fac04b8edd03ee07d414143eb87d601348278683209a126c8ab8f711dc9144603183eb009a3984006813b012a04643b141419cc2018c1f5804d09f200340a0811709ca3bb428f8ea9012a1d8a272ce6101560fac00687af09363dc4772915720921d7a23dc405237a11ea23bc4771db912de1b4805e895f426470c44999ece43ec5ad44839b863d9c3499007191900be01791ca88fb19fc057848288e301846e1445b877a3ba41ee833506c6370c04f83cb0dd61d5a1f4d02f1e990f3e7f48dc287970e741de845b08010e0e76d88e31db90dce1af840c863f3bac6e1835907060d0a186cfe91dc9089689780930f51077e6e1800d225e43646c08c911c3105d6810902f0642005484640e790323d32004c31f1b860034826869500aa002486c870103ee157a070c6970cfe11fa06fcf67073e0afc66c869280f346742404075868e00ce03a912e802f33a473e400d802e370c11280e71d5200cc775851f082200cc775836b1dca0d94773800d1c32005c6e1809300c606d476e81f51dc607dc7788e611226037c0a38174802f00cc77587c500663bac0738ea9002e14547778eed1fd23b9402f83671dce455c39e867b200239848a18ec2802f39840198eeb01ce3aa40b0801709d2103a00bc0331dd63fa40738ea91dda038473e8161184a0594772800d1c3204c40598caf1fae488c235849b08420cd41b38ca91dce33bc00b8ee8801b00cc77581df1cc20c341ce8079076e0f1c7748ee5057e00346e190991f160cd41b38eed1dce0f948a5873120420c82006c0331dd60c341db8ee907960e740738ea903be04947488e61015604a40888cf701be03b473e8eed21020fa422587bd1dde3b741f3849f013a0032141c2831de10c361868033081e3baa186c0e71d5239840198eeb0a3e3bb407681e283bf00cc77580e71d523ff46e181610a3e0892019c03303be078e7fe8dc283bf078c0ef80e71d52058428c8225861a3bb20f1c1df01ce3aa40af837309f2077c1128ee707be00cc1f880e71d5233dc1e78dc30686027c0f1808300fa0e7402184011dca11c43ad41e399ee039c754803303be0dcc1e7866f03ca34fc0f18cc2879f1fbc632905c86e7039c754816103bf089477383df009a00cc1f880e71d5204940948e611d220dcc6e18343013e037c0768e7d1dda077c0b283e9079e3b9415e832100ca1a121f4c14108963bba1e7ccf7079e1ef486c41df8066039c7548e6106e6370c0768eed025233dc290865903be3b941e7c0430e420f3c42f8cc283bf00cc0738ea9024a3a4473083731b8603b477685111dde148427c81df1dd2127c5b341df99ee039c7548033025219641b98dc3013e39840928e91015604441128ee707be01341e081df16463b6c661868103ea3b8a1b9cffd006508960198ffd1cc208946e1434183ea4362112c0df01da0e0c73e4033844a39f40198eed01c23982135c6611de100ce0198ee5044a39f42ca8dc301be3982112c0331dca089406d801b1cc20d042278eed01da09ac6e143419c3208941b9833b01323b9c0268e61195e3a4408b80db014e07d4771868103e23b6a112c37303ea38640198ee507d204447308031126e3d6411283410592113c24c8eed007e03b46e143419dce0d044138ee91b46456c01f8d8087d3039c1d5cea922c2057a1b9c0331dca034486c426786e6099a0e8c099196a01ca019c033066a0d3c02f8dc28067386401981d103ea))) (q (q (ReplayFast.packedGroup 6 0x398477683bd1dca10bc727899880fb3984776803f1c32025c1de8ee5085e00dc1db8eeb06960e740458e9101560034067807d02221d7c35d86a705e6150c3e48230819f3984776800d0076120a04bcd63012e3b9416b8e6101163a44055803f1c323bb40068cf700fe04443af86b300a2033c7548129072e10a416c849b01fe04f409f8e7d1dc6093406d40cf9cc23bb40458e91015600343af86b701cd025e01f83151c31022e0458eef0966025c088810a812f025c7758eed007e38640458eef096612c47728e61001a033c73e80a90ebe1acc81091551bea3b9a067c08b07c63bba045c0971dd600fc70c8eed019e05540928ea90116058c77283bd0729058e05184fd001a04ec0ab86e70d6e1b8c73091b70016003c3c44155819e00fc70c837f012e3bac0848eed09fa13ac73087ef077a0efc7728e4f085e2644292866b022f266c2c58998819f00fc70c837f012e3bac0848eed09fa0f84730800d02221fbc1ce83bd1dca10bc1a580cf080245cc3ad40cf812e3bac01f8e19022202940678edc8213370c04f8070812f00fc70c83b7012e04440844097807e38641db80970213358c03f4097807e386404b8eef076e3bb40928ea9072a022e27f8e61001a0aec16582d11dca3b9c21783390115025e2598ffe807f3bb4730806b006200fc7548095023205cc00a8eef012e3a442598f711dca10bc0848e7d201213e46774109a29a201c6774097807e3aa47308119002a3bb4055813501ce1adc8db80971dca1b947b8902523f9039e373823c807f3bb4730800d007e370c04980e71dce0d1c89781091d22045c35a8383002a05547724109807e370c0068eed01ce3b9c1a3912f0d2e19fc349867b0d2240841bf81631dde398425981091ee23b9421782bd064a12042b98e2e82130dfc01f81631dde12cc6e18eed01ce3b9c1a380931dd60054088914d09ee072c73e40e786fe00fc0b18eef1b863bb40738df51d21039e16880931cc2045c35a83ed01ce3b9201fc03f0212046e1b3805e821300fc7308eeb002a044408b8e91021239f408d8df51ddd046e04c83e1062500fe773811b1dda3984006805b007e3b9461e91ac82373b9c7768e61001a0cd40d783f103923b94217811b1cfa074477791570e7a1d04803867f15f6120474880bd195d074628a87ad02c2190461280af1205046e77382bd1cc210bc0a48031001a33d405481d102361a2c0478200823710bc018873d0e8219ec803867f05da1d7c23f84cd0752046c28441d1a2ea3e4c8ab41af9dce3bb4730800d1dd6005404c8111022e3a440848e7d039633bc77784fd035d072e730800d09f206bc77784b306ea34b20d7c0a907be051459f8f270eae1da42bb8404821345340af816101660424623417386fe058c73080311dda003404a813b023213fc3c7801502ae0e740e486e71dca41348ab8ee706ce10320b1cdc3012601c20a3c3b723360d9c6e1809d1dba1c3c6c040719dd23bb40388eeb09fa370c1ac800d1cc200b402a847d0d2d05066e18eed1dd60d64730800d005a015434c86a909fa0f8423d40719dda370c038840f1cc200b40068cf7073a0edc1d983b1076a38647728353044a044408c8ea902c61ef41548edd1dc606bc13540719dda39846e1800d00e2101c1d88e4f1dca03861a98073885e23a2038cdc300e6346486c8d8106be1c3c7738e1900e20504748407389f23bb4730802d001a3b941a9842f01c20152022c7831d2100560e890d903a2398403980a91cfa0c7c0e88dc3002a072c0228e6100e602ac748800b014e3bac04c8031001a0894897839d07421a5477482cb1b460e4c0b98eef1db60f840fa8ee3028e46fa120c5dd0bc611da0e8c0150396011402b41cb802a03440e58dc31cc201cc0548e7d001a0c7c1204073802a3bac7308031001a0bbc77682fd067e01cc6e18b35225d072e0358cc303e2072a039c01523760bf400a82cb15763bac77383df002a0bbc77682fd067e0264730803100e6074434f904d064e178c2af83ff83ee3b7219fc33f01ce3b9a17ec2ef1dda00547758e610062003477483a105fa370c1ff833500c10ffe00a800d1cc200c47758eed1dd20e8417e8dc3104e46ec77342fd86b20892177ceeb01323984018800d05de370c17e8ee90e761a8a17ec0fd00290bbe2ca80159dd63984018800d1dca1c2434f904d0d6e00541a582ee802b3bac77287090d3e1adc826800d1cc200c400a82ef9dda030473080a905dd0056384869f0d6e0264217875f002a0bf21f6ce61006200348978225073a3e641c9849b07063a42190ce61001a113c8ac8e7c862b0ef4165810718a903f6165800d00c603f419a836106de0dac7738dc314ba3bac04f912f07be0024348875b20420c8419380150abe0fb473e844b07fe3bba07ece61001a03f40738447089e3bbc73e81451cf23e4434b912f0b2a370a07ec0fd1dd60ec402787bf1d5103f623882cb1dce0c5404c800d1cc200c402a86990d520f7c3489021064200541f68e7d08963bbc026806301fa0ffe10183fe81fb3b9c1ef800d1cc200c404c80550d2201340318ef101fa0ffe6fc8ee281fb003473080310132015434c86a90d2a07d476e823509de03f21f6c00d0daa3e441ef8e611e9a464468b8e911dc63bbc1c9820303ea0e7477886751db90c561f88ee7067e11b41a140e7866a) (ReplayFast.packedGroup 6 0x3bac1b38fe91dca1164018ce611dda10bc0158ee9001a39f4054909902123862009ceed06ba370c7f483511dc9002e0388eed00160d746e18013011e026470c401380e23bb4005835d1b860c340388eed00160d746e18eef06723b9c04c8e1908b20fa473e400b80f23b8c09c80711dda00ac77480691cc204fc0058ef10062004c777804d1dce0124209403181420ffa009c00b1de201e4771813900e23bb40158ee900d23984006904f0dd61cd437180131c3200ec018811100fe0e740fb8edd052a056c27c850300b63bac7b7836d1dce452c7724031827200ac77480690dd61b8c0098e19209e1cd4006876301121dfc27c8edd1dd610441b680971dc9004e09c8e61001a046404483fe801701e4771813900e23bb40158ee900d239840058ee5002638640188095011e033c1e780470219033e73080131c32025403c8ee3027201c47768eef00563ba403480cf1b86011c1a3904f1dce1e2c20940cf866a002c12f401380163b940388eed0026033c1ac83471dd63b9c1e38372802701e4771813900e23bb40158ee900d23984009813f9b86011c016809b021b3fb48e5401380163b9403c8ee300e23bb47778cf700263b9c026810d1dd61ce41e3836d23ae144c205410d827200ac7748069001a028c28187d30ec61aa4061c111079620d2009c3632131002e03c8ee3027201c4776802b1dd201a4730800d05b610bc0178dc300260124005804d1cfa3b9c0848e190132030c1ce839f0fde3bac612836710a5030e0158ee9057e398401b800d05da1cc439b86e902de0e1c061849b0222044c7088e9082130e943c6401380563ba403480711dda01e47718139005e370c73080130132386404a83a5232e316a009c02b1dd201a40388eed00f23b8c09c802f1b86398421782db1dde004c051809501423bac70c8edd00761d3404b87312042229c773836701aa14347618559088646aa04bc02b1dd20afc730842f006e38bc1768547073a1c3c761401380563ba40348139005e370c15f8e61085e00dc006904f18b6232435b873520c61b8c176839d074a386401d87ef22fe04440e280890ebe3b740098c29037a3b6a017c04706a6026c7f6802e80f301c4776802b1dd207ec76d80971dca0afc03c8dc3008e0d4c04d802f0d221a5437482031de246fc1c68135026e126c7488fef1cf901e603c82031de103fe0558e9080f3025c03c81fb00e207d476e8edb00563ba42cc8eed1dca0d442ef80ff1dce0d9c0d140ff914e15743a1409780f20f3c0388eed06ba3984016807903f63b6c0388eed23961a4c83980971c32046447181f51db9025e34990070d221bcc730802d03f63b6c0158ee9001a1ce48c98203038a044477881bd0026030203cc0711dda00ac7748e61001a3bac04780a30a0638641018ef100f2370c016849906b2472c7598ee50d221a642f080430de61aa476e83cb010230a438781c51db63b0c0b481bc80f301c47768eeb011e38641018ef10132028c28180791dce00ac77482c10bba0c8c826875b236101e61018ef100563ba407e81fb03ea3b6c76e82350bc21d743db869d1dca175c16483630f2101c6777844700f201c404b808f095e0d0a07ec02b01cf080c0fd8c9a812f3bbc03c8cfe80e301c4777408f9cc2046400a407d812a026c5d78e1880e3111c773802b1dd201c47304079888e3b9c0158ee91cc20cd4038c44b22a6025c73e404f8cf21a64354858322d900fe2878365082100ae01f802b00fa063a015c0791c3200ac7548e61023200540388ee5006e00fc006804f073a1f146e1833d044901f60158ea9027601e470c8e610232005404a803f001a0d9422783211cfa1afc167907309f20a0c205407980f20edc775802b1d52023c777850107c2028c1ce80711dca003403e86910eae3d9c20080cf9b86026619a9098811f023c7738447007d023e0478079076e3bac0388ee5066e0f7c0158ea9014600fc006844b1cfa04dc1ea408f80f20edc77580711dca0cdc1ef802b1d52028c1ce8eef0a020f4203cc0791dd600ac75480711dca00fc730808f088e112c7738e7d07be0cdc3c980979f2641da047c02b1d5201e477580a300e23b940068eef02761404047815702221fbc6e18f6700fa1a42047c07d0dc501e60158ea9007e013c1b2919a805700fc0158e1900f20edc1f5407980f23baa045cdc3013e011c1a08ee30286436419d81f1237e3b6a03cc0711dca003403e86911ece01e46e1407d80e23b9401f9021205e45dc773844706423bba03cc475005701c4772803f005601e477387c51dd6005404c83a722ee0f7c19b8111209a1d6c6ba816080f300ac25b803e805701ac0388ee5007e00346e180930056111c77783211f221a5c869402b9b8601c4772803f1cc20034773833d00561a44810902f0f26023c51e8e79021901c601f831501fa386201fc03f1c323ff403e8eef01163a4401f8e191dda0dfc6e1807102123bac1db81471dce0d1c03c8111232a139203cce61001a464c0578ee5085e01e48ab407d812e00fc70c807d00f6398477683bd1dca10bc01b83b71dd60d2c1e083bf073a022c74880ab001a033c76180e70ebe1aec353854705e5039e7308cf701cd033e04b803f1c3201f403d8e6107820efc0458e9119ee324406780e7822634fc75440cf9dba00fc70c8097076e3bac2f1807d00f6)) (q (ReplayFast.packedGroup 6 0x3ba41d08e19008600340058dc3013e34dc74883dd08b2005a019c00d0016370c00a83351cc200b400080311dca0d7c775809f00aa1a64354802b1dd20f741208402806300bc7768015066a39840058dc3005a0024754802b1dd2003467b842f01be3bac0d98ec300621a4c89781df1c3243643dd870f04162232018ce61005e3bb4217800d0016370c0158ee9057e0054016833503663b0c0048ea90cf6401c176839d074a38647478111024a03fc3af402f802a0cd40058dc3000200ac774800d06ca0d847758ee5013e3d9c1cf82bf009d00560058dc300123aa400a8ee5005e0d4c1a780331dd900be0178eef002a3b940058dc300020024754800d00620c847c886971ece00ce8988eea806300547728e61001a3bb461e8072805f0054772800b1b860004730800d088e114c776843f01c1006605785cc802b002c6e1800100563ba400a8eeb003239f40178e19012600c41ae8eed007e3bbc1f38312806339840058dc3001a44bc348902f23220d04771402f878e103200cc0010016116400c822103ee436200cc00b06810056730800b1b8600b4000802b1dd200341ee809f06b6015434c86a9002a39f422c844f08f63bbc27e8eec802b00340058dc306b63984016809f00aa1a54045400b800246ec00a8eed00163bac0158ee91cc200347728037057e0d2c1cf842f05da1cdc33f80af0901005625b800080271cdc0b780c48017046c000c02b1dd239840068ee707ca00040058111002600547f48ee50f8a3bb4612842f0d161cf431f900712061d7c05e88fa802b3b9c6e183491cc200b4005811100563ba477382c100123aa400680330e26386480381250089004e009800b00123aa408880151c3204a409283350686415402c40138016044400a8e191dd6004c04f81e2802700ac7748ee722a61d1434c800b0222005470c8e61001a44340f1400b80021cfc00483aa80033b9c0158ee905820f9473e800100260ca48578ee700563ba416083e51cfa0004009832900161afc6b583890ba23bc2005c02b1dd23b9c73e80010026454c19a82c107ca002c73080a9009a01a400691911dc60354761803501fa0e243a585d302d207ec76d40139cc200ac77482c107ca003439e87411ad63e441c4919101ce3b8a005ce7d1dce00ac7748e61001a370c01681c10032454a000ce611cfa00ac7748ee707ca00341ce80011dd6002c77283a51c32004c6e1833d006e1e4c00cc7410e8a3e4434c91091cf1004e73080a900563ba41f280091d52003401d87ef1a6e3e2c0888e911dda04f419c875f02ea1aca005ce7d00023bac1ce8ee700123aa40058e190026370c1b6802f1dde051400c402f8a2a102a00cc0131b8616547768e6100563ba40068e790d8e1d141a29152802700ac774800d002601d4776401380120064754400b9cfa0004775839d00563ba477383e500123aa4730800d19ee464c0928e91027a002c76e8fe91b8600b404e80131dda00661b587be80270d1c02a81750d21002e8c980430e9a1eea000c39d1cc202a40158ee91dce0b0402680091d5201a400683a1073e3864772804318aa34dc748813d0016027c0528dc31dba16540ed81e11dda3b6c761800102d20062005c13d1dce00ac774800b0e0e1a92005c13d1cc2003473c4009805e023c70c80090016011c5d7400b801600bc7758501014600ac77483e7027601a4730800d0ec604440898e91005e3bac051802b1dd2002c1f3813b00d2398400687cd00e239f2004c00b005e3bac28080a300563ba41f38e61001a0cd40048ee700263b9401b82bf073e12642008dc30eb60da439a91491dd9004e0048ee7066a00bc0478e1900163bac280813b00563ba40348e6106c20d8c7768dc3008e004c22d803080130cd4017808f1c32002c7758501014604ec0158ee9001a0b0401e8ee500123bb49068741209a19f43ad80c30efd00f60158ee90582002c0178eeb0a02028c1f3839f08021d6c826920c80130cd4017808f1c32002c7758501014604ec006836f00121b9c3ad80c302ad00c60888834805f002c09d802b1dd23984006803d1dca00dc0178031066a0dc41b28dc31dce026c02a86950d4900c6017803d1dca002c0158ee91cc200c470c83a5197a1a7c839870700f20c847734031805e00f40188ee700fa354419e4031805e00ac774800b07ce04ec034844f064239f47c8804900620e1203ec00b027600ac774807d19e21a9203cc02b1dd2002c1f3813b00d2013403e8c5a80e302a4441403181362eba017ceed007a3b940158ee91cc210bc00580711d2201fc03483e7027600bc6e1803100f2126c7088c2506a20034474407f80563ba4034803d1dca002c1f3813b005e370c730842f057e003419a83670e3e3b9a03cc03d1dca002c7768e61085e13fc00680790ed201fc19a847e80ff3bb40158ee9001600f477283e7057e13cc3be8d6b058e0e1a03cc02b1dd2002c3bd84f280e302ac089849f236e34348a8403d801600f473e8e61015201c419a802b1dd20f9c09d8069001a220c04d8470807b01c47f48dc306ba0d2401e8eec80e30f3c0158ee9001639840068047005a026c02a8c4f0d21004e01691cb2046098a005c02b1dd2398477780711dda002c1f283dd1dce3bac00980791b8600b48e58691205e116483b8e7c80f33bbc038802b1dd2002c1f28ee707ba) (q (ReplayFast.packedGroup 6 0x22520bdc17310060194033827904e608748b0882482eb0584337806500d21b144678e8310f105ce0b9816109c601a40318099119a21b4432889302f613442d6874f075e0b9c444892b23aa3f942b1417382ea0a040b0815d00d2018c0338817112616bc0bd86fd0f42225410685c91ae2074c0b9861f0bca18640c0888905360fc41cc417b80d2019c3568c31112905d60b08c2d04b22094449862100d2019c44a8d71051220e20b9c5af00c6019c0c188d51872074a0b0c16102e6338443c806500d21c1436287d509da458441291c5107105ce670888082c333840b0416f98fa30c20b5c06900c6019c5248c2b186105860b0880300d2019c3e8886d0162225430b8893027a30c435c865b0b062224124881704ee20e20b0c88102c2205c0b4c89502d2160c4444169912a46142bd829a82c730c4449416182c216d444a416184fe133c032806302c221b430b864b0d9e048405f87e682c30014267806500c613643f3814d023e1b3c3258615156622220adc0bd1f6a0b120abc2751759051e203922e8287050400281410286016405784e71f960984633829114c234d40ab814702ca20ba0abc4e71f96319c33891b2828f139c20c8c670282055c55a414389ce3f2c20c8d5b05fe354a0a0c48717520c1461b8c670112304c27b845c81b302bc0a0405980b2121c3cb824b043e18bc20c909b02862ea49248fc50cae194418380d916aa051a0abc3171ab5016612580591aa5055632191db02da3fdc014405b80b605b20a3c5410eaa00740be414385ee2ea206cc01b01b2050c242862f084a4064113876b045d036606c84850c5e10945d19161028e122c0a184870336123c80c85c1117e085a0a3c0d9084a040424290191f52050e0068023003600842a68a0282830ac4155413f8c3a160c2a5413d8afa092460b413b827615d42bd891a8277245c2c18920827336240d38d86814b02945b8846f16c104a646f82131235049e0d1820d20b501ce13b80728237063411541159932461a089cfc1046d043613a91fe81ff09f43a4829e81fb083407e80fe821304240d381b11d4d042675281ab1d4503fe44b88af029e22ca07ec451160224b2077c657024d039e30a874681bf037c469858311ad037e46b80df0b1a002403e40df91ae162c46c407d91de037c458807d01ce2304002801711b5039e47981a301be22c4106857b0b060974476807f043614dc12d87b51a3e417a070c18d23e1037e0d180cf0af623b2068d1850b0601fa067c0c3018b461403f40c38b06068a01fc5af007d02ae1449026814b11e4239802a8147131c5c140178c42005a050c0bf01dd027e8008cfa813b134421a4099a2c21b3204bc4e70839023e13d808e812709d4913408f8b6a268a045cab10a8902267e586551c0d01fe03f8089157e09d414281a314d2354c310821d16f2022c0478b6f0b2e02c45af86330c96462c3978c7320de1bd436f821502a6173c11d87151c89023e11f8d52811729a45bc8979011608fc5b7408b84ea0a14658879f029e0c3c9138b5e81133ed405e8b7c810715ec0d1407f800a2c3a03ec5c9034501e62f38ff4806342d486d803080eb0be465540738b6a19da038d01b04f6356439240558426068a027c055009e33845574033834200ca027c04f00aa09244ed807504120a4c44e807900e6290c03886010056185c7b9407980e202c421e8797113d01ce03980bd15e901d62da8af280e737b4038caf30b1a2af202cc48920a5013e0278aec80ab02bc57a404f8b062bca026c28516a50126092815e808f0c0c7c040458426469a021d11b0aa500fe0dc8630807b278414289f2807726a418c4037800a137c2488fe711a100d60dc826d02fd00ce0cc8000806310544e7402f89c22622015cbcf005628342c18bc90b7e063467d802e805700ac0578bd080572f3c0158b25193200be2bd8bca80572f3c0158a79218a2f32015cad7005602f45e8402b979e083c14981c50162096c10d8d1d2479005e13d8209050e3fd200ac5af03720874571400d963e00340048018801b003400b85d90029005e00681f703e636aa00ac015036a06c46df40159ba606cc76a400da00200341b78363125e08ba006d0010aa9002e05782c4801306ec3298009200203442ac40098012123c11f83790606103c1bd4009891e06ec32a86270012002c0b582e31bda32ba005c009065606ec3298627091e002c2308f87084a3da42a9400b8016123c0dd86531f2e18fc22a8fef1bda003430682290aa500360dd866d091e189c42482c3047e110432a864d0c22036c00d88bd045e0924807846f0a9a473c0418167022a0a2a005c48f0376194c1978f970012189c424866d0c7e08fc12d8291001a0924005821b06c63a0437d400d84b60a442ec80b102ce0034251856919a23af475f80150bb615ec3978b48802b2fec2768c0c801b059c12d82910bb202c40068f470a96334475d8eb91d7e164419881bf0e5e41fa006c25b052217642e481671e623cbc75f857b0df213fc487400b8c7e096c32a86530cda08fc2a8900f1f0d0026004818d0376123c31f86270cda1934229800908ae0cbc12d817b03860a4410d85d9040900260dd8653220d000600080091ddd00060188ee5000200541af8eeb0016370c04f802f028100260048ea900660e740188ee5000200541af8eeb0056) (ReplayFast.packedGroup 6 0x233c633886881cb01a40338faf02d60394618852a81cb003c01b884b10ea221413e84c901ca22420b5c7790dbe00dc0328067031e01a403385a502d50586070808700d2019c3fb81610eea1ae43ff8c31100105860b1800f010e1fd40328069119e1fcc092c4df1f9503860078087006e019403481250fe21fd438281610eea1fac35c8163010e03843fc88d50ffd0496007803700ca01a4092827d10861c143ba86b9109600dc034806711aa1694423816ba30a0a6a092c4cf001e00dc032806900c6049442187050ef21b3c08f814d0fbd0496267800f02c6019403480671272053c36b86bd1f5e1cac382812501c221c46878874824b049414c40138c2a1132008c6151ad1003e0078891001e00dc008806500ce20dc589884c8023003c03480670e321ae446a85a505364614443400f810e01a4033800f00221ffc0b78012802301940348067099e004449c86dd0dae1ae48418c31162620ca008c03702c601a40338829109609e42ce8d0f051206f40708846801f01a4033800f18621e6c3cc86b90d9e1b7c36080110026000c0b54013810e00dc03280670fda2c4c3f840118022058c0438173006e20f45558844802301a40338c310f361b7c0b1808702e60194589804f155620aa007c03702c6021c0b9806500ce1ffc419884b10fa2c4c38c86df0d621f5c873829b216621640078aab10c1003e034806309aa4392001c5a90022003c001806500d2018c033827d09aa22ac5bf8a411a1e048408f83f90296004c178416b806e021c0b1816b03ba21120b4c84d02c600dc2c6883b0012160c4234163810e200c0b184cf09a605ec4404163806e213c44a8087100609f4032806300ce05a440b808f0e061af40b1416982d2224a0bac2131ee505a601b884f112a021c401827d00d2019c2d481691a22197a0b4c037109e01a40338087100609f468788890c2e29cc4364163823e052c3f3408782d21bf4356808700d2019c0b1889482d3021c0b48817006e213c031806702e905a6043816882f7319c4364175811e2252043c037047e021a0b0c28700ca01a438290dd22750496143881e810f3ed40b0817b00d2019c148817d010e202440d82871dfe20dc10781f11e15021e0bd816102fa0a44032806900c6019c58982850e321b7c7508e311a8208443eb81251cde3ae404391c5033605d2043c06500ce2c4c38d86c500d213ac04388210e0a419440f408789d601940338b130e361b1438c82110e2e1bd4142811100d2188404388110e0a41944074087843a021c001806300ce023c0bf80b109f610ac4ac417f82fe22420bec06500d2202c4148845103a09dc14490a70e361b7c36287d70e0a3f2442184eb20c905860bd806502fa13ac7da8161101620a440e8277214e336c8e241619f6a05f4275817b00ca018c033817502c22c4c88287190c4208440cdc08f104505d6032806702ea20220bec17b02fa019c0d781bf0336018c71081251d5a070441481530fb9070603381bf035e07047da8291103a0a2478041c182f606fc0cd806300ce06bc71081251d5a070414281d08383204440581530fb106fe0bd806500ce06fc408880b10122c4c63f872523f21f620dfc1bf00d2018c03381c1105220dc04786fd1e961ab47f18832838305ec0be81bf00ca019c13b827118fe1c9438c86b904221b7c0e181c103910746032806704ee09c463f81cb8e4a490a0e4c06300ce2244047884a838701a403384fb05322134618884a838301a403385af0b4617a432541bf837e3ed40de41bf850e430a0dec81d050a206a0d7c19b02f642ac1c584b50c4e38b20cdc17b0336070c0128c528337066c03380651d3245c40bd8fb104363a5c74985e1102a0824426419b80ca019c8b88fb11d2e080c74a81f70336178c749417d80ca018c0338845009e204458987190422023c43f417b80d205ec03181af00ce38740be81fd1c7505f60d7806900c605ec0338e1d03f638c40df817c82f705ec0d781bd071645c20dec17b03fa07ec1c581bf035e01940318e09037a382a0dfc17b09ed06f63308e0282fb198471c417b82f606bc0be84dd026105f6321863b020a17046fe8a2f02fa12d41c781070c6a07b47c7923282fb01a40318e311c76198432e817d0b92066e0df884c82fb01940338833220a212a0bdc597035e01940318067037a07040bd8e0103f605f4701417b8b2e06f40e081af00d2018c033817b1c3a07ec718817d82fa066c0df41c181620194033885d009e00ac43f85b304ea2c4c30b8770837b21340de8844837f0a1441b41bd833620f20d5c843162620b20bdce3d19de12d40d58e0d02f506be03d806900ce06bc0be84cd03362134448883704ea343c1248886835f01940348067108a21f443f8c310f361b7c589804e835705f41fb84cd00ca01a403180670336213444888370b5a2c4c1d686c10e35066e032806900c6019c524874f210605ac0c7c8331626212a0bec06500d2019c41e886310c230c43cd86df162620aa0bdc85510a221640b581a282eb2014310910482c320a481d881a806f05848f7803682e740642b1403780d2019c4498173112a00dc43681750f3230c201bc16102f622240b9803682f7224c46a879b0dbe05ec41c41738cae193c2d3889302e6200c0b0806900c6019c0be88891256205c44a827f1862083485f417d8b06))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40a9828701960a643918f4b00fe068c82080ff02ce068c0a9829312fa27e4267898d041e01ca07fc08300fa054c14380cb05321c8c7a58f750346410427684eb15862dac91586ca81970a4c5b280cf00a9020e0d1805501a2020a052c5970109020e0d189c7041e299c03f807d14561c9404280cb04f6021433986170112299203fcb8500aa461478f4055814a01fc90f808314d62dc4052807f000a2c4402a80ff050e18543cf814312f503fe14386150c42020c04289f704f616e4066881316d10156058808314d600145888287014a01fc30a921f00aa09d4560405580aa3daa072c6150b7225d2052c085014a19547e5808314d602143368b11050e068c0588b610c2e24fc12489f6814b00140428e0701062c440d1807d01062d8430b80b114d60a1c04286270c422dc40468153014a1fec27584ed16d20c44151897b08462d5a025c04b04c903561079136819702c42cb8942811b02342df80bc818708743d5408d811a02f6061807e811b00145b285bd0436049c046801d000a10240d185a714760a446908f0d017a3dac58383fb161902f604289730b2e02c2046c23f010b02bc0028b17010a09d45634085803a29bc0d18005162e084c79a8b8680c306dc29a405d80ba2c242c68b2a80bb02bc5968009164e160c59540038006032a02dc0030ba5007669d80d5000a00740d1858300fe063410d812707e606240c8821f1f76096c0bf90ec804316c430a821301fd007600e80bd004203947dd40218a6e0082012d095045d00860cf9128803b00740128061059218bc10f817b004221ec1174021859201840bd90ff0036087c1998537155201640bf8ca6803b0094164801d0a7e0cca00ec02100c218bc10f801d08aa0554308401d843e007465b89c51f2e023200ec05b003a3f1c0028c6702cd0076164801c80b72ca4164862f043e0ccc0ce825504b600ee0578036803b008400e803b171900960428025043e007c168805b00520b54734405b810a0b5400f8025043e0174085805b1cd1042e168821f048e0234169408580be0212072c25b1aa502f62bf815a810b0214072825b043e0ccc222817b1ef2354a042c08501ca096c0028acf03510216072825b043e0ccc02f817b010a067c12b845502e502160fa80e50666017c0bd821f010a042c05e811f02be05fc010853f196e043a0afd1d7145d02f60728085000a02f4242879d0262146c0b240bd8216039400282450666017c0bd821f02be17f44e280bc823f0394121805f1afd042e072824300be35fc072825b0322354a05ec2450179021610f8085008208ba042c17d000a0124121833300be05ec12d821f081a34241e483b721fa0214010817f00f6042c3e387cb088e11ac06c811f1b6105fe2248537032505f612d8005040605f42428027008243f20bec95b066505ee83e808c82e721cc6a940bd84b62ca405e803681cb18bc199805f02da039400282dc81cb087c62580e504a105ae185816a82df26dc6028f5115f105ae249831c82d305a40a6814b165d05a646e814f1209058e4848b3682c32fbc8598be4824b083410989e680c716d40a7919f00c5047e0da888a81cb11542b340e1a002079a043c8f11d0d01ce10d8ccc80d301cc3608a4880c71c946894037806e0924031403781be00dc47382851176490c3928c7f1ff2249c5bb8fd50bee3b3c49440658c2e093a01bc063125201c4494803711f2021c45d85bb000a019447a8903124e0f140344065800a021c45d8929041a00dc47c85bb0302062407089030c2e1344032892681c333543fe4087a30a0b142bd8928806f24a40028037123a384c038c57b058900c601883d70f0e2772034c4d10c2e037c45d8b77041a09dc033cd5d16fe1684344903080cb22ec06f8b7704ee3d6a031c91d006f160c494400f8b5219ca001c0af000600dc0b4400380d2000c007827d02c6019403187d90296019c40291670e4a1b6449c811f10221324269880f188a2032033c00300d2058c12d80670c7a2042033c00300d2003c032806712721b5c8418b13101101a6007827d00ca018c033820900d2021c0ea8647023e1af439590c080d301a4007814b0fb6082403180670fca0a1c2da8070810f084439490c080d3003c13e800302c6021c01b806500c6019c3148069041e023c10d82110e520a5c140825b043e3a6c3e6825280d301a40c091f102c501a6007827d02c6021c03180670412073c38186bd168a2b9a007c037010e1fc400187e90412018c03388010b6a01c414287ec800703840078163006e019403481610006211443784c9024a00ac07286db0dae1bd47d784a70952106c27585f10bf2189c244805908c220840648c4081cb0384001800f02c221bc2648037108a09f4032806301ca047a092c86f006e211413e806500d2018c20a876f01cb052c3f0400382c2003c032806900ce03943cd87990dbe1b140b5800302de1324467812504fa30fc68785a9110d04960b18037024a20fa0b7c00f006e019403381aa8007003c0b081630cd603943cc86c502d61b043cd86cf0d72021c0b9803702de210c43b80031542216a0b7c00f02c2058c07287990d8a05ac356803700ca01a426488cf095217ac092883f10d609f42d4865e81cb058c335800f00ca01a403380e502d630c42d2829b0ac221dc24988cf10d505ae032806910ea) (ReplayFast.packedGroup 6 0xbe55182891605005e26d8015802a010c00b8063000a005600a848f0ea2005c04b80bc802f00bc00b80d71782015c2ad801500b60584859804b150a0a1c149848f120e0a440a9846f02ca3aea02dc043005e033c00bc057230a025c02180170b1a287200bc0150112016c143829300ae08fc0589185018a045429b862504f6005c8e885c50e4a15ac0ff8d212051025e004801480b7012c00a8057047e2a0c5459185139616d453b80b10c2e3ccc46240578096015c545857b150d015e02b805b012e092450c409781e2016e2bd805b143a005c2e88bfa80b7092402bc103005f00bc02585831515012e7da8014805f015c02580ad002a0a1c1198543052600bc2e182910436031469190ef00b6025c50e85c91435025e30a818312ea1db45ce81b91595015e02580570c2a0054025802f0b2e02b4143903b12ea13ac0588d730139016e025801700af160c50e404b8b0600bc00a829304660a1c0688b9f00962fac03d84e9038a188430a811115d20a4413a821d013a025c0588bc5091e0394850890b02a611bc02d810d217647b47ba8e3318fe16ac2e2819709d63d0402b87331be103961119222813b161c021404b89d219ac04e804a81af00542cb802e80970a440258f7e81a300bc00a828704660a4c2c1858701e6010c04b8bc505ce034204bc495012e107c7e240d1802a18948568beb073a150c5e281bb065e123c326856d12160b34148846f1e5902b62dc85b11439029623c8042813b01ec2e08407106100560578014811f188414491c5221e1994056823a802b03fc00a8bff230a01c200ac015143e2bac5fe81b917fe172413b808f1d922e84106809d21520d5c2d08d5d0f4640c204eca1f15d62ff40dc808f1d9200bc6218997011a00140c08a610eda2ce200acbff17fa172450f8aeb04ee185c2f48bc7002a0234546408f97fe422c5f9808f0606032a047cbfd0b9200bc8458bf30492287c2da85bd09d2027429886050a7214dc305900d058a2f1c0358aeb23ca185c13b81b90f3627bc36980b1011e3e2459c409da11630d45f9405b8e4a3932028c2e70a920272017c10b19c2042c06880d7005e166c32a909a805f0294028805b0246042c06880d7216600bc08780b1023a41ec058828701ca285c0a7807d143904764e58a55150608243f1814f1fa1043e08f8a8481e32fdc8628bf480b700bc4cf85831349014608580d101e242cc64c812300a226945458b37023a2faa028c0d10282043c08580f119320344859805b073a0714052812502d202c42d8807d00ba2104597805111b9049608580d101e242cc058810f0b6232640918615014a25940ba894881e3042c67080d7821e035c08780f1021e15c408785b10246185402d810b01a202944d08a8704260a1c8748f730f3e13ac6b989aa8247042c12d8f3f01a1043e08580d1005e267c6f6812280b7042c068802f00b6267c5cd810f02472a14081811f8ab632640b08b31023b47ec658872309d63d2c2478ed91ac1043e6708b3117e2084c081855b1f0a0584234851c82072fc42bd8bee80b7016c079c58301e315d45fb40d78aea2cca02dc10b01a242cc1538c99014a016c4c28b1b173e2e640a7807c80b7034408590b3014a016c00986e101ae26745f580211209035e085805b0b06042c06889a523f637b4545405b993241ea028c6150c961b3c31987650dea1b240a6846f017e0474283916b11fe03cc07887b10246051417582e10bf2105c37f869f0d361c1c02d805101ae065c08182890471042e057802f01ff422c5f940d1808600bc2c380cf8b1a2fc2062c12502c500be0628043019e00bc8c2857f17ed033e06580c5805e0634006402f815e00bc0628a1f134e2ffc621820d178e185c2bd82c51c262e840eb80cd83020032062c009005f00bc06280cb131503160178005003a010c2c6821b143a2a2c59b8909018a0a1c4ba82911a4100be057802f019a3df421d82e4819b00bc065898102d61272065c58d008500be0028043005e018e2c68b36805f001410d801d015e00bc031860901961d4c68e4063808616349038bc4805f16f4002801d015e185c06580cd21960a1c54589491396018c0178a82819b185c0668935143a400c66940cd8c2e400c4ba40cb943e2ffc7c1893e818b23f450e40a58196029406280af17e5032e057908b018b03144d280a5018a160c4cf40c599c2029413e80bda0f62cc2052d1d9014a02bc0c680bd04f2259464b89a6817b2ab464b8aea814b029449a827913b1029613b827f12ad0236621801c810b15e42c482c4806311bc018408384ea3b0203fc2f923c101ce26e85c100f60e3c17a83d880ab00dc021801d18ea014c53082911ba9010e042823f003a010a018c4ed0061010e00280bd00e62c3403f8961149e0154046853700862a9c7a88b0b0c8610845c88f7880ff01cc05280b100ba01cc5278b0d00aa28ec0678aa70c2e18844f18b65034616d48378091019a13ac07a9229161501f666f80118dc20042039c07300fa25dc13e80830346084c79a8b7280fb068c02a8073010601f403f80c5050e25d406889f4818b0294058407d810a185c044802a80e7020c143807f00aa021403e8153019601cc062859701621cbc8c28b5e818b01cc041807d02a60a1c02a80cb05321c8c7a58725034641044be84cf01ce0312039c0830526)) (q (ReplayFast.packedGroup 6 0x28408181c1023a03c40e184cb041208740068125050e09ec08882970e4a1c9c3918c7f0dea3d2c04741c18142040c0918617038203c40e1c00d024a09ec33981ca8383028408180af002a003409280b101e20a1408f800d024a09ec10782970e463d2c6b7800b128a0072050c249014106fe08f8163230a06f62bd800a815f02bc07841af829600ea057c123098a185c0068125027a011408f4033815e00ca02bc0af00ad012e057804a805f02bc0174055815e015209ec0af02790136057804c807b02bc01e41ab815e1ee20d4c0af1e11068e0578606833f02bc297419d815e07620cdc0af0799064e05782fa831f02bc8434189815e3dea0bec0af05c902d605780b482f702bc1bb4177815e0e420bac0af038d05ce0578608817302bc05c416f815e29820b6c0af221505ae0578c1682d302bc7bb4163815e15f20b0c0af1571057e0578b4282b702bc5a94159815e2e5a0aac0af177505360578b20828f02bc5de4145815e2eaa0a1c0af138104be057893c824f02bc4df4125815e2d42091c0af17c1047e0578c22823b02bc5514115815e303a087c0af150104360578a14821702bc51c4105815e27ca081c0af146d03fe0578c1081e702bc54a40f1815e2c0a06bc0af15a5034605789e0819f02bc58240c7815e2932056c0af15c102ae0578aa4814702bc4b84097815e257a048c0af129d01c60578be2806f02bc735400d815e025c0069185015e00da006c0af146e001400689bf0142310c5f0861700e22eec61180cd07dd003605780a100e23fec0064071815e0014709803780e2308a006c0af000a00dc0508c4317c2185c0488c0f146e2c0c13b91b51776028c3218429184624542bd84eb058a0034928845e814702bc30b8c0f002a369c0624099815e160c02b4091800a22840578c1701322f8430b8005146e2c0c2038bbb11ee134407a809122c22a8a050c0af012f424c02b4093812628c410989ec812708241068b4a8117098478340499bba135c27a8ef90916149c623804880e703d48d1801480df251400a4069804613a403d8073244500a6034864f043207bc7fe802880d34004014c16d039a00a432183970ca2190c03d83752445018e0318ffd2255018e10c90b1010e138c002815d00b641844c38063015e00dc034850f03fe2bda031c21900c619bc2718e7a80d322840024063818e418202dc4970ea1015e02d801500ae2d1c0028af9006e018c4db827901f201a4245916115321884144821d1c8a1c5c37a86230476319c16280c917ae0cbc23284eb094901a602d801500c6015c5a3816f01ad018e02d8057168e018c0518e1680c7016c00a8057168e00149208bd7098a184c57c806904b22a64310828900c619bc24580a102ba051c5168a0904ee41ba031caf9043a0a24310805b002a2f5c2628c050116018a034c05b002a015c5a3800524822f5c2629017180a01a4018806e80c71a1c3fd80dd0ec2219a02dc057168e035c8be8af9043a0a243108421015626dc02b8b47000a18ac1978945006e30142ab814d00b613ac781845d08ce11a45eb80c9017e172c11d405b8c421a1c3fd80c90f8100ce11980330589015e02b8093136e018c1498a2d00ae0344602405780ae005402d8af8812715f401b814b00ae0054264827d0526024c70b8a5b019d024e6338037029609f45eb92390e4a337c60d40578526296c57c8093145a015c04b8c0480af0a4c02b40938526296c57c80ab136e025c602858f12c61c94056923901262f5a056c29315f2296c04b86711b6e0ab204bc097015902ae0558b4701e2306c1098b4715f2296c04b90b881e302ac5a38063180a02ac51680d180ae2be2055c005015649040688c0500d22472068c15d091614a2055c6430142301460d80d1176200143e88037183210a404585c915f2108405581490d4201dc072cc13065a4272055cc1b1f5a1e147a580ab01af458454c40d189ba01ec09986431bfa0abc0028073020d02f607a81b7025e328a050c0050142306c2bd89450589028605080a3800a13ac5c940a181322334037cbd7002a30645d8877701461e0460d4063980a018c03781430162184c57c82ad010501be0a180b1014201bc6bb8c0500f6087c850891d011602f421b801507e232dc0828a9d02ee07b2067c2990e5e389439140a195322be40378c050142005426e8421019e13ac25c80f500961b2a067c0631ee90286602806f09da012c7ba406f84ea2be2034ca2d00d201bc4db8fcf17ae02fc0a6827f09f2022c26586130142033c325801509d61b3c7828c5080df2be47e78bd70996184c51682770cb6197c35c8f4b1f9e306c27c8c1907761724618866306fe13ac8328e1680d328245d88bd70996184c5168069136e01bc13f839a80d3306c068861315f22f5c2658a2d09d613e470b827720ca0dfc5d8808b00d2223c03581490d410346516861309f2022c5d88af904ee245460d40cf84fe3e92062c41509960e8a05ec4f901622f5c0508031136d02b685c82131835025e60d8c190e463d2c3928ff9172a3f8a049c09300b22a62031c1531239016e60c828504ea306c2be85c9042643447fa87250bce003c83384c5136e26e45eb4057968e0a1413d81c509f2082480d872518fe016c0ac8d7b0ce626dc058924100ae2a5a02dcb470bda0eec7a04057803a0982025c153006d) (ReplayFast.packedGroup 6 0x13c201ac41500dd00360a3800d00e200d402b86f10302001c01b8005065e27c201bcc13006b01c430b813d028e13440038037007e042c01a8005019a3d6a01fc13d00e2185c0a384d10c961a340039185031a002c8ae80ab0c46033a01bc207001a04f40388617028e134432586df000e00dc08580cf23a600f68b080aa806b00d40064037801a04f42df9185031a002c00c806103d100d60dc80ce800f04f40038049006a01c40ad81430c2e021c0674035806e00d40a681bd0b06032c7098056806f00dc30b8007009204f401e8045012d00f601a8037001a185c2e480070092067c00787cf13aa00f406b80c70096007201ec007009204f432586df001e1f3c142859d18e619a41bf85f309d6438c07a80f9025e005c0934037806e003201ac00d006a00de0c7805d000e045c13e8049027a02b40b6821300f2011201ac00d000e012430b8035006e067c04b800f0e4a084c057403782c200d6006813d000e185c024819f001e01945bf87cf0d9e1b7c35c8035014600dc01f81b7037209a401e8085024201ac2c18c7b00ad00fe5bf86b90b92185c37685c700ae002c8c2810502e6019a01bc5c906023f8c06a86690be60dfc275807304dd00d60038049027a0112003c03f011a00d401b8007009a04f40869169007a05cc30b90e0806f001c0828035811200fa003c00700ba01340a684d10c2e00fc01b813d02ee05840328b7f0ce61b7c35c87cf001a17240dc8f5d13de168433185f706fe13ac0408272800f09ec01f804d001a172401a8007015a134406b400780aa003413d803f009a172401a81c500a2170c329864f006e04f405680d7003a087c30b8065007631bc370857b1e660fc4689800b009e0524316887306fa32cc00386f680a309ec01f820f038a013402a8037027a00342e4801d006a086c01d80ad01ae160c03280570af61b840058d13220e32ac06c809f208602cc6c5404d807e01540de801d1c260262025c1a30af6384c005403f80e2056c02a813d003a033c02681470096042c01f81810306396402b403f807e0032026c0cf009a064c01d815b0c2e13445bf86772316020c35786c3035206c487e818d00ae0b9c028842d01d610c202ac0550116031c067800d218a0224068408b82c201560b7829100aa056c04481730436022a046c17b0113092404c4055827a0154055810f0c2e15ec022800b0162131403780ca80ab022404680b104c202440ac84c500a9024605884c700ab01540378032811b087413a829102de04f401d82611a6619cc397870b029200e43108c811b690226148816f027a0224046817304361412046c2750492015c02580e70e4a055a044c0b101120924130810707fa354a044c1730112042c910800c811309d479a800c810f06bc0414047880e011a02cc39502490096044802500ae050404e4025811205040128753028202246338c33056a2732012c08d0c5e016420c821f003a426c5d48651004900de2748037022213a427184e701e203ec062809100ba0534043815e818b03ec07884e30222139c27480d7009e02b4043c617010e0312048c28501f603c408884e709d2130409780910c2e179c0388a290ccd04be0ac81470c2e0112048c4c120de17c404840fb81e2138c08884e709d21304276815f028a013c01582850c2e03ec32586e121a203fa07dc5b301fd03c627180f109d2044409780d701f6033a097c4e301e213a40888275029a056c07dc795001903c60af8275009d02467b1800c810f11bc01d404b8492015c30a85c102b6033c0c9808701fe489402580f1222a058c2618748810f033c026807b09d2170401d81ed031606144179001145e099429180fb153a04c40598ab6810303d4093405b98ce001402d808100e215ec0058b1f013102060438617000a016c0409161007602fc048812f02ea025c0a1821d0512188402485b50c6615ec83786f5001613ac11d80c91c8d021e002805b010200ec05f8143037a001402d8081230a06ac02b4081810e23c40ae866f01020adc895896902ba138c09691271f120a343a64081a25625a4271815d025a018c147817d080e0a34040417da02e1d443a9404386b6010a029c053008505ae1a6804282d30d54021415588e6010a09cc49b09ed005625c8014824f12ec00a4125897a0052091c4bf0029047e1c78014823b12ac00a411589ea0052088c4dd0029040e26b801481e7108400a40f18c860052028c5b700a103660c88a0081ab131c1c040b984ea1e9a050c4c513fd019e2688066806b035414285e70be600d2042c0bf007501260248c670141012606c8057010a02e40248e13019503662c1808580e2134c0a14049814203640be85bd010a0c0c2038048810b021402140d988760286078800d0b9205a40588797000a007405081890e5a036407940f18286133c07f40d9899e0242050c00501b1023e6d4808f01d203746cb81a71b31023e09c81b3094100be1fb8042802713b490a400d8142047c065800d00ae310c047400d823e03c400681250206083c13d82970e4a1b840178155011e27440098115098e00542c08043092230da078c00d024a0a14078402f811e1e5c081800d024a047c107801d04361d4c01791f2811f023c0b581bf011f00340928123011e049c91c87250336047c0d78cde815f0a7c01d408f815e048c30b800d024a))) (q (q (ReplayFast.packedGroup 6 0xcc0438dcf016200ac02180f8801f102406a4007800e032c009400780660094007805d006211bc010806b0026001c022804d8042160c2bd8091230a0232022c0351ce100c600980070af601bc8c280d0801f0084007804f015a009400380130056185c05882130af600c4742918515fa0c0c5d24031804a00ac30b80b1019e0112007c0250162008400981530062021c0018025009a09d488a87250e46039c7a5800f17a50136012858315b100c6237815301fd00a60128469003a01f403f4013804201ac02b80d7040e004c069802100ae01ac0038e5700660094058802102a60924549804f0542033c8c64013804a008402e8033009a11bc00981f500ae39c401a805f00a6363a009c02100d6015c06b400781f600cc012801300ba03f40658055006200a423780c5004215c42f18093014200d404280f3000e19540804031804a01742c1806908de00d4732401381fa032c01080130b06185c0628031016a288423780fe8063009405885b504f63dcc0788fda802700940588055004203f405e802b02a6160c507803101ca004a080c035013e040207fc0d3006a396a07ec0fb0006032a032c0251cb228d45088065140903ee010806b00ae015406bc01f1cc606c48008e5c803f007c73140578866015a067c0d70f85015e067805681f3054c6928a8881e3054c54740ef8116021c23780ac800305e400040e59fe2000206cc2290001012e025800081af35345da4017802e24ca06ac0d502d605a46f040d59e56010c6ef40d3806600da05dc07d00ce195404f403184f600c453d8bd5050e16d4690872e80eb1954326865300f233ec29b8f2900ea3da405d86f681a3160c034406391524344031403f80aa07c4077803e817702ec7d9408386d2020a014c0292079024e0148092819f00a474640cd80522ad2004c0290251000e0048002818f00a44b540c5805227aa05ec02913c902d60148a4a816700a450940af80522942056c029088102ae01483c2814b00a430d40a3805215ba04fc029201d0266014854a812f00a4145409180522962046c029148d022e01488bc811300a44e1408780520b0a042c1bb0005020e7c680028103125c001407f8c72000a03ec66b000501ee313800280f31894001407780523d1a039c029128101c6014896680df00a459e405d80520172036c02912dd01ae014829080d300a459d40678052059a031c0291135018601488e480b700a44b640598052238202bc02914bd0156014821a80a300a4457404d80522d02025c637000501260148950808f00a409f403f9bfa04cc32c807710bd00f600b89988077005c4c940378052059201ac48f000500ce11f8002803b0554052802a802f005c05884c90069005e00b801d0066008453d400f801e179c180403397aa00a402e827d04263cd45e9401d8006002400e80030012017c00280cb00520b0c02e827d14fe2b7c4808621043a4664029920b0e4a312463f867317be164c7a040219f6a000a00bc029000600cc015801704b6185402e827d006e16c41098f730042230a01bc033005600a4001801704b6185402e8a7f1202052c4c685ab17bd00d60018029091a19ac0818115240100ce014800300ba053c30a85430002096c01a8a7f0066263201ac02900ba053c13e807c806735245ef40318fc64162011c0391b3d007e0da8d8e8033032c04e891a8003000c011800319c20a440004005800a0a42000c019003e017c6ea8031000207cc0da8f06806300640ca81a7035a400476b402f833215ec46540198006338400c402999c2000a00ccfbb0031008e79f801c8033000c00c8f3f00bd006645e80230032014c184821b21b20684301822c8033008c00c8cc10612046c1dc80288033086c4e180191b9900a600b84410812376c01783c28047296404e801f9e7e000a00cc20d041201b200bc63d0005005601c8bb28027000c757825b05720a42006c1092002332a005c003091e17d2003c0030ea2059c50980fd041a084c49d802500ba02fc72d4003804a001c00280030016003458f8056800715ec001400d8b06000e0068003028609e40674003800e00340678277021600a4001810722c202ac01980d3211d000e0038071001a192406782770216018c07f8017028e096401d8267015608741448621002a13b400981870e220694343815107ea0ba416f819700050056003800d000a033c13b810b005203cc00a8023003e01fc0724015800e003400280cf04ee042c03180ff0076096405580f302221884144821d04ce01c4324801700520054671805700b206742ba8caf001618ac197846709d6471434387fb07b61f3a00ac007001a033c12c80ab051209dc085806300e2192407f8017055e0a9400a8ffd00ee092401d8057063606741e94017805200146fe807b007600c400b8015020d005e08f8918802b0abc475400d803203fc058800d00e2185c003813d019e00d40a1864b0ce6197c36f87871f5e109c00b801501ea429c01e401581fe03cc00a84eb0076099c7ef4035819e0064058800d00e2185c003813d0c961b7c01a802900f637f401b80ab20da02f48534037800a09640348106806b006400391610169006600684e1000e19bc02d8071000a101c00c8c13006a324c037848b1142052406784c50a4a050c64284eb01f2411200cc0052436011c7098ffd0032) (ReplayFast.packedGroup 5 0x4045806b03e62b54695803300f2036413281f903d6063432985c1059a0214007400b800e0004117860d205a0062002c005000e000409d800b0031001e1248054800b0004010808b00d61bec02f800b0042000406f800504ea001c0178921118e084c79a891e800f0084035800101163b7c09d82490165001600080610af60162000c013000e001405f80210002015c04b80cb006a003403f8021009a160c2bd809100ea0232006c02100f2008a000c033004a00340038005017e005400e846f010a01c40008ffd015d00560008ffd00be00e40144001800200340038005017e00dc00b801500d900060068007000a02fc01086fb032a034c000807300da0124061805a8053021401a80af00ce3aea006c0d30019008e2bd808c80270084035400d801a005400286170042008c0358013004a084c01080290a1632bc09684e309d202b407780ab02a6223c13d804d011100a67fe805f11d60212011c00d042600540038005017e008403580971d6203a401c8dce802b001c00280bf00aa09240f980d3002a008c117860d0af6160c065902d1365008e010800700aa07cc12481f5000a02fc80080970066011c452401580aa013400b400d8042003402b801501a6005e010800700aa07cc035882f002e00a4387901f087203740748022805300840478ca701b5005e02a8ffd2002031c84b803f02550056010805700d6034c009c001002a1bea000c013045e2b54000856d1ffa017c4758082802700940108007200200cc0098caf013e036c87584e9010a3e6c00740138872038c0da80dd004500360068007000a02fc010894d050e257403b80b921723fcc66b89bb0e4a1c8c2e284eb006614f463f8f4b135e444c89d80f501e6314c091400d800e001405f8021129a0a1c310820712ba01dc10e8033013200340ca91ec801b019c04c800c800b00940098207000e0014124805d0042084c53f8bd5050e01ac56f801701d2054c07580390056378c040809c802f009410e805d04ea0a1c31091ed032a034c5d94013804a00141248021002629fc2c18a7a80270094019801300ba00ac0a9800700420a1c14e87231e9644ec0888017006e01ac7584017813e07d40668ffd006e10e2009c025000a092401e858300750016019807b004a005c02a80bd000a004c7fe80af0109005e012805d0056054c05880bd00aa005c033803d199a16d47994013804a01740158153017a01540108007002611a40768cdd00fe02ec6d64013804a02f402a83f300ba00ac0a98025016202f402a805d0042021c03580a51e1e34847b58eb10096169c8158f6500cd0016012805d004201ec002805f0052)) (q (ReplayFast.packedGroup 3 0x1ec01080130002022c0598d23016e000c56a80d902e2036c00d817e8007000405981f3000a004c0108caf0116034c75880331ffa017c0958003008d00160008021000a07e406f808b00d607cc0068ffd00be40040f38c8b016622e402888ad0b0609d414b8ff30b9222d43708064801b00140f9802100d600040458ad504ca0364695817100f200cc0068041001e423c2248027136a15942fe813908c6047402581e4801f010401081711a5603640bf400d804a00840028001011601ac0f980330162034c00f80df001a02cc73f8d211b9e3ac471180a9026e00b404a81190182402c35b918b0d3e4602006c0250042) (q (ReplayFast.packedGroup 2 0xc0008d7f000e002c09d4009800a008407b400383f207cc00180091ffa0382004c0250006001401980b103e600840ca8001002632bc06f808b01922b5400f818d01a6036c15980a712220034004800f04ea084c32f81131195003e000858300c1003674e8dcf1d62462c016809b026a3392001c1f3000a) (ReplayFast.packedGroup 1 0x25000200840028caf0026022c001800900161bec02a800703c200cc05880370256317405188a900c60044451400b8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30747 : (runProg 6 (evenMask 217) (s30747,get4 s30747 0) p30747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4111 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5260,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2052,(R Z5839 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4667,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R Z2266 u43 43),(R Z6116 u74 74),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3324,Z7244,Z3324,Z3324⟩⟩,⟨⟨Z623,(R (R Z4865 u76 76) u120 120),Z623,Z623⟩,⟨Z1749,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1749,Z1749⟩,⟨Z2463,Z6432,Z2463,Z2463⟩,⟨Z3531,Z7657,Z3531,Z3531⟩⟩,⟨⟨Z864,Z5000,Z864,Z864⟩,⟨Z1879,(R Z5699 u120 120),Z1879,Z1879⟩,⟨(R u52 Z2678 52),Z6720,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4343,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5292,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5866 u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6979,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4744 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1637,(R (R Z5503 u117 117) u120 120),Z1637,Z1637⟩,⟨Z2313,Z6212,Z2313,Z2313⟩,⟨Z3376,Z7364,Z3376,Z3376⟩⟩,⟨⟨Z677,(R (R Z4895 u76 76) u120 120),Z677,Z677⟩,⟨(R Z1787 u43 43),Z5606,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2499,Z6497,Z2499,Z2499⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5031,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,⟨(R Z2743 u61 61),Z6759,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R Z5423 u93 93),Z1369,Z1369⟩,⟨(R (R Z2187 u74 74) u122 122),Z5980,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7039 u74 74),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4801 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1672 1),(R Z5527 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4953,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1824 52),(R Z5635 u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2556 u117 117),Z6577,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3647⟩,⟨⟨(R Z1049 u23 23),(R Z5054 u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1960,Z5762,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z6807,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4539 u117 117),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5441,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2238 107),Z6041,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 Z3231 63),(R (R Z7097 u28 28) u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z550,(R Z4833 u76 76),Z550,Z550⟩,⟨Z1720,(R Z5549 u93 93),Z1720,Z1720⟩,⟨(R u126 Z2388 126),Z6352,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z7584,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z4979,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u52 Z2623 52),Z6652,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3707⟩,⟨⟨Z1114,(R Z5233 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z6851,Z2888,Z2888⟩,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4199 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z1193 20),Z5266,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5844 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2960 121),Z6929,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4687,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u63 Z1566 63),(R Z5484 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2271 107),(R Z6136 u74 74),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3335,Z7261,Z3335,Z3335⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4879 u76 76) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1754,Z5588,Z1754,Z1754⟩,⟨(R Z2478 u64 64),Z6452,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,(R Z7692 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z899 90),(R Z5008 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,(R Z5705 u120 120),Z1894,Z1894⟩,⟨(R u52 Z2683 52),(R Z6735 u74 74),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4371 u93 93),Z35,Z35⟩,⟨(R u90 Z1316 90),(R Z5299 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2128 121),Z5886,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z6992 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u76 76) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1642,(R Z5510 u93 93),Z1642,Z1642⟩,⟨(R Z2320 u61 61),Z6232,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z693,(R (R Z4901 u76 76) u120 120),Z693,Z693⟩,⟨(R Z1791 u43 43),(R Z5613 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2503,Z6512,Z2503,Z2503⟩,⟨Z3617,(R Z7762 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z976 20),Z5036,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1943,(R Z5735 u120 120),Z1943,Z1943⟩,⟨(R u62 Z2774 62),Z6779,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4451,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1375,(R (R Z5427 u93 93) u117 117),Z1375,Z1375⟩,⟨(R u107 Z2221 107),Z5993,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 Z3193 62),(R Z7044 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z493,(R (R Z4809 u76 76) u117 117),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z5532 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2358 62),Z6300,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,Z7500,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨(R u52 Z1828 52),(R Z5643 u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2585,Z6592,Z2585,Z2585⟩,Z3663⟩,⟨⟨Z1079,Z5212,Z1079,Z1079⟩,⟨Z1965,Z5768,Z1965,Z1965⟩,⟨(R u63 Z2827 63),Z6817,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,Z5448,Z1461,Z1461⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7132 u28 28) u74 74),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R Z4839 u76 76),Z557,Z557⟩,⟨Z1730,(R (R Z5563 u93 93) u120 120),Z1730,Z1730⟩,⟨(R u126 Z2394 126),Z6368,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,Z5682,Z1853,Z1853⟩,⟨(R Z2660 u116 116),Z6672,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3725⟩,⟨⟨(R Z1124 u94 94),Z5240,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5819 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z6859,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1199 20),(R Z5273 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5850 u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6942,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4711 u117 117) u120 120),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5490 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2279,Z6172,Z2279,Z2279⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z652,(R (R Z4885 u76 76) u117 117),Z652,Z652⟩,⟨Z1758,Z5593,Z1758,Z1758⟩,⟨Z2487,Z6468,Z2487,Z2487⟩,⟨Z3579,Z7704,Z3579,Z3579⟩⟩,⟨⟨(R u90 Z910 90),Z5014,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1918 u103 103) u117 117),Z5712,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2722,(R Z6743 u74 74),Z2722,Z2722⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4405 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5304 u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2157,Z5930,Z2157,Z2157⟩,⟨Z3071,Z7003,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R Z4772 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1652,(R Z5515 u93 93),Z1652,Z1652⟩,⟨Z2334,Z6248,Z2334,Z2334⟩,⟨Z3390,Z7435,Z3390,Z3390⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4926,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u107 Z1805 107),Z5626,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩,⟨⟨(R u52 (R u20 Z983 20) 52),Z5040,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R u62 Z2783 62),Z6789,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4471,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1389,Z5432,Z1389,Z1389⟩,⟨(R u107 Z2225 107),Z6008,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3198 126),(R Z7064 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4818 u76 76) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),(R (R Z5539 u93 93) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z6313,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,Z7513,Z3445,Z3445⟩⟩,⟨⟨Z776,(R Z4966 u93 93),Z776,Z776⟩,⟨(R u52 Z1832 52),(R Z5648 u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6612,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3674⟩,⟨⟨Z1098,(R Z5222 u93 93),Z1098,Z1098⟩,⟨Z1971,Z5772,Z1971,Z1971⟩,⟨(R u63 Z2836 63),Z6835,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3883⟩⟩,⟨⟨⟨Z268,Z4627,Z268,Z268⟩,⟨(R Z1471 u61 61),Z5454,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2256,Z6080,Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7141 u74 74),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4846 u76 76) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1736,(R (R Z5568 u93 93) u117 117),Z1736,Z1736⟩,⟨(R u63 Z2415 63),Z6404,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1862,Z5688,Z1862,Z1862⟩,⟨(R u52 Z2667 52),Z6700,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3735⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5244 u120 120),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2030,(R Z5825 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6878,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4313 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1210 87),Z5287,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5858 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4737 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5497,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2294 u76 76),Z6192,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3359,Z7342,Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4890 u76 76) u117 117),Z663,Z663⟩,⟨Z1762,Z5598,Z1762,Z1762⟩,⟨Z2493,Z6484,Z2493,Z2493⟩,⟨Z3594,(R Z7734 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u20 Z926 20),(R Z5018 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5725,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2735,Z6751,Z2735,Z2735⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4415 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1363 u28 28),(R Z5310 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2173,Z5964,Z2173,Z2173⟩,⟨(R (R Z3118 u116 116) u122 122),Z7024,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4781 u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1658 u94 94),(R Z5519 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3417,Z7455,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,Z5630,Z1820,Z1820⟩,⟨(R u121 Z2541 121),(R Z6549 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7823,Z3641,Z3641⟩⟩,⟨⟨Z1032,(R Z5047 u117 117),Z1032,Z1032⟩,⟨Z1955,(R (R Z5747 u117 117) u120 120),Z1955,Z1955⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4499 u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u90 Z1421 90),Z5437,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2233 107),Z6028,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7075 u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4824 u76 76) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1704 65),(R Z5545 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),Z6332,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7553,Z3452,Z3452⟩⟩,⟨⟨Z782,(R Z4972 u93 93),Z782,Z782⟩,⟨Z1836,(R Z5660 u120 120),Z1836,Z1836⟩,⟨(R (R Z2612 u116 116) u122 122),Z6632,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3690⟩,⟨⟨Z1103,(R Z5227 u93 93),Z1103,Z1103⟩,⟨Z1975,(R Z5779 u117 117),Z1975,Z1975⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6841 u28 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z291,Z4643,Z291,Z291⟩,⟨(R u62 Z1510 62),Z5466,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2260,Z6100,Z2260,Z2260⟩,⟨Z3320,Z7198,Z3320,Z3320⟩⟩,⟨⟨Z609,(R Z4857 u76 76),Z609,Z609⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3522,Z7639,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),(R Z5694 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2672 52),Z6716,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3741⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5254 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2042,Z5830,Z2042,Z2042⟩,⟨(R u57 Z2947 57),(R Z6890 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4115,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5261,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2053,(R Z5840 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4675,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1554,Z5481,Z1554,Z1554⟩,⟨(R Z2267 u43 43),(R Z6120 u74 74),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z4866 u76 76),Z625,Z625⟩,⟨Z1750,(R (R Z5582 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2472,Z6436,Z2472,Z2472⟩,⟨Z3533,Z7674,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z877 20),Z5002,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6731 u74 74),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4359 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5294 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5869 u117 117) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4745 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1638,(R Z5504 u117 117),Z1638,Z1638⟩,⟨(R Z2316 u61 61),Z6216,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3378,Z7398,Z3378,Z3378⟩⟩,⟨⟨Z678,(R Z4896 u76 76),Z678,Z678⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨Z2500,Z6500,Z2500,Z2500⟩,⟨Z3614,(R Z7749 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z971 20),(R Z5032 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1930,Z5732,Z1930,Z1930⟩,⟨(R Z2744 u61 61),Z6760,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R Z5424 u93 93),Z1372,Z1372⟩,⟨(R (R Z2188 u74 74) u122 122),Z5984,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7040 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z462,(R Z4803 u76 76),Z462,Z462⟩,⟨(R u1 Z1674 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2351 62),Z6284,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4954,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨Z2560,Z6580,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5208 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1961,(R Z5764 u117 117),Z1961,Z1961⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6808 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4543 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1450,Z5443,Z1450,Z1450⟩,⟨(R u107 Z2239 107),Z6044,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7119 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4834 u76 76) u117 117),Z551,Z551⟩,⟨Z1723,(R Z5559 u93 93),Z1723,Z1723⟩,⟨(R u126 Z2390 126),Z6356,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,(R Z7588 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4981,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1848,(R Z5669 u120 120),Z1848,Z1848⟩,⟨Z2632,Z6656,Z2632,Z2632⟩,Z3708⟩,⟨⟨Z1118,Z5235,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5786 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2897 52),Z6852,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4203,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1194 20),Z5269,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5845,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4695 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u63 Z1569 63),(R Z5485 u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u107 Z2273 107),(R Z6148 u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4880 u76 76) u120 120),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1755,Z5590,Z1755,Z1755⟩,⟨(R Z2480 u64 64),(R Z6456 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3574,Z7699,Z3574,Z3574⟩⟩,⟨⟨(R u90 Z907 90),(R Z5009 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,Z5709,Z1895,Z1895⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6737 u74 74),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4379 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5300 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2136,Z5898,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4749 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1649,(R Z5511 u93 93),Z1649,Z1649⟩,⟨Z2325,Z6236,Z2325,Z2325⟩,⟨Z3385,Z7414,Z3385,Z3385⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4923 u93 93),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u107 Z1793 107),(R Z5614 u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2504,Z6516,Z2504,Z2504⟩,⟨Z3618,Z7771,Z3618,Z3618⟩⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z5037,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1946,Z5736,Z1946,Z1946⟩,⟨(R u62 Z2777 62),Z6780,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1376,(R (R Z5428 u93 93) u120 120),Z1376,Z1376⟩,⟨(R u107 Z2222 107),Z5996,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7049 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4810 u76 76) u120 120),Z496,Z496⟩,⟨(R u65 Z1692 65),(R Z5534 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),Z6304,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z7503,Z3437,Z3437⟩⟩,⟨⟨Z770,Z4959,Z770,Z770⟩,⟨Z1829,(R Z5644 u120 120),Z1829,Z1829⟩,⟨Z2593,Z6600,Z2593,Z2593⟩,Z3665⟩,⟨⟨Z1082,Z5214,Z1082,Z1082⟩,⟨Z1966,Z5769,Z1966,Z1966⟩,⟨Z2828,Z6818,Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨Z247,(R Z4579 u120 120),Z247,Z247⟩,⟨Z1464,Z5449,Z1464,Z1464⟩,⟨Z2253,Z6060,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R (R Z7133 u28 28) u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,(R Z4842 u76 76),Z559,Z559⟩,⟨Z1732,(R Z5564 u93 93),Z1732,Z1732⟩,⟨Z2401,Z6376,Z2401,Z2401⟩,⟨Z3500,(R Z7592 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1855,(R Z5683 u117 117),Z1855,Z1855⟩,⟨(R Z2661 u116 116),Z6676,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3727⟩,⟨⟨(R Z1126 u94 94),Z5241,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5820 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z6864,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4235,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1200 20),(R Z5274 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2083,(R Z5854 u120 120),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6950,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4715 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,(R Z5491 u120 120),Z1606,Z1606⟩,⟨Z2280,Z6176,Z2280,Z2280⟩,⟨Z3352,Z7332,Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R Z4886 u76 76) u120 120),Z653,Z653⟩,⟨Z1759,(R Z5594 u117 117),Z1759,Z1759⟩,⟨Z2488,Z6472,Z2488,Z2488⟩,⟨Z3589,Z7714,Z3589,Z3589⟩⟩,⟨⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5713 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2723,(R Z6744 u74 74),Z2723,Z2723⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2159,Z5942,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),Z7005,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4777 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1654 u94 94),(R Z5516 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨Z3412,(R Z7444 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4927,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5627,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2512 57),(R Z6533 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z7798,Z3633,Z3633⟩⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5042,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1952,(R Z5743 u117 117),Z1952,Z1952⟩,⟨(R u62 Z2786 62),Z6793,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4473,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1390,Z5433,Z1390,Z1390⟩,⟨(R u107 Z2226 107),Z6012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3201 126),(R Z7069 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4820 u76 76) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1700 65),(R Z5540 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2367 62),Z6316,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4967 u93 93),Z777,Z777⟩,⟨Z1833,(R Z5650 u120 120),Z1833,Z1833⟩,⟨(R (R Z2608 u116 116) u122 122),Z6616,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3675⟩,⟨⟨Z1099,(R Z5223 u93 93),Z1099,Z1099⟩,⟨Z1972,(R Z5775 u117 117),Z1972,Z1972⟩,⟨Z2837,Z6838,Z2837,Z2837⟩,Z3884⟩⟩,⟨⟨⟨Z269,Z4631,Z269,Z269⟩,⟨(R Z1472 u61 61),Z5457,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2257,Z6084,Z2257,Z2257⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩,⟨⟨(R Z572 u28 28),(R Z4847 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1738,(R (R Z5569 u93 93) u120 120),Z1738,Z1738⟩,⟨(R Z2423 u43 43),Z6408,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1865 u116 116),(R Z5689 u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2668 52),Z6708,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3737⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5245,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2031,Z5826,Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z6880,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4315 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5288 u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5860 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6973,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4738 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1630 u64 64),(R Z5499 u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z669,(R (R Z4891 u76 76) u120 120),Z669,Z669⟩,⟨Z1763,Z5600,Z1763,Z1763⟩,⟨Z2495,Z6492,Z2495,Z2495⟩,⟨Z3595,(R Z7736 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z943 u23 23),Z5019,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5726,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2738,Z6753,Z2738,Z2738⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4423,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R Z5419 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u122 122),Z5968,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7026,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z5524 u93 93),Z1659,Z1659⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨Z3420,Z7457,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z714 7),(R Z4934 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1821 52),Z5632,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2542 121),(R Z6568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7833,Z3642,Z3642⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5048 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1956,(R Z5748 u117 117),Z1956,Z1956⟩,⟨(R u62 Z2792 62),Z6797,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4523,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u90 Z1424 90),Z5438,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2235 107),(R Z6032 u74 74),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 Z3228 63),(R Z7078 u74 74),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4826 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1712,(R Z5546 u93 93),Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z6336,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z783,(R (R Z4975 u93 93) u117 117),Z783,Z783⟩,⟨(R u52 Z1837 52),Z5661,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2613,Z6636,Z2613,Z2613⟩,Z3691⟩,⟨⟨Z1105,(R Z5228 u93 93),Z1105,Z1105⟩,⟨Z1976,(R Z5780 u120 120),Z1976,Z1976⟩,⟨(R u52 Z2879 52),(R Z6843 u28 28),(R u52 Z2879 52),(R u52 Z2879 52)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z293,Z4655,Z293,Z293⟩,⟨(R u62 Z1515 62),Z5467,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2261,(R Z6104 u74 74),Z2261,Z2261⟩,⟨Z3321,Z7211,Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4861 u76 76),Z615,Z615⟩,⟨Z1743,(R (R Z5577 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2458,Z6420,Z2458,Z2458⟩,⟨Z3524,(R Z7647 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),Z4997,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u116 116),(R Z5695 u120 120),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6717,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3750⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5255 u120 120),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2044,(R (R Z5832 u117 117) u120 120),Z2044,Z2044⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6892 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4195,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1177 87),(R Z5264 u117 117),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2055,Z5841,Z2055,Z2055⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4679 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u63 Z1557 63),Z5482,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2269 107),(R Z6124 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4876 u76 76),Z632,Z632⟩,⟨Z1752,(R (R Z5584 u93 93) u120 120),Z1752,Z1752⟩,⟨(R Z2475 u64 64),Z6440,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z7678,Z3534,Z3534⟩⟩,⟨⟨(R u90 Z895 90),Z5004,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1888,(R (R Z5702 u117 117) u120 120),Z1888,Z1888⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6733 u74 74),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4363,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z5295 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5874,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z6988,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4746 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1639,(R Z5506 u120 120),Z1639,Z1639⟩,⟨(R Z2318 u61 61),Z6220,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3380,Z7400,Z3380,Z3380⟩⟩,⟨⟨Z680,(R (R (R Z4898 u76 76) u117 117) u120 120),Z680,Z680⟩,⟨(R Z1789 u43 43),Z5610,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2501,Z6504,Z2501,Z2501⟩,⟨Z3615,(R Z7753 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z973 20),(R Z5033 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨(R Z2745 u61 61),Z6761,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4443,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,(R Z5425 u93 93),Z1373,Z1373⟩,⟨(R u107 Z2217 107),Z5988,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3189 62),(R Z7042 u74 74),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4805 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1677 1),(R (R Z5529 u93 93) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2354 62),Z6292,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,Z7492,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1826 52),(R Z5640 u120 120),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2572 52),Z6584,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3651⟩,⟨⟨Z1076,Z5209,Z1076,Z1076⟩,⟨Z1962,(R Z5765 u120 120),Z1962,Z1962⟩,⟨Z2825,Z6809,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4547,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1455,Z5444,Z1455,Z1455⟩,⟨(R u107 Z2240 107),Z6048,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7124 u74 74),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,(R (R Z4835 u76 76) u120 120),Z553,Z553⟩,⟨Z1726,(R Z5561 u93 93),Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z6360,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R Z7589 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z4983,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1849,Z5670,Z1849,Z1849⟩,⟨Z2655,Z6660,Z2655,Z2655⟩,Z3710⟩,⟨⟨Z1121,Z5237,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2902 u64 64),Z6856,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4215,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1195 20),Z5270,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5847 u117 117) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4699 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1574 u23 23),Z5486,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u107 Z2274 107),(R Z6160 u74 74),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,Z7300,Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4883 u76 76),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨Z2482,Z6460,Z2482,Z2482⟩,⟨Z3575,Z7700,Z3575,Z3575⟩⟩,⟨⟨(R u90 Z908 90),Z5010,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,Z5710,Z1897,Z1897⟩,⟨(R u52 (R u20 Z2685 20) 52),(R (R Z6738 u28 28) u74 74),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4391 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5301,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2145,Z5906,Z2145,Z2145⟩,⟨(R u121 Z3059 121),(R Z6995 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4769 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1650,(R Z5513 u93 93),Z1650,Z1650⟩,⟨Z2330,Z6240,Z2330,Z2330⟩,⟨Z3386,Z7431,Z3386,Z3386⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4924,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1794,Z5615,Z1794,Z1794⟩,⟨Z2505,Z6520,Z2505,Z2505⟩,⟨Z3619,Z7772,Z3619,Z3619⟩⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z5038 u117 117),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1948,(R Z5739 u117 117),Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z6782,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4459 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1379,(R Z5429 u93 93),Z1379,Z1379⟩,⟨(R u107 Z2223 107),Z6000,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3195 126),(R Z7059 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z499,(R (R Z4813 u76 76) u93 93),Z499,Z499⟩,⟨(R u65 Z1694 65),(R Z5535 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),Z6305,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩,⟨⟨Z771,(R Z4963 u120 120),Z771,Z771⟩,⟨(R u52 Z1830 52),Z5645,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2596,Z6604,Z2596,Z2596⟩,Z3666⟩,⟨⟨Z1088,Z5215,Z1088,Z1088⟩,⟨Z1968,(R Z5770 u117 117),Z1968,Z1968⟩,⟨(R u63 Z2830 63),(R Z6829 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3881⟩⟩,⟨⟨⟨Z259,Z4583,Z259,Z259⟩,⟨(R Z1469 u61 61),(R Z5451 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2254,Z6068,Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z7137 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,(R Z4844 u76 76),Z561,Z561⟩,⟨Z1734,(R Z5566 u93 93),Z1734,Z1734⟩,⟨(R u63 Z2404 63),Z6380,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z7593 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z828 1),(R Z4987 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1857,(R Z5684 u120 120),Z1857,Z1857⟩,⟨(R Z2663 u116 116),Z6680,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3729⟩,⟨⟨(R Z1127 u94 94),Z5242,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2937 57),Z6865,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4243 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1202,Z5275,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6955,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4723 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨Z2282,Z6184,Z2282,Z2282⟩,⟨Z3353,Z7334,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4887 u76 76),Z654,Z654⟩,⟨Z1760,(R Z5595 u120 120),Z1760,Z1760⟩,⟨Z2489,Z6476,Z2489,Z2489⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩,⟨⟨Z917,Z5016,Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5714 u120 120),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2729,Z6749,Z2729,Z2729⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4409 u93 93) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R (R Z5307 u117 117) u120 120),Z1358,Z1358⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨Z3104,Z7012,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z427 65),(R Z4778 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1655 u94 94),(R (R Z5517 u93 93) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2339,(R Z6256 u28 28),Z2339,Z2339⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5628 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7804,Z3635,Z3635⟩⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5044 u120 120),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1953,(R Z5744 u120 120),Z1953,Z1953⟩,⟨(R u62 Z2787 62),Z6794,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3861⟩⟩,⟨⟨⟨Z163,Z4487,Z163,Z163⟩,⟨Z1391,Z5435,Z1391,Z1391⟩,⟨(R u107 Z2230 107),Z6016,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),(R Z7071 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1701 65),(R Z5543 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2368 62),Z6324,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7521,Z3447,Z3447⟩⟩,⟨⟨Z779,(R Z4968 u93 93),Z779,Z779⟩,⟨(R u52 Z1834 52),Z5656,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6620,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3677⟩,⟨⟨Z1100,(R Z5224 u93 93),Z1100,Z1100⟩,⟨Z1973,(R Z5776 u120 120),Z1973,Z1973⟩,⟨(R u63 Z2839 63),(R Z6839 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3885⟩⟩,⟨⟨⟨Z270,(R Z4635 u117 117),Z270,Z270⟩,⟨(R u62 Z1504 62),(R Z5461 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2258,Z6088,Z2258,Z2258⟩,⟨Z3318,Z7191,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4852 u76 76),Z599,Z599⟩,⟨Z1739,(R Z5570 u93 93),Z1739,Z1739⟩,⟨(R u107 Z2428 107),(R Z6409 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1866,(R Z5690 u120 120),Z1866,Z1866⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6713 u74 74),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3738⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5251,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2032,(R Z5828 u117 117),Z2032,Z2032⟩,⟨(R u57 Z2945 57),(R Z6887 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5289 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R (R Z5863 u117 117) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4739 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5500 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2304,Z6200,Z2304,Z2304⟩,⟨Z3373,Z7344,Z3373,Z3373⟩⟩,⟨⟨Z675,(R Z4892 u76 76),Z675,Z675⟩,⟨Z1764,Z5601,Z1764,Z1764⟩,⟨Z2497,(R Z6493 u28 28),Z2497,Z2497⟩,⟨Z3596,(R Z7737 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z958,Z5029,Z958,Z958⟩,⟨Z1924,(R Z5728 u117 117),Z1924,Z1924⟩,⟨(R Z2740 u61 61),(R Z6754 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4427,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1365 u28 28),(R Z5420 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5972,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z3120 u122 122),Z7027,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4799 u76 76) u93 93),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u1 Z1663 1),(R Z5525 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2346,Z6272,Z2346,Z2346⟩,⟨Z3422,Z7458,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R Z1046 u23 23),Z5049,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1957,(R Z5750 u120 120),Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6802,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4527,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6036,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 Z3229 63),(R Z7086 u74 74),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z547,(R Z4830 u76 76),Z547,Z547⟩,⟨Z1713,(R (R Z5547 u93 93) u117 117),Z1713,Z1713⟩,⟨(R u126 Z2384 126),Z6340,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,(R Z7578 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z800,(R (R Z4976 u93 93) u120 120),Z800,Z800⟩,⟨(R u52 Z1838 52),Z5665,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2619 52),Z6640,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3694⟩,⟨⟨Z1108,(R (R Z5231 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2884 52),(R Z6844 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4659 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u62 Z1516 62),(R Z5469 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2262,(R Z6108 u74 74),Z2262,Z2262⟩,⟨Z3322,(R Z7217 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z620,(R Z4862 u76 76),Z620,Z620⟩,⟨Z1744,(R (R Z5578 u93 93) u120 120),Z1744,Z1744⟩,⟨Z2459,Z6424,Z2459,Z2459⟩,⟨Z3527,(R Z7651 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),(R Z4998 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),Z5696,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6718,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3752⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5256,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2047,(R Z5833 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2954 121),(R Z6894 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4197 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,(R Z5265 u120 120),Z1182,Z1182⟩,⟨Z2067,(R Z5843 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2959 121),Z6928,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4683 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u63 Z1560 63),Z5483,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2270 107),(R Z6128 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4877 u76 76),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1753,Z5587,Z1753,Z1753⟩,⟨(R Z2477 u64 64),Z6448,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,(R Z7688 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z897,Z5005,Z897,Z897⟩,⟨Z1893,(R Z5703 u117 117),Z1893,Z1893⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6734 u74 74),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4369 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5878,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6991,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z387,(R (R Z4747 u76 76) u117 117),Z387,Z387⟩,⟨Z1640,(R Z5509 u93 93),Z1640,Z1640⟩,⟨(R Z2319 u61 61),Z6224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3382,Z7412,Z3382,Z3382⟩⟩,⟨⟨Z687,(R (R Z4899 u76 76) u117 117),Z687,Z687⟩,⟨(R Z1790 u43 43),Z5611,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2502,Z6508,Z2502,Z2502⟩,⟨Z3616,(R Z7754 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z5034,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1937,(R Z5734 u117 117),Z1937,Z1937⟩,⟨Z2772,Z6764,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4447,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1374,(R Z5426 u93 93),Z1374,Z1374⟩,⟨(R u107 Z2220 107),(R Z5992 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 Z3191 62),(R (R Z7043 u28 28) u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4808 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u1 Z1678 1),(R Z5530 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2356 62),Z6296,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z5641,Z1827,Z1827⟩,⟨(R u52 Z2576 52),Z6588,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3661⟩,⟨⟨Z1077,Z5210,Z1077,Z1077⟩,⟨Z1963,Z5766,Z1963,Z1963⟩,⟨Z2826,Z6814,Z2826,Z2826⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4571,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1459,Z5447,Z1459,Z1459⟩,⟨(R u107 Z2241 107),Z6052,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7128 u28 28) u74 74),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R Z4836 u76 76),Z555,Z555⟩,⟨Z1729,(R (R Z5562 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R Z6364 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,(R Z7590 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4984,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1851,Z5681,Z1851,Z1851⟩,⟨Z2659,Z6664,Z2659,Z2659⟩,Z3713⟩,⟨⟨(R Z1123 u94 94),Z5239,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),Z6858,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4223,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,Z5271,Z1197,Z1197⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5848 u117 117),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4703,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1584 87),Z5488,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u107 Z2276 107),(R Z6168 u74 74),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,Z7303,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z4884 u76 76),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1757,Z5592,Z1757,Z1757⟩,⟨Z2485,Z6464,Z2485,Z2485⟩,⟨Z3578,Z7701,Z3578,Z3578⟩⟩,⟨⟨Z909,Z5013,Z909,Z909⟩,⟨Z1902,Z5711,Z1902,Z1902⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6739 u74 74),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5303 u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2151,Z5918,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6996 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4771 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1651,(R Z5514 u93 93),Z1651,Z1651⟩,⟨Z2332,Z6244,Z2332,Z2332⟩,⟨Z3388,(R Z7434 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z702 u94 94),Z4925,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 Z1799 107),Z5625,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2506,Z6524,Z2506,Z2506⟩,⟨Z3620,Z7793,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z982 20),(R Z5039 u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1949,(R Z5740 u120 120),Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6784,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4463,Z141,Z141⟩,⟨Z1386,Z5431,Z1386,Z1386⟩,⟨(R u107 Z2224 107),Z6004,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3197 126),(R Z7061 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z514,(R (R Z4814 u76 76) u93 93),Z514,Z514⟩,⟨(R u65 Z1695 65),(R Z5537 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2364 62),Z6308,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z774,Z4964,Z774,Z774⟩,⟨Z1831,(R (R Z5647 u117 117) u120 120),Z1831,Z1831⟩,⟨Z2605,Z6608,Z2605,Z2605⟩,Z3671⟩,⟨⟨Z1097,(R Z5219 u120 120),Z1097,Z1097⟩,⟨Z1969,(R Z5771 u120 120),Z1969,Z1969⟩,⟨(R u63 Z2833 63),Z6830,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3882⟩⟩,⟨⟨⟨Z267,Z4623,Z267,Z267⟩,⟨(R Z1470 u61 61),Z5452,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2255,Z6076,Z2255,Z2255⟩,⟨(R u126 Z3306 126),(R Z7139 u74 74),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z564,(R (R Z4845 u76 76) u117 117),Z564,Z564⟩,⟨Z1735,(R Z5567 u93 93),Z1735,Z1735⟩,⟨(R u63 Z2411 63),Z6400,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z830 1),(R Z4988 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1859,Z5687,Z1859,Z1859⟩,⟨Z2665,Z6688,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R Z1128 u94 94),(R Z5243 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1206 u23 23),Z5285,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u57 Z2093 57),(R (R Z5857 u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6960,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4734 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5496 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2285,Z6188,Z2285,Z2285⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4889 u76 76),Z657,Z657⟩,⟨Z1761,Z5596,Z1761,Z1761⟩,⟨Z2491,Z6480,Z2491,Z2491⟩,⟨Z3593,(R Z7733 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u20 Z919 20),(R Z5017 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5715,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2731,Z6750,Z2731,Z2731⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4411 u93 93) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1362 u28 28),(R Z5308 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2162,(R Z5960 u74 74),Z2162,Z2162⟩,⟨Z3116,Z7023,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4780 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1656 u94 94),(R (R Z5518 u93 93) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨Z3415,Z7453,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),Z4930,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z5629 u120 120),Z1819,Z1819⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,Z7808,Z3637,Z3637⟩⟩,⟨⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u62 Z2789 62),Z6795,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4495,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1393,Z5436,Z1393,Z1393⟩,⟨(R u107 Z2232 107),Z6020,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3207 126),(R Z7073 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1703 65),(R Z5544 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2377 126),Z6328,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z7522 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z780,(R Z4971 u93 93),Z780,Z780⟩,⟨(R u52 Z1835 52),Z5658,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2611 u122 122),Z6628,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3689⟩,⟨⟨Z1102,(R Z5225 u93 93),Z1102,Z1102⟩,⟨Z1974,Z5777,Z1974,Z1974⟩,⟨(R Z2848 u23 23),(R Z6840 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3886⟩⟩,⟨⟨⟨Z290,(R Z4639 u120 120),Z290,Z290⟩,⟨(R u62 Z1509 62),Z5465,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩,⟨⟨Z606,(R (R Z4856 u76 76) u120 120),Z606,Z606⟩,⟨Z1740,(R (R Z5574 u93 93) u120 120),Z1740,Z1740⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6412 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3521,Z7634,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u116 116),Z5691,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2671 52),Z6715,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3739⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5253,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2041,(R Z5829 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R Z6888 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5290,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2119 121),(R Z5864 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6978,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4743 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5501,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2310,Z6208,Z2310,Z2310⟩,⟨Z3375,(R Z7357 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z676,(R (R Z4894 u76 76) u117 117),Z676,Z676⟩,⟨Z1765,(R Z5605 u120 120),Z1765,Z1765⟩,⟨Z2498,(R Z6496 u28 28),Z2498,Z2498⟩,⟨Z3608,(R Z7742 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u87 Z961 87),Z5030,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1925,(R Z5729 u120 120),Z1925,Z1925⟩,⟨(R Z2741 u61 61),Z6755,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1366 u28 28),(R Z5421 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5976,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7038 u74 74),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z453,(R Z4800 u76 76),Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z5526 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2347,Z6276,Z2347,Z2347⟩,⟨Z3424,Z7460,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4952 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z5634 u117 117),Z1823,Z1823⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R Z1047 u23 23),(R Z5052 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1959,Z5761,Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z6805,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4535,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1433 90),(R Z5440 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2237 107),Z6040,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u63 Z3230 63),(R Z7096 u74 74),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z548,(R Z4832 u76 76),Z548,Z548⟩,⟨Z1717,(R (R Z5548 u93 93) u120 120),Z1717,Z1717⟩,⟨(R u126 Z2386 126),Z6348,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z7579,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4977 u93 93),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨(R u52 Z2620 52),Z6644,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3696⟩,⟨⟨Z1112,(R (R Z5232 u93 93) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R (R Z5783 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2885 52),Z6848,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4663 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u62 Z1520 62),(R Z5470 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2264 u43 43),(R Z6112 u74 74),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3323,Z7239,Z3323,Z3323⟩⟩,⟨⟨Z621,(R Z4863 u76 76),Z621,Z621⟩,⟨Z1746,(R Z5579 u93 93),Z1746,Z1746⟩,⟨Z2461,Z6428,Z2461,Z2461⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R Z4999 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5698 u117 117),Z1871,Z1871⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6719,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3754⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5258,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2048,(R Z5835 u120 120),Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z6897 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4107 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30747 ok30747)
