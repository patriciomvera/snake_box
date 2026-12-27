import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s24784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857689472204844) (lf 90117) (lf 90117)) (node (lf 12819226791) (lf 1116998268758081600) (lf 12819226791) (lf 12819226791)) (node (lf 1810649) (lf 7969732107153134878732) (lf 1810649) (lf 1810649)) (lf 3195229)) (node (node (lf 1302667) (lf 94562832187432) (lf 1302667) (lf 1302667)) (node (lf 96111964126363120197550110) (lf 138003608223752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 1071957877524906022) (lf 61030076604459) (lf 61030076604459)) (lf 10469457931)) (node (node (lf 990879889489035404) (lf 819749695282135084) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745221) (lf 1130525563669954602) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781943) (lf 999917871512141912) (lf 16577781943) (lf 16577781943)) (lf 126450682888203)) (node (node (lf 126456052433063) (lf 100062672257078) (lf 126456052433063) (lf 126456052433063)) (node (lf 12618104422856315822162) (lf 792724797103849480) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3211559) (lf 94565113888792))) (node (node (node (lf 1597579) (lf 10469572666) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1117010363385823304) (lf 1466419) (lf 1466419)) (node (lf 59930430971973) (lf 855760901994168332) (lf 59930430971973) (lf 59930430971973)) (lf 3457387)) (node (node (lf 1269907) (lf 1116992771199516712) (lf 1269907) (lf 1269907)) (node (lf 106115691323553) (lf 1130534358286712852) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960551) (lf 855777394668585002) (lf 7449960551) (lf 7449960551)) (lf 94567328481320)) (node (node (lf 1826975) (lf 7822284272944942678060) (lf 1826975) (lf 1826975)) (node (lf 119860392116362) (lf 138004682702958) (lf 119860392116362) (lf 119860392116362)) (lf 958525) (lf 1117010363385823243)) (node (node (lf 90067113590792198824411146) (lf 1116998268757737530) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426865737) (lf 1071953475719790600) (lf 66526426865737) (lf 66526426865737)) (lf 3178801) (lf 136347495383064))) (node (node (node (lf 73735) (lf 105563586117696) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 136347495776332) (lf 34638307680295) (lf 34638307680295)) (node (lf 61029942616103) (lf 972865487422292000) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 14362591378) (lf 5100863528) (lf 14362591378) (lf 14362591378)) (node (lf 15235375299) (lf 1130496975696117792) (lf 15235375299) (lf 15235375299)) (node (lf 811091) (lf 909834889216999492) (lf 811091) (lf 811091)) (lf 94567328596012)) (node (node (lf 2886000675) (lf 8486457131592242069548) (lf 2886000675) (lf 2886000675)) (node (lf 14698586323) (lf 1130522267282505802) (lf 14698586323) (lf 14698586323)) (lf 3285391) (lf 136347495776267)) (node (node (lf 90673421238059478307651620) (lf 1117009263874179130) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12765561280206010400794) (lf 108858631045128) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211583) (lf 7114129432))) (node (node (node (lf 1269899) (lf 136349911810124) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 138002266234954) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846534) (lf 7231979450987862016036) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506559)) (node (node (lf 120407194837147) (lf 1117009263874179112) (lf 120407194837147) (lf 120407194837147)) (node (lf 98530627489893313900199942) (lf 1130496976098770982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 972881980096708670) (lf 958565) (lf 958565)) (lf 126450682773515)) (node (node (lf 15369281699) (lf 100062672142390) (lf 15369281699) (lf 15369281699)) (node (lf 119311307530437) (lf 76972793364488) (lf 119311307530437) (lf 119311307530437)) (lf 3260687) (lf 100059182333976)) (node (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (node (lf 1810645) (lf 7010429357724455305228) (lf 1810645) (lf 1810645)) (lf 3391821) (lf 100066027552808)))) (node (node (node (node (lf 155659) (lf 1035922482765021228) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 125351037075528) (lf 1450033) (lf 1450033)) (node (lf 122060556402848) (lf 7231889365801174908940) (lf 122060556402848) (lf 122060556402848)) (lf 3375461)) (node (node (lf 1140957193) (lf 1026915279751708712) (lf 1140957193) (lf 1140957193)) (node (lf 105565935550622) (lf 1130488178260787212) (lf 105565935550622) (lf 105565935550622)) (node (lf 13355938164155175485482) (lf 972868785957175334) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 10469605387)) (node (node (lf 6375612447) (lf 819749697295401004) (lf 6375612447) (lf 6375612447)) (node (lf 12101532535098123534404) (lf 1130507971886301232) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 66528440295513) (lf 116557561364556)) (node (node (lf 57727112241189) (lf 8412697182392592056374) (lf 57727112241189) (lf 57727112241189)) (node (lf 14967054551) (lf 972868784883023880) (lf 14967054551) (lf 14967054551)) (lf 3457321) (lf 100060390408216))) (node (node (node (lf 873787397950750852) (lf 119857237147706) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1466515) (lf 125351439925320) (lf 1466515) (lf 1466515)) (node (lf 107598678076771388835266596) (lf 101165002719252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342703)) (node (node (lf 1220629) (lf 119852807700520) (lf 1220629) (lf 1220629)) (node (lf 106115624206496) (lf 1130496975293464602) (lf 106115624206496) (lf 106115624206496)) (node (lf 13503516619794991923246) (lf 8781541985277836836906) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328721960)) (node (node (lf 35736342700049) (lf 94563100852268) (lf 35736342700049) (lf 35736342700049)) (node (lf 12249124504285601103884) (lf 1130522266477199422) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1711431637323710524) (lf 1035947770391609434)) (node (node (lf 783720904639398026) (lf 119852807815226) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564384981) (lf 118759604551688) (lf 14564384981) (lf 14564384981)) (lf 3309873) (lf 963875879145439256))) (node (node (node (lf 40134926016521) (lf 117658213859400) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015777091751) (lf 9150611997831264501844) (lf 105015777091751) (lf 105015777091751)) (node (lf 65428391780391) (lf 7305658340891777351716) (lf 65428391780391) (lf 65428391780391)) (lf 3375485)) (node (node (lf 18143619751945) (lf 125351037042728) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 1130511269347491872) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056439) (lf 972886383511928902) (lf 2056439) (lf 2056439)) (lf 94567328989228)) (node (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 14430134467) (lf 138003205652568) (lf 14430134467) (lf 14430134467)) (lf 3547567) (lf 100066027552792)) (node (node (lf 97318390292645) (lf 125351439925306) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956933029675210) (lf 999917870841004040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408193) (lf 136347495530520))) (node (node (node (lf 9887652990688889487364) (lf 1117009266290393172) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11584834534455803985946) (lf 137999044263944) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1108016365720617126) (lf 891802893152731172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9328607256)) (node (node (lf 981871590655615114) (lf 1026940568519524392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217821735768159698950) (lf 1130512369261789222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 909834883848290372) (lf 8121147495) (lf 8121147495)) (lf 136348770959418)) (node (node (lf 1026915284114751620) (lf 7896071254737473241142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 882793492458504200) (lf 117112149942421) (lf 117112149942421)) (lf 3522841) (lf 5100601368)) (node (node (lf 4228243499) (lf 1116998268757835840) (lf 4228243499) (lf 4228243499)) (node (lf 6376087639) (lf 7969660049559096819724) (lf 6376087639) (lf 6376087639)) (lf 3424597) (lf 10469605416)))) (node (node (node (node (lf 548883) (lf 864791194482769974) (lf 548883) (lf 548883)) (node (lf 91880723694654925561987088) (lf 963886874261880904) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181492323) (lf 7010555458514021908492) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 3288473609) (lf 100059450884136) (lf 3288473609) (lf 3288473609)) (node (lf 35738356260913) (lf 138001058463756) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315742765) (lf 7305703380186586021930) (lf 7315742765) (lf 7315742765)) (lf 119857237549146)) (node (node (lf 10805829787) (lf 94563100737580) (lf 10805829787) (lf 10805829787)) (node (lf 50033081294923) (lf 1130525564072607792) (lf 50033081294923) (lf 50033081294923)) (lf 1693419988130267224) (lf 136347495530507)) (node (node (lf 26940786647049) (lf 105557948629050) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076798002144061571270) (lf 101166478606344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244331) (lf 4832313368))) (node (node (node (lf 2483101701) (lf 136349911810106) (lf 2483101701) (lf 2483101701)) (node (lf 12416606357) (lf 136347495776328) (lf 12416606357) (lf 12416606357)) (node (lf 129757741859012) (lf 101165405372442) (lf 129757741859012) (lf 129757741859012)) (lf 3473779)) (node (node (lf 14295408787) (lf 136347495383080) (lf 14295408787) (lf 14295408787)) (node (lf 5033746499) (lf 1130511268944838682) (lf 5033746499) (lf 5033746499)) (node (lf 16040960177) (lf 7969876242132420296752) (lf 16040960177) (lf 16040960177)) (lf 119856096297000)) (node (node (lf 106113677910173) (lf 1035922479140896812) (lf 106113677910173) (lf 106113677910173)) (node (lf 6375989319) (lf 1130514570298343492) (lf 6375989319) (lf 6375989319)) (lf 16779149532) (lf 1035953265466703883)) (node (node (lf 1417261) (lf 136347495497786) (lf 1417261) (lf 1417261)) (node (lf 136354006221012) (lf 972881979022753800) (lf 136354006221012) (lf 136354006221012)) (lf 3506487) (lf 105560230330392))) (node (node (node (lf 79791760605864921497911300) (lf 10469851208) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819292327) (lf 8486529214475047567450) (lf 12819292327) (lf 12819292327)) (node (lf 108203214782563847118798886) (lf 7969759141945038684196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473789)) (node (node (lf 1261056275853246472) (lf 116553870311464) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125908377182341) (lf 137999447556128) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056419) (lf 118759604682840) (lf 2056419) (lf 2056419)) (lf 1026920779927552054)) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 1744981) (lf 666609712007053320) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 10469605400)) (node (node (lf 130304007577741) (lf 136347495776314) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810525) (lf 130849266532360) (lf 1810525) (lf 1810525)) (lf 3162439) (lf 1117009263874179096))) (node (node (node (lf 94567463469188) (lf 1117012564825276506) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564735) (lf 138000118136840) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 7305676356389798494246) (lf 57731273498665) (lf 57731273498665)) (lf 116557561364504)) (node (node (lf 88521223397517) (lf 1035953265466703912) (lf 88521223397517) (lf 88521223397517)) (node (lf 15436792007) (lf 137999850209318) (lf 15436792007) (lf 15436792007)) (node (lf 974935) (lf 999906876395864132) (lf 974935) (lf 974935)) (lf 1035933474257109003)) (node (node (lf 88859811084653856798556166) (lf 864791191127326774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510330671253) (lf 765702099425329160) (lf 121510330671253) (lf 121510330671253)) (lf 3293467) (lf 126450682626072)) (node (node (lf 7449600047) (lf 8486457142587358347328) (lf 7449600047) (lf 7449600047)) (node (lf 14967070935) (lf 6125012663782550487052) (lf 14967070935) (lf 14967070935)) (lf 3424599) (lf 126454307012648)))) (node (node (node (node (lf 1335429) (lf 1026920781068402742) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 1117009263874179144) (lf 11879702701) (lf 11879702701)) (node (lf 15504007363) (lf 7969786150348663422988) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 1220755) (lf 954863182198259752) (lf 1220755) (lf 1220755)) (node (lf 11806208975238779502624) (lf 1130534357749841932) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1941733) (lf 882806693443436586) (lf 1941733) (lf 1941733)) (lf 136349911810055)) (node (node (lf 1302683) (lf 94565114003500) (lf 1302683) (lf 1302683)) (node (lf 99740291233317385788735498) (lf 138001998348358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905708208312) (lf 1035944469373550603)) (node (node (lf 10920940892388331929636) (lf 981890277923356730) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48934106603545) (lf 93465468026888) (lf 48934106603545) (lf 48934106603545)) (lf 3391789) (lf 119852807700504))) (node (node (node (lf 13221601413) (lf 963875883843240000) (lf 13221601413) (lf 13221601413)) (node (lf 101167016476820) (lf 1117009263874179148) (lf 101167016476820) (lf 101167016476820)) (node (lf 129757741613220) (lf 855771897110446112) (lf 129757741613220) (lf 129757741613220)) (lf 3408249)) (node (node (lf 954848892909928580) (lf 981890277923356712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1130525562596212762) (lf 15235326147) (lf 15235326147)) (node (lf 958563) (lf 1071953475720249392) (lf 958563) (lf 958563)) (lf 126453166161960)) (node (node (lf 105563922088092) (lf 1026915279751970860) (lf 105563922088092) (lf 105563922088092)) (node (lf 5839167571) (lf 1130522267014070342) (lf 5839167571) (lf 5839167571)) (lf 210014640521278) (lf 126450951569419)) (node (node (lf 59926672416811) (lf 136347495530554) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232909905947) (lf 972885277557686280) (lf 52232909905947) (lf 52232909905947)) (lf 3440955) (lf 117653516124184))) (node (node (node (lf 221195) (lf 119857237147724) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 9150621013826612281444) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805726941383) (lf 7969786163542802956324) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 10404224882845061103626) (lf 7114162216) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026937276495052932) (lf 1130514568150859812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859763) (lf 7969876249829001691198) (lf 1859763) (lf 1859763)) (lf 116557561364538)) (node (node (lf 55528357437477) (lf 963870381587251254) (lf 55528357437477) (lf 55528357437477)) (node (lf 102762974726248130400632900) (lf 792710503452475400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293453) (lf 125354795368472)) (node (node (lf 1062944631225090188) (lf 981890277923422272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1567303803656110156) (lf 6124985642184786214924) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3457353) (lf 1117012562409111576))) (node (node (node (lf 385055) (lf 1117019161895043174) (lf 385055) (lf 385055)) (node (lf 4362592315) (lf 138001863180296) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738633) (lf 7969786164642314584102) (lf 66527500738633) (lf 66527500738633)) (lf 10469310475)) (node (node (lf 121506572181645) (lf 136347495776296) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 1130507971483648042) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130791) (lf 972886378143219782) (lf 16712130791) (lf 16712130791)) (lf 5100863499)) (node (node (lf 127005875364007) (lf 963870381587365942) (lf 127005875364007) (lf 127005875364007)) (node (lf 990909030104334484) (lf 882795691481792520) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277089) (lf 864785690750451736)) (node (node (lf 16040468655) (lf 981890278997311552) (lf 16040468655) (lf 16040468655)) (node (lf 122610177982622) (lf 7305604284502109274124) (lf 122610177982622) (lf 122610177982622)) (lf 3440987) (lf 94568469446700))))) (node (node (node (node (node (lf 155653) (lf 963864888726962220) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 116553870311496) (lf 16040452263) (lf 16040452263)) (node (lf 14832836769) (lf 738667311682322444) (lf 14832836769) (lf 14832836769)) (lf 3277151)) (node (node (lf 1433739) (lf 954857684640038952) (lf 1433739) (lf 1433739)) (node (lf 106115691372719) (lf 16845176840) (lf 106115691372719) (lf 106115691372719)) (node (lf 13355938164705535475786) (lf 7969849215037097885734) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 105563585773579)) (node (node (lf 1302559) (lf 7822239236948668891180) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 138000118644778) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577650871) (lf 1071975465952804952) (lf 16577650871) (lf 16577650871)) (lf 126453166161992)) (node (node (lf 1035927981531652258) (lf 1116992771199664182) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104419557713788998) (lf 101166210138120) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227943) (lf 1116987273641295896))) (node (node (node (lf 1335443) (lf 10469605434) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 119853881704520) (lf 3959873587) (lf 3959873587)) (node (lf 57731139018789) (lf 891789699013197836) (lf 57731139018789) (lf 57731139018789)) (lf 3506539)) (node (node (lf 1466515) (lf 105557411708968) (lf 1466515) (lf 1466515)) (node (lf 106115288670369) (lf 1130491477735243802) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960527) (lf 7969876238833885413418) (lf 7449960527) (lf 7449960527)) (lf 9328607272)) (node (node (lf 14966841503) (lf 7896071249239915102252) (lf 14966841503) (lf 14966841503)) (node (lf 119860392116362) (lf 1130511271360757822) (lf 119860392116362) (lf 119860392116362)) (lf 893021) (lf 1117010364661170262)) (node (node (lf 90068884478223274941366282) (lf 5100863546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972287513) (lf 104465953177608) (lf 48933972287513) (lf 48933972287513)) (lf 3211569) (lf 105557948629016))) (node (node (node (lf 319495) (lf 1116998271174115392) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 963886875604074580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427989127207) (lf 6494001601647080685604) (lf 65427989127207) (lf 65427989127207)) (lf 3539321)) (node (node (lf 14362787986) (lf 116553870278696) (lf 14362787986) (lf 14362787986)) (node (lf 8338874188302428700867) (lf 1130500274231050272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811059) (lf 972885284000301124) (lf 811059) (lf 811059)) (lf 94562832187403)) (node (node (lf 11208532131) (lf 954857686116761644) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 1130525565817438282) (lf 14295916739) (lf 14295916739)) (lf 3318163) (lf 136348770959466)) (node (node (lf 90673421238059478307651596) (lf 1026940568519524410) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12765570287405265141786) (lf 1071965570347876360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277119) (lf 136347495497752))) (node (node (node (lf 1400971) (lf 963886878959517780) (lf 1400971) (lf 1400971)) (node (lf 32439015923739) (lf 138003608412254) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108016365720846502) (lf 855774096133701668) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539327)) (node (node (lf 120407060603027) (lf 1026938369496236072) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 1130500274633703462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958549) (lf 1071961172301643838) (lf 958549) (lf 958549)) (lf 7114014731)) (node (node (lf 11611185285) (lf 1116992771199549494) (lf 11611185285) (lf 11611185285)) (node (lf 119311307530389) (lf 972858889278226440) (lf 119311307530389) (lf 119311307530389)) (lf 3293455) (lf 3892641816)) (node (node (lf 4228259887) (lf 963875879145537600) (lf 4228259887) (lf 4228259887)) (node (lf 1810589) (lf 7231790286609372577804) (lf 1810589) (lf 1810589)) (lf 3440973) (lf 10469457960)))) (node (node (node (node (lf 286731) (lf 94568469839916) (lf 286731) (lf 286731)) (node (lf 35737416605737) (lf 126450682921032) (lf 35737416605737) (lf 35737416605737)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 2214731789) (lf 1035922479140667432) (lf 2214731789) (lf 2214731789)) (node (lf 105565935485086) (lf 1130491476795719692) (lf 105565935485086) (lf 105565935485086)) (node (lf 1941613) (lf 999890383721447462) (lf 1941613) (lf 1941613)) (lf 116558702215179)) (node (node (lf 4228112411) (lf 9150404810258172526636) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527523827993837576) (lf 1130512369932877872) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13872496543863466164312) (lf 119856096297036)) (node (node (lf 26940786663433) (lf 981884781439172662) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564384967) (lf 91266444738568) (lf 14564384967) (lf 14564384967)) (lf 3522857) (lf 954863182198259736))) (node (node (node (lf 1089541) (lf 125354795368506) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 1117018059967332424) (lf 12282388643) (lf 12282388643)) (node (lf 107598678076773038304034852) (lf 7231979442191768993812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3482023)) (node (node (lf 1243006692703223812) (lf 125351036928040) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115221553312) (lf 1130500273828397082) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911023) (lf 909820590197129258) (lf 16040911023) (lf 16040911023)) (lf 5100601355)) (node (node (lf 10625612834976808763408) (lf 954857684640268332) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5302214727) (lf 1130525565012131902) (lf 5302214727) (lf 5302214727)) (lf 2056429) (lf 119856096428122)) (node (node (lf 95669055742090) (lf 125351037042746) (lf 95669055742090) (lf 95669055742090)) (node (lf 136903762043093) (lf 12348882952) (lf 136903762043093) (lf 136903762043093)) (lf 3359031) (lf 981890277923356696))) (node (node (node (lf 40134926082057) (lf 119857237147720) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819308727) (lf 1117009263874359380) (lf 12819308727) (lf 12819308727)) (node (lf 61029808136231) (lf 747687705076613156) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 48930482233365) (lf 126450682888232) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042054213) (lf 1130512368859136032) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023651) (lf 108864000032838) (lf 2023651) (lf 2023651)) (lf 1116987273641295883)) (node (node (lf 11476983971) (lf 1026915280154820652) (lf 11476983971) (lf 11476983971)) (node (lf 14430134419) (lf 1130534362850115672) (lf 14430134419) (lf 14430134419)) (lf 3383707) (lf 10469457944)) (node (node (lf 97318390292621) (lf 1117018059967332410) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224371956933029675162) (lf 118754235842568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440961) (lf 963886874261880856))) (node (node (node (lf 9887797105876965343236) (lf 1117010365802020950) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362575931) (lf 137999446966280) (lf 4362575931) (lf 4362575931)) (node (lf 9076870067985174806694) (lf 972867686445547556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105557411430411)) (node (node (lf 981870491076804746) (lf 1035947767908483112) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 127008023044291) (lf 1130514568285077542) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147479) (lf 8191327254005001420868) (lf 8121147479) (lf 8121147479)) (lf 105557948629003)) (node (node (lf 1368103) (lf 8043645207327418089526) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 891800691847462920) (lf 121510599237829) (lf 121510599237829)) (lf 3195163) (lf 116553870016536)) (node (node (lf 7449468971) (lf 7896161332227578953792) (lf 7449468971) (lf 7449468971)) (node (lf 6376087631) (lf 8191020978444014092300) (lf 6376087631) (lf 6376087631)) (lf 3490133) (lf 116558702215208)))) (node (node (node (node (lf 548899) (lf 100066027700278) (lf 548899) (lf 548899)) (node (lf 11215841098488869093392) (lf 1026937269984591944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15504023779) (lf 7231916387398939181068) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 3288604689) (lf 864791188308672552) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 1130507969470382092) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693645) (lf 7453277332776530870314) (lf 7315693645) (lf 7315693645)) (lf 126454307012619)) (node (node (lf 1319071) (lf 954857684640153644) (lf 1319071) (lf 1319071)) (node (lf 58829979623499) (lf 138000521297968) (lf 58829979623499) (lf 58829979623499)) (lf 136905775325369) (lf 136348770959436)) (node (node (lf 57727649128485) (lf 105558217064506) (lf 57727649128485) (lf 57727649128485)) (node (lf 1777753) (lf 882798990016725000) (lf 1777753) (lf 1777753)) (lf 3260715) (lf 5100748824))) (node (node (node (lf 4630585349) (lf 105563585839168) (lf 4630585349) (lf 4630585349)) (node (lf 12416491669) (lf 1026937269984591948) (lf 12416491669) (lf 12416491669)) (node (lf 129757741858980) (lf 972862188887408666) (lf 129757741858980) (lf 129757741858980)) (lf 3506547)) (node (node (lf 10537312389) (lf 105557948629032) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 1130512368456482842) (lf 13356277955) (lf 13356277955)) (node (lf 1958065) (lf 882802290967740464) (lf 1958065) (lf 1958065)) (lf 125351036780555)) (node (node (lf 10805829789) (lf 94565114118188) (lf 10805829789) (lf 10805829789)) (node (lf 7449731143) (lf 1130525565414785092) (lf 7449731143) (lf 7449731143)) (lf 7449862207) (lf 1035953267949748324)) (node (node (lf 26941055131685) (lf 125351037075514) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 104460584468488) (lf 1794139) (lf 1794139)) (lf 3522871) (lf 1116998268757737496))) (node (node (node (lf 79791760605869320014209030) (lf 136349911810120) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 9076653869361651925158) (lf 9150612001129799385178) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407143526599) (lf 765702103586127908) (lf 131407143526599) (lf 131407143526599)) (lf 3506557)) (node (node (lf 10330573015638421438472) (lf 117653516156968) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125358554259650) (lf 1130534359092019232) (lf 125358554259650) (lf 125358554259650)) (node (lf 2056403) (lf 122058139566174) (lf 2056403) (lf 2056403)) (lf 1035927976698888203)) (node (node (lf 15235113123) (lf 864791188308705334) (lf 15235113123) (lf 15235113123)) (node (lf 48933972369477) (lf 693631310173929480) (lf 48933972369477) (lf 48933972369477)) (lf 3293449) (lf 116558702215192)) (node (node (lf 792728653582860428) (lf 105558217130048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6241869909) (lf 5682263784414951669772) (lf 6241869909) (lf 6241869909)) (lf 3227975) (lf 117654858416152))) (node (node (node (lf 94568470126730) (lf 125354795417700) (lf 94568470126730) (lf 94568470126730)) (node (lf 35738356244535) (lf 138000520839176) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755017) (lf 8781415882289246978086) (lf 66527500755017) (lf 66527500755017)) (lf 119856096296984)) (node (node (lf 86322065875085) (lf 125351439925288) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200121538) (lf 1130534359494672422) (lf 126458200121538) (lf 126458200121538)) (node (lf 974903) (lf 1071964470836527172) (lf 974903) (lf 974903)) (lf 105560230330379)) (node (node (lf 88859811120685952419553286) (lf 9150449851752004452406) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990910679573217476) (lf 792723697592205320) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178785) (lf 7113867288)) (node (node (lf 11879702699) (lf 954868681233039424) (lf 11879702699) (lf 11879702699)) (node (lf 14967070879) (lf 6272586616372495335436) (lf 14967070879) (lf 14967070879)) (lf 3490135) (lf 10469851176)))) (node (node (node (node (lf 1597573) (lf 100066027978806) (lf 1597573) (lf 1597573)) (node (lf 12953460911) (lf 1026938369496236104) (lf 12953460911) (lf 12953460911)) (node (lf 15504007331) (lf 792710507210866700) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 10403094675) (lf 981884780365135912) (lf 10403094675) (lf 10403094675)) (node (lf 1441187618913386528) (lf 1130488178797658132) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1941677) (lf 101166479114282) (lf 1941677) (lf 1941677)) (lf 136349911810059)) (node (node (lf 12819095707) (lf 1116987273641410604) (lf 12819095707) (lf 12819095707)) (node (lf 119860392116362) (lf 138002266783818) (lf 119860392116362) (lf 119860392116362)) (lf 136905708208312) (lf 1117009263874179083)) (node (node (lf 10920940892388331913224) (lf 1026926274868150330) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 66526426882121) (lf 101166881308680) (lf 66526426882121) (lf 66526426882121)) (lf 3440941) (lf 125351036928024))) (node (node (node (lf 11074183301) (lf 981890282352754752) (lf 11074183301) (lf 11074183301)) (node (lf 11946721428) (lf 1035953265466703948) (lf 11946721428) (lf 11946721428)) (node (lf 1892455) (lf 7305793446681575456800) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 14429905043) (lf 1026926274868150312) (lf 14429905043) (lf 14429905043)) (node (lf 13624729795) (lf 137999044902938) (lf 13624729795) (lf 13624729795)) (node (lf 958547) (lf 999903583229689918) (lf 958547) (lf 958547)) (lf 7113867275)) (node (node (lf 1335331) (lf 94565114150956) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 1130525565549002822) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 1117019159478976523)) (node (node (lf 24741897609229) (lf 1026937269984591930) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 107759119400968) (lf 52232909840411) (lf 52232909840411)) (lf 3473723) (lf 119852807815192))) (node (node (node (lf 352267) (lf 125354795368524) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 1117018059967381604) (lf 16711688377) (lf 16711688377)) (node (lf 135805726941351) (lf 792723701350400036) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 10404368998033136959498) (lf 136347495530536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125358554259588) (lf 1130525563267301412) (lf 125358554259588) (lf 125358554259588)) (node (lf 1728691) (lf 882809987549134910) (lf 1728691) (lf 1728691)) (lf 119856096297018)) (node (node (lf 10773096719422698307588) (lf 981884780365168694) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 102762974726248130400632852) (lf 882782497342062600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162383) (lf 10469851160)) (node (node (lf 1062946280693858444) (lf 1026926274868215872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1810651) (lf 6272559594774731063308) (lf 1810651) (lf 1810651)) (lf 3490121) (lf 1117018059967332376))) (node (node (node (lf 647199) (lf 136349911810154) (lf 647199) (lf 647199)) (node (lf 4362592311) (lf 138001997414408) (lf 4362592311) (lf 4362592311)) (node (lf 66527500738601) (lf 792724800862027814) (lf 66527500738601) (lf 66527500738601)) (lf 10470121512)) (node (node (lf 990879889489084564) (lf 819749694074175532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745223) (lf 1130512369530224682) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712130775) (lf 999907975907491910) (lf 16712130775) (lf 16712130775)) (lf 116553870278663)) (node (node (lf 100067236438178) (lf 981884780365283382) (lf 100067236438178) (lf 100067236438178)) (node (lf 990910679573102740) (lf 891802890870751240) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178789) (lf 94562832187416)) (node (node (lf 11745452199) (lf 1026926275271098432) (lf 11745452199) (lf 11745452199)) (node (lf 1827037) (lf 7453178237092054122508) (lf 1827037) (lf 1827037)) (lf 3473755) (lf 864785696924631084))))) (node (node (node (node (node (lf 286725) (lf 981879287236476972) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 117653516157000) (lf 16040583343) (lf 16040583343)) (node (lf 1810593) (lf 7453232280287582666764) (lf 1810593) (lf 1810593)) (lf 3318163)) (node (node (lf 1433759) (lf 963864884028997672) (lf 1433759) (lf 1433759)) (node (lf 106115691372703) (lf 138004682096648) (lf 106115691372703) (lf 106115691372703)) (node (lf 13355938164705535475754) (lf 882796793409601574) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 10470121544)) (node (node (lf 2214846491) (lf 8043600165833586163756) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 1130534359763107882) (lf 57729259970569) (lf 57729259970569)) (lf 1117028512710705334) (lf 136347495497739)) (node (node (lf 26940786663461) (lf 1026920777310109750) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564384979) (lf 855775192826560520) (lf 14564384979) (lf 14564384979)) (lf 3309863) (lf 100059450884120))) (node (node (node (lf 1597587) (lf 116558702215226) (lf 1597587) (lf 1597587)) (node (lf 1499315) (lf 1117012562409111624) (lf 1499315) (lf 1499315)) (node (lf 107598678076773038304280644) (lf 972854492306014220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211631)) (node (node (lf 1728659) (lf 4832313384) (lf 1728659) (lf 1728659)) (node (lf 106115624272048) (lf 1130493676758532122) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449960495) (lf 882798992432857130) (lf 7449960495) (lf 7449960495)) (lf 105557411561483)) (node (node (lf 1318945) (lf 8486367059599694495788) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 1130512370872401982) (lf 51132458639373) (lf 51132458639373)) (lf 892989) (lf 1026940571136852058)) (node (node (lf 90068884532267570048622602) (lf 116553870278714) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526426865689) (lf 107764488110088) (lf 66526426865689) (lf 66526426865689)) (lf 3244337) (lf 105558217064472))) (node (node (node (lf 581639) (lf 10469605448) (lf 581639) (lf 581639)) (node (lf 1396180759832092722) (lf 9150548947436481200212) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 57731273252903) (lf 828753601907441700) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 14362787998) (lf 117653516124200) (lf 14362787998) (lf 14362787998)) (node (lf 1613893) (lf 138001058627616) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 107764488405060) (lf 679987) (lf 679987)) (lf 94567328743468)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 138002266128458) (lf 14295916691) (lf 14295916691)) (lf 3449251) (lf 10469310488)) (node (node (lf 90673421238057828838834188) (lf 1035947767908483130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610379350171) (lf 972888576092618760) (lf 122610379350171) (lf 122610379350171)) (lf 3350935) (lf 116553870311448))) (node (node (node (lf 1663115) (lf 981901277469032532) (lf 1663115) (lf 1663115)) (node (lf 11584834534455804051498) (lf 137998104625160) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1071983720075411622) (lf 7969876235535350530084) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10470121496)) (node (node (lf 711654513434574986) (lf 1035945568885194792) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821732469624815622) (lf 138001058676774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543)) (lf 9329000506)) (node (node (lf 15369347237) (lf 864791188845625398) (lf 15369347237) (lf 15369347237)) (node (lf 121510330785989) (lf 891797393312530440) (lf 121510330785989) (lf 121510330785989)) (lf 3195157) (lf 105557411561496)) (node (node (lf 7449485359) (lf 1035933474257207360) (lf 7449485359) (lf 7449485359)) (node (lf 14832803997) (lf 7305577262904345001996) (lf 14832803997) (lf 14832803997)) (lf 3490125) (lf 105563585773608)))) (node (node (node (node (lf 548875) (lf 1116987276057837612) (lf 548875) (lf 548875)) (node (lf 26941055115281) (lf 7114162248) (lf 26941055115281) (lf 26941055115281)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 3288473613) (lf 94565113888808) (lf 3288473613) (lf 3288473613)) (node (lf 105015575691422) (lf 1130496974353940492) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315742821) (lf 1071947978162110502) (lf 7315742821) (lf 7315742821)) (lf 117658213859339)) (node (node (lf 6375596059) (lf 864785690750566444) (lf 6375596059) (lf 6375596059)) (node (lf 12101532535098123517960) (lf 1130514568956166192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1693419988264583272) (lf 126450682920971)) (node (node (lf 57727649128487) (lf 9150611981338590085174) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134471) (lf 1071947978161569800) (lf 14430134471) (lf 14430134471)) (lf 3162411) (lf 100062672109592))) (node (node (node (lf 872488965) (lf 126454307012666) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 126450951569480) (lf 12282388627) (lf 12282388627)) (node (lf 125909316706469) (lf 855765300040679444) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 10182981044251920580612) (lf 126450682773544) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 138001058578458) (lf 1597507) (lf 1597507)) (node (lf 16040902830) (lf 972870984980430890) (lf 16040902830) (lf 16040902830)) (lf 116553870016523)) (node (node (lf 1297054836638023696) (lf 963864884029227052) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6375989323) (lf 138001460822078) (lf 6375989323) (lf 6375989323)) (lf 2056413) (lf 1117012562409111563)) (node (node (lf 94569476931722) (lf 126450682888250) (lf 94569476931722) (lf 94569476931722)) (node (lf 16711885015) (lf 882809985133166600) (lf 16711885015) (lf 16711885015)) (lf 3408183) (lf 1026926274868150296))) (node (node (node (lf 79790579942186610048679940) (lf 125354795368520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416639143) (lf 9150611998930776129622) (lf 12416639143) (lf 12416639143)) (node (lf 65427854647335) (lf 8781397866791225835556) (lf 65427854647335) (lf 65427854647335)) (lf 3416479)) (node (node (lf 48929945329673) (lf 7114129448) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 1130514567882424352) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 1116987274916986924)) (node (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 14698569923) (lf 138003608305758) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 105563585773592)) (node (node (lf 95119232770189) (lf 126450951569466) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956933029609626) (lf 1071975465952673800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522881) (lf 981901273039798296))) (node (node (node (lf 774704907278172292) (lf 1026940572277702746) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094124077) (lf 137999715434504) (lf 4094124077) (lf 4094124077)) (node (lf 66527500755045) (lf 1071946878650482724) (lf 66527500755045) (lf 66527500755045)) (lf 9328721944)) (node (node (lf 981871590588432522) (lf 119853881704488) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14362927298) (lf 1130522264866586662) (lf 14362927298) (lf 14362927298)) (node (lf 8121147447) (lf 972885278631592004) (lf 8121147447) (lf 8121147447)) (lf 1026926274868150283)) (node (node (lf 56628540153895) (lf 8412580088802280210486) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510599237781) (lf 87967909806088) (lf 121510599237781) (lf 121510599237781)) (lf 3244315) (lf 117653515862040)) (node (node (lf 4228243495) (lf 8043735284817523802176) (lf 4228243495) (lf 4228243495)) (node (lf 6376087583) (lf 666609717644263436) (lf 6376087583) (lf 6376087583)) (lf 3539285) (lf 119857237147688)))) (node (node (node (node (lf 1138821) (lf 100066027733046) (lf 1138821) (lf 1138821)) (node (lf 11215908654132681342992) (lf 1035944469373550664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 1204243) (lf 100060390408232) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702576) (lf 1130514566540247052) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693613) (lf 7969786166841337839658) (lf 7315693613) (lf 7315693613)) (lf 10469851143)) (node (node (lf 12819112095) (lf 963864884029112364) (lf 12819112095) (lf 12819112095)) (node (lf 58829979639883) (lf 1130534360165761072) (lf 58829979639883) (lf 58829979639883)) (lf 16712122584) (lf 981901276328181844)) (node (node (lf 57727112224777) (lf 954868679756480570) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106603593) (lf 891806189405683720) (lf 48934106603593) (lf 48934106603593)) (lf 3309867) (lf 116553870163992))) (node (node (node (lf 10000375941) (lf 105563585871936) (lf 10000375941) (lf 10000375941)) (node (lf 12349489316) (lf 1035944469373550668) (lf 12349489316) (lf 12349489316)) (node (lf 125909249589412) (lf 101165808025632) (lf 125909249589412) (lf 125909249589412)) (lf 3252619)) (node (node (lf 14295474325) (lf 105558217064488) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 1130514567479771162) (lf 13624713411) (lf 13624713411)) (node (lf 1941681) (lf 891809490222497840) (lf 1941681) (lf 1941681)) (lf 125353654517800)) (node (node (lf 12953329823) (lf 1116987273641525292) (lf 12953329823) (lf 12953329823)) (node (lf 7449862223) (lf 1130534361507938372) (lf 7449862223) (lf 7449862223)) (lf 210014640652382) (lf 1117018059967332363)) (node (node (lf 33538393350187) (lf 126450682921018) (lf 33538393350187) (lf 33538393350187)) (node (lf 52233044189211) (lf 891820483057057800) (lf 52233044189211) (lf 52233044189211)) (lf 3359035) (lf 5100863512))) (node (node (node (lf 1138699) (lf 116558702215244) (lf 1138699) (lf 1138699)) (node (lf 12953526455) (lf 1035947768177016922) (lf 12953526455) (lf 12953526455)) (node (lf 131407143526567) (lf 7010555471708161441828) (lf 131407143526567) (lf 131407143526567)) (lf 3539325)) (node (node (lf 1269787) (lf 119852807847976) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 1130500274499485732) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056371) (lf 130854232637544) (lf 2056371) (lf 2056371)) (lf 100064887128118)) (node (node (lf 8338730055520019054755) (lf 100060390441014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132995625029) (lf 738667307118723080) (lf 51132995625029) (lf 51132995625029)) (lf 3178765) (lf 117658213859352)) (node (node (lf 1062946280693907620) (lf 954868679756546112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6241869901) (lf 5903624713299868942348) (lf 6241869901) (lf 6241869901)) (lf 3293511) (lf 1117010363385823256))) (node (node (node (lf 139275) (lf 1117018062383415396) (lf 139275) (lf 139275)) (node (lf 35738356244527) (lf 16845832200) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500754985) (lf 828759099599880230) (lf 66527500754985) (lf 66527500754985)) (lf 125353654517784)) (node (node (lf 88521223348365) (lf 1117018059967332392) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 1130500274902138922) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 909835983359918150) (lf 7986798647) (lf 7986798647)) (lf 1116998268757737483)) (node (node (lf 88859811120685952352403462) (lf 100060658991158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990910679573217428) (lf 101166075904008) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211553) (lf 136347495235608)) (node (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (node (lf 14967038111) (lf 6493947545257412608012) (lf 14967038111) (lf 14967038111)) (lf 3359067) (lf 136349911810088)))) (node (node (node (node (lf 1204363) (lf 1116992773615976502) (lf 1204363) (lf 1204363)) (node (lf 12953460909) (lf 1035945568885194824) (lf 12953460909) (lf 12953460909)) (node (lf 1035953273856082082) (lf 101164465848332) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391851)) (node (node (lf 12013707411) (lf 1026920777309929512) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 1130496974890811412) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676909) (lf 7231979454286396899370) (lf 15906676909) (lf 15906676909)) (lf 136349911965816)) (node (node (lf 14966579355) (lf 864785691287486508) (lf 14966579355) (lf 14966579355)) (node (lf 13624688778) (lf 138003608961118) (lf 13624688778) (lf 13624688778)) (lf 16711876792) (lf 1117009265149542484)) (node (node (lf 1400875) (lf 1035933474257109050) (lf 1400875) (lf 1400875)) (node (lf 48934106505241) (lf 891809487940616200) (lf 48934106505241) (lf 48934106505241)) (lf 3457325) (lf 126450682773528))) (node (node (node (lf 13221666949) (lf 1026926278626541632) (lf 13221666949) (lf 13221666949)) (node (lf 12349374612) (lf 125351439925324) (lf 12349374612) (lf 12349374612)) (node (lf 57731273482279) (lf 882793494874718240) (lf 57731273482279) (lf 57731273482279)) (lf 3449251)) (node (node (lf 14429905055) (lf 105560230330408) (lf 14429905055) (lf 14429905055)) (node (lf 14161600707) (lf 1130534358689366042) (lf 14161600707) (lf 14161600707)) (node (lf 958515) (lf 104465953521726) (lf 958515) (lf 958515)) (lf 136347495235595)) (node (node (lf 2617548835) (lf 1116987273641558060) (lf 2617548835) (lf 2617548835)) (node (lf 6107619411) (lf 138001997692998) (lf 6107619411) (lf 6107619411)) (lf 3219847) (lf 1117019160754192486)) (node (node (lf 26941055082509) (lf 1035944469373550650) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033349713947) (lf 1071964470836232200) (lf 50033349713947) (lf 50033349713947)) (lf 3506491) (lf 125351037042712))) (node (node (node (lf 614411) (lf 126454307012684) (lf 614411) (lf 614411)) (node (lf 136352328261814) (lf 1117019159479009382) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143297191) (lf 8781442902787499622436) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 10404369013426501148682) (lf 1026937269984591912) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 137999715991588) (lf 1630279) (lf 1630279)) (node (lf 1126035161941164210) (lf 7969885257028256448574) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 125351036928011)) (node (node (lf 11611185315) (lf 1026920777309962294) (lf 11611185315) (lf 11611185315)) (node (lf 102762974726246480931749908) (lf 891789696731021320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211535) (lf 136349911810072)) (node (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (lf 3195211) (lf 136347495776280))) (node (node (node (lf 647215) (lf 94561892663336) (lf 647215) (lf 647215)) (node (lf 4362592287) (lf 138002265882632) (lf 4362592287) (lf 4362592287)) (node (lf 57731139051561) (lf 891813892429758502) (lf 57731139051561) (lf 57731139051561)) (lf 94568469331979)) (node (node (lf 990879889489084556) (lf 7084369473998944649260) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 1130514568553513002) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130743) (lf 1071965570348154950) (lf 16712130743) (lf 16712130743)) (lf 116553870278667)) (node (node (lf 126455515504802) (lf 1026920777310076982) (lf 126455515504802) (lf 126455515504802)) (node (lf 1761367) (lf 90166933094408) (lf 1761367) (lf 1761367)) (lf 3195173) (lf 94563100622872)) (node (node (lf 12819226795) (lf 9150611986836148224064) (lf 12819226795) (lf 12819226795)) (node (lf 1827033) (lf 720652913172807692) (lf 1827033) (lf 1827033)) (lf 3490139) (lf 94568469561388))))) (node (node (node (node (node (lf 548869) (lf 1026915283510263852) (lf 548869) (lf 548869)) (node (lf 8781505959783715651750) (lf 119852807848008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777825) (lf 6494019602851450667020) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 11678236810) (lf 981879282806915112) (lf 11678236810) (lf 11678236810)) (node (lf 105565935550638) (lf 1130484879725854732) (lf 105565935550638) (lf 105565935550638)) (node (lf 13355929156955920744490) (lf 891803992664358950) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 10469605383)) (node (node (lf 4228128799) (lf 8412535047308448284716) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 138001058758704) (lf 57730333745161) (lf 57730333745161)) (lf 2039929) (lf 136348770959432)) (node (node (lf 22542605918217) (lf 8412670160794827784246) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881991) (lf 891803990382395400) (lf 122610110881991) (lf 122610110881991)) (lf 3326247) (lf 864791188308672536))) (node (node (node (lf 1597603) (lf 117658213859386) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 1035953265466703944) (lf 1466531) (lf 1466531)) (node (lf 107598678076773038304280612) (lf 792714905257377812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 14161240211) (lf 116553870164008) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272032) (lf 1130494776270176282) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449927759) (lf 891806191687614506) (lf 7449927759) (lf 7449927759)) (lf 105562444922920)) (node (node (lf 35736342749209) (lf 9150449846254446313516) (lf 35736342749209) (lf 35736342749209)) (node (lf 100344827939107644646129676) (lf 1130514569895690302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 761917) (lf 1035947767908483083)) (node (node (lf 90068884532267569981440010) (lf 117653516124218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426767385) (lf 108863999754248) (lf 66526426767385) (lf 66526426767385)) (lf 3260721) (lf 954868679756480536))) (node (node (node (lf 22541666230281) (lf 116558702215240) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639155) (lf 8486484175180238897236) (lf 12416639155) (lf 12416639155)) (node (lf 61029808365607) (lf 7010510435711887654948) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 117659959279762) (lf 119852807815208) (lf 117659959279762) (lf 117659959279762)) (node (lf 46734412161093) (lf 1130507970812559392) (lf 46734412161093) (lf 46734412161093)) (node (lf 13651122103079349665842) (lf 1071964475802632260) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035922479140667403)) (node (node (lf 12013838499) (lf 8412697176895033917484) (lf 12013838499) (lf 12013838499)) (node (lf 14698602707) (lf 1130534361910591562) (lf 14698602707) (lf 14698602707)) (lf 3514795) (lf 94568469331992)) (node (node (lf 90673421238059478307602444) (lf 119853881704506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610245066907) (lf 111057654333448) (lf 122610245066907) (lf 122610245066907)) (lf 3375425) (lf 119852807847960))) (node (node (node (lf 1155085) (lf 116558702395476) (lf 1155085) (lf 1155085)) (node (lf 11584834534455804051482) (lf 137998641561608) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108012517094375590) (lf 882795693897973796) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94560952975371)) (node (node (lf 8043492070650799079562) (lf 1117010363385823272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768226848774) (lf 1130507971215212582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 991351) (lf 891820485338775620) (lf 991351) (lf 991351)) (lf 136347495383051)) (node (node (lf 15369281669) (lf 7822284278442500816950) (lf 15369281669) (lf 15369281669)) (node (lf 121510330785941) (lf 972862187813158920) (lf 121510330785941) (lf 121510330785941)) (lf 3490073) (lf 4832165912)) (node (node (lf 3154468903) (lf 105560230428736) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3391829) (lf 10469572648)))) (node (node (node (node (lf 286739) (lf 100066027585590) (lf 286739) (lf 286739)) (node (lf 35737416572945) (lf 136347495530568) (lf 35737416572945) (lf 35737416572945)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 2214731785) (lf 1116987273641295912) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 1130500272888872972) (lf 1581121) (lf 1581121)) (node (lf 7315742797) (lf 7010555475006696325162) (lf 7315742797) (lf 7315742797)) (lf 119857237147659)) (node (node (lf 6375858207) (lf 94562832302124) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1130522265537675312) (lf 1663051) (lf 1663051)) (lf 1693419988264583256) (lf 9329000524)) (node (node (lf 57727112241161) (lf 1116992771199942710) (lf 57727112241161) (lf 57727112241161)) (node (lf 14967038151) (lf 792726996127137800) (lf 14967038151) (lf 14967038151)) (lf 3195179) (lf 105557411708952))) (node (node (node (lf 1409359877) (lf 10469851194) (lf 1409359877) (lf 1409359877)) (node (lf 12416606373) (lf 1117019159478976584) (lf 12416606373) (lf 12416606373)) (node (lf 130307497435301) (lf 972858890352525332) (lf 130307497435301) (lf 130307497435301)) (lf 3391859)) (node (node (lf 10537312403) (lf 7114014760) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 1130507970409906202) (lf 5033730115) (lf 5033730115)) (node (lf 1958125) (lf 101166881767472) (lf 1958125) (lf 1958125)) (lf 116557561364520)) (node (node (lf 1297071879269629968) (lf 1026915279751938092) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7449731147) (lf 1130534361105285182) (lf 7449731147) (lf 7449731147)) (lf 1941725) (lf 1117012563684425818)) (node (node (lf 95668988559498) (lf 7114129466) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711885013) (lf 891817184522125320) (lf 16711885013) (lf 16711885013)) (lf 3424567) (lf 1035933474257109016))) (node (node (node (lf 79791760533807327459983364) (lf 126454307012680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16577405111) (lf 1117010363385987158) (lf 16577405111) (lf 16577405111)) (node (lf 108203214782563847118798918) (lf 7010528450110397169700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 48930482233353) (lf 136347495497768) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377182403) (lf 1130525562998865952) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 111063023288394) (lf 2023603) (lf 2023603)) (lf 864791193341919286)) (node (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 14698569875) (lf 1130534363252768862) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 10469572632)) (node (node (lf 97318390243469) (lf 1117019159478976570) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224362949183415074970) (lf 122052770775048) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567) (lf 116555346771992))) (node (node (node (lf 85771370446980) (lf 119857237278810) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362575917) (lf 137999849668616) (lf 4362575917) (lf 4362575917)) (node (lf 57731273498697) (lf 6494019617145101828134) (lf 57731273498697) (lf 57731273498697)) (lf 9328754712)) (node (node (lf 88521223397525) (lf 1117012562409111592) (lf 88521223397525) (lf 88521223397525)) (node (lf 15436669122) (lf 1130525563401519142) (lf 15436669122) (lf 15436669122)) (node (lf 974951) (lf 8781623064364780814404) (lf 974951) (lf 974951)) (lf 1026926277485690944)) (node (node (lf 88858040197222780681601030) (lf 8486367065097252634678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311307415701) (lf 747687700647411720) (lf 119311307415701) (lf 119311307415701)) (lf 3277083) (lf 125351036780568)) (node (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 12913148743045081579550) (lf 8781316788803793485836) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359063) (lf 125354795368488)))) (node (node (node (node (lf 1204357) (lf 954863187030343734) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681310224) (lf 116555346772040) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15369789603) (lf 7453277316283856453644) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 1812111379) (lf 100060658843688) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047702560) (lf 1130525561656688652) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315497005) (lf 792726999885283370) (lf 7315497005) (lf 7315497005)) (lf 10469851147)) (node (node (lf 14966595743) (lf 981879282807029804) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 138001461477438) (lf 58829979607107) (lf 58829979607107)) (lf 16712122552) (lf 1026937272601968724)) (node (node (lf 57727649128457) (lf 963875879145439290) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526426882133) (lf 972870983906312200) (lf 66526426882133) (lf 66526426882133)) (lf 3375405) (lf 117653516009496))) (node (node (node (lf 11074117765) (lf 954868684588482624) (lf 11074117765) (lf 11074117765)) (node (lf 12349489300) (lf 116555346772044) (lf 12349489300) (lf 12349489300)) (node (lf 1062975421309026468) (lf 7231979448788838760480) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375481)) (node (node (lf 14295408773) (lf 954868679756480552) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1130522264061280282) (lf 14161584323) (lf 14161584323)) (node (lf 15973843120) (lf 972874283515314224) (lf 15973843120) (lf 15973843120)) (lf 126450682626059)) (node (node (lf 12953329821) (lf 954857684640301100) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 1130514570432561222) (lf 1728595) (lf 1728595)) (lf 210014640652350) (lf 1117018061242564708)) (node (node (lf 26941055131661) (lf 7114162234) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133398212635) (lf 909834881834975240) (lf 51133398212635) (lf 51133398212635)) (lf 3391803) (lf 116553870278680))) (node (node (node (lf 106507) (lf 117658213859404) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 9150621008329054142554) (lf 16711622839) (lf 16711622839)) (node (lf 127008828350631) (lf 7305703376888051138596) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 50031738740763) (lf 125351037075496) (lf 50031738740763) (lf 50031738740763)) (node (lf 125357547602052) (lf 1130507971080994852) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859795) (lf 7305793463174249873470) (lf 1859795) (lf 1859795)) (lf 9328754746)) (node (node (lf 1351717) (lf 954863182198292534) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 765688905285599240) (lf 48933972254741) (lf 48933972254741)) (lf 3260685) (lf 119857237147672)) (node (node (lf 1062946280693907596) (lf 963875879145504832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (lf 3342663) (lf 119853881704472))) (node (node (node (lf 253969) (lf 126454307045478) (lf 253969) (lf 253969)) (node (lf 35738356244511) (lf 138001460477960) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273269289) (lf 7305703377987562766374) (lf 57731273269289) (lf 57731273269289)) (lf 126450682494987)) (node (node (lf 121506840682645) (lf 1117019159478976552) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 138001058709546) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575)) (lf 1116998270033264704)) (node (node (lf 127005875298467) (lf 954863182198407222) (lf 127005875298467) (lf 127005875298467)) (node (lf 972894631594852500) (lf 855774093314916360) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244321) (lf 94561892663320)) (node (node (lf 12819243183) (lf 8412697187890150195264) (lf 12819243183) (lf 12819243183)) (node (lf 122610245099679) (lf 7231817308207136849932) (lf 122610245099679) (lf 122610245099679)) (lf 3391835) (lf 819749700650844204)))) (node (node (node (node (lf 1335435) (lf 105563585773626) (lf 1335435) (lf 1335435)) (node (lf 105564995961004) (lf 117654858416200) (lf 105564995961004) (lf 105564995961004)) (node (lf 1876069) (lf 7231979437793722482700) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 14161191059) (lf 100062672109608) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389089) (lf 1130514567077117972) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 7453340383171314171946) (lf 1957999) (lf 1957999)) (lf 94560953106443)) (node (node (lf 1564831) (lf 864785691555921964) (lf 1564831) (lf 1564831)) (node (lf 14631395466) (lf 16845832296) (lf 14631395466) (lf 14631395466)) (lf 2056411) (lf 1035945568885194763)) (node (node (lf 58827831877675) (lf 105560230330426) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882073) (lf 96764002959368) (lf 66526426882073) (lf 66526426882073)) (lf 3522861) (lf 7114014744))) (node (node (node (lf 13221798021) (lf 1035933477881299008) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 1117018059967332428) (lf 1499191) (lf 1499191)) (node (lf 61029942616135) (lf 891800694129475616) (lf 61029942616135) (lf 61029942616135)) (lf 3473785)) (node (node (lf 12215107730) (lf 1116998268757737512) (lf 12215107730) (lf 12215107730)) (node (lf 15235342531) (lf 1130494776672829472) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931)) (lf 136348770959400)) (node (node (lf 2885984291) (lf 7896161321232462676012) (lf 2885984291) (lf 2885984291)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (lf 3252619) (lf 136347495776263)) (node (node (lf 59926672416805) (lf 116555346772026) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765570287955625001034) (lf 972886377069330440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522875) (lf 126450682888216))) (node (node (node (lf 1155211) (lf 10469851212) (lf 1155211) (lf 1155211)) (node (lf 33539064422427) (lf 137999045009434) (lf 33539064422427) (lf 33539064422427)) (node (lf 135805189808295) (lf 101166076461092) (lf 135805189808295) (lf 135805189808295)) (lf 3473791)) (node (node (lf 85232590957989897410068490) (lf 116555346772008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 1130534359360454692) (lf 56630687899719) (lf 56630687899719)) (node (lf 991349) (lf 891817186803892286) (lf 991349) (lf 991349)) (lf 125353654517818)) (node (node (lf 125905692565667) (lf 1035927976698921014) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974726248130400518164) (lf 909804095508938760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244303) (lf 94560953106456)) (node (node (lf 3288719403) (lf 105560230395968) (lf 3288719403) (lf 3288719403)) (node (lf 14832853149) (lf 828743704692031500) (lf 14832853149) (lf 14832853149)) (lf 3375437) (lf 94568469332008))) (node (node (node (lf 81605370723245044590002182) (lf 864785690750451752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228341815) (lf 138003205521416) (lf 4228341815) (lf 4228341815)) (node (lf 66527500509225) (lf 101166210678822) (lf 66527500509225) (lf 66527500509225)) (lf 100066027552779)) (node (node (lf 990878240020267148) (lf 819749695013699628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 1130522265135022122) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781975) (lf 972888577166475338) (lf 16577781975) (lf 16577781975)) (lf 117657073008712)) (node (node (lf 126456052375714) (lf 1035927976699035702) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775721031) (lf 1071946878649925640) (lf 52232775721031) (lf 52232775721031)) (lf 3162407) (lf 954857684640038936)) (node (node (lf 16040452267) (lf 9150620994035402981440) (lf 16040452267) (lf 16040452267)) (node (lf 1826977) (lf 7010501415318493364236) (lf 1826977) (lf 1826977)) (lf 3539291) (lf 94568469594156))))))
set_option maxRecDepth 524288 in
private def p24784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x374c0958a6a894f010c0f2855b0afe01fc19783331bf2062c2538dda9bf3147c53e8a3914f5374e021818b1bf11a560e681e5152238346e9811f04963604143828d051e020c0fe8ae1017e35e45538abf020a381c296851f004a026419180fb15d6120434a8e0f80fe156c29d8573025d374e02a805900b62a9c570811b1ba538360488a6e9c1712045754e09847e0a1c14782169c0f147c19783331c0b2bac51c8ae89c0719642da4e018a3e37fe032831e9bfb024c0488a6a9b93163c6e482129bf714ac25b4df9805e01326fbcaeb08962cda6bacd75042537d611f8d7a9be7147c5538ab5089628e45594d1d898e14a468e862c9be3195c29c4def89be357432bc5291a3a195a6f6c03700d914f608f8dd516020eec086805d008614f403f809114e114f602e80430aba157c29e853f0ad6160c0b8800f01b537ae323858e9b8337042c14de9826e0aaa6f3c0431bb534de5758a7d1bb6024469b4daf865e0ccc59b45438afe161429d85430a9a17546d74de58abe01fa6f1c07f0ab6157c29d853f0a9a174c6d7cdaf00a1378603f82e30abe377e31a85d29bbb010c0228ae89bb705040b84dd980be375e28f831e9bab147c6e74dd39ac607f46e8c023035d03c60788ac29b9f0e3c1fc4dcd8a3e0cbc1998dcb961a28e45854dc389020ac41dd83189af301846bc4dbf94722cea548cdbf1b5a36146e18af71b862a441558251050d371e5598a3915692a466e381cd1b7e370c6d68201022a2a440db808700ca1b242408b1a9b93191c2d14dc79b862c1a6e2c065010d370e1008249023e0a326dfc11f1b7d370631a855e9b7736ec53a4dbf840236f602f80869b77065c58f4db780fe158c10a8db38a8616a26d7c00705c5368602c805b155135ce02f80f51ae5365e313856e9b07067c25088ac911b2234250888a839b14ac6c18daf00be073459082011b6607540a581ae9b2b0a746bfc249050d2c860e68adf15e62c840c38a849643073456f8af3027a010c6c181b10a562c8403b8079020635fc5698da3162a07540fe828d0516364e11f828f1b752c865798daf00be2c8458a81f71b2a021c6c18daf03962c140f3805b0086048c5a78d7100fe157c29f85831af608fc6c94d9596422c546d18ad3011e2a126c9cd93050d2c860e68adf15e604f46d7805f1b0606c4295820903aa07f40d7802315422af402c8d951aee024c5698d9d164136560fe8daf00be35c40438123169d35de0f0804300fe35dc2af828f0a7e0a1c2c1823f02dd073608f81cc8a8300dc037c05f00dd0a266cb857e839b0a240e640f181e236820e6c1cd15a6365414341cd950a36bc6c181cd160a36dc1008af3039e2c540ef8289050e0a3c2a04dbb842234d40b74db98c8a15fa6dbc1251b5e360c0e7828b1b6b366c1554db383ee047c6c9828a9b63191c2b54daf9b0636b40fb8daf023e0a2a6d7cd831b2636b629581d703b6018c0fe8dab828a06ba6d4c6450ba1369e03f856b1b4b191c2ae4da3822a07dc150828a9b07360c5904da18a3e367e03080e89b3b045414f828a9b37047c6ccc24b05192a8608d8d628a8315040648aa10b4f026405f45418316024c6bf812b0af215042d382169b2f19142a64d838496360c6c28b050a5a0a1c147829f053a2b4c58a8d7f012606cc0db8adf153208cc02f803700da2a8407d8a850236358c064802f012a15d609580ab0aea191c2b24d83823e365c59082551b060a326cbc11f0516360e6c1820103ee2bcc58a818b1509365614f8b209b270a745904d8580c636126c8c5430b09363e1dd831f168d362e32d8d878c9a18726c1c6a10a5a047c6bc8d830fbe03ec04c8d871b160aac6c6c24b017d362e08f81f7010d36262c2807f0a86158a6c3c289050d35e628f8d789b0b07f40d54d8396423606125829f050d35fe081851f020a2af46bec0611af135ee0a0816e9af302840764d77842235d603f85a10c8a156a6b9c03500d935c628f8331065a35be59f8a39168d35b66b48ade9ad708046b4c14302f5359e12b85169acb050c0be4d638a3e358603080ec9a2b139c68a428984962c82143c289010a0a1a2d9c205095915262a485b29abf0eac28c414f829a053c26e454786b617ac28785470c81152e31b854b0cae357627385388b5f16bc2da4d5b844a08da6acc4fd04ae14626abc1470051171e2a585c69aab0cfc1d58d4e9aa713cc29c4d51867e0f946a7c0b506e9353614b82451a97171c6a4c6590b55351e17582c29a8b137c28745e98c7a17a22b3c5470acd17d632c85f48b5f196431b45458a8a16bc12245ef8cb217ba6a1c21b010d35060fd81a89a7f0ebc28a4d3d89e609ec1214d3b89c60e5419c83589a73005c01282d49473019415d83229467234451c847b146534de1098d358afe19142d04d3385de13fc1764d3189c210ac0a4c5290c1a18f43274147828e052426e451b89f2146a697c3ff1a4d34b604c80b88637019418d4d2b880a14c2694c3fb0a61349e53e83bb1501349603282b50635348e15982ee9a4314a414a864b0c9a172268fc16702c200a268ec6590c91346e26f850d084e346631c860b8c9a182a68bc3d506260f0268ac50d1a2714dc688c6371a1f196432b4d0d89ae13342338461040605ea685c4df09da143a684c343068a00a2683c22304e609ac1324d0582da0662285c4df0a15) (q (ReplayFast.packedGroup 6 0xc7c02c8335020614cc59383bb1d7f120475f4ec18a3e3b045634ec58902271a761c113023e04846bc80850a3e023c048808915462b1c5678ad315862a2c0e58dd915823b06566826109020eec4e34d899b1205c275fc3190022036a75ec27b02dd3aee28f832f0666399275ccd3502e53ade2408af89d6b07bc02080911cc13ace0f08085095a10ec0b88d359a6a085a758c1af15813abe05a83788c5f193431784c6912309e44484ead9572045c5514eab84f62562733c27b1ccd3aa628f896b04fe2662753c53315cd3a967008b0c9d47062c750c18f16253a7e02081870062013274ec21d05513a6e13082809c5b0214040813b028238b274cc3fd16513a5e0d88e95805a01a2749c43b09593a4658281c915bd3a3e2568b149d1b189c2bc812c9baf02046eb4e8b80b6015c02e8e89951a3a1e6ec8afc9d0b12cc57a4e8383d2077c5844e8184660a9a73fc08506560cbc59d8b4f1cfb11742564e7b89022d0a73cc4b315c539de0208033060a013a702c51f1c0939d61968335066235c4256845d063e2cda739c1f1160939c6728852b096e117457d8b0b15962c940f480911cdf0a4c10b4d69810a35a26b6c23f010a35b256ec191032e2b72736c2f905c539ae21d817c9cd30cd46b84dc19b8205ca733c51f04f2256a732cacd14722b2a731c18f1659398603f855b0c8a168410b4e5f813208da72ec6050b292b5656a8af51b57018c6d54e5b8496367272cce59157907260a281c89cb309845824e5786462c3272ac0991b19175e2e285d68397017c0e581aa8acb18142b8454f8aba01fa055c02f0082023c027854f0c8e15940554e5395ea09845844e5180c638e20e4c063039206b22bbc203096d04ae2bb812a9c9f09840d04e4d823607dc145450f80b606820ccc8bd0332143c31f4e4b83ea021a45ec4df117939266b1809b02010a6e137820b0535391e13582790529390e0f981ae9537196c2dbc64d0b6d16ae6bc80cb94d2032c55d45598b2a18142ac40cb8b562a6c06581951c8e2ab26f6c05f039e37b252fcda3155516ae5568a690b56297c07480cb04ae390c3cf87b10fba09e41358aaf04922a9c0c5818f052a22f4722c63b0b95390e06480cd1546101c55b4e4182ae08ea2d5c0a90b5603a271cc14b03f606ba2d5c4d504aa08da074c5ab01d235e47208a9b1c8638e472246d583ea05ea2c4c50d0a5218e4326864a8a1f18ac2c440e981d2390c13f85aa81d3143c2d58e490b8e38d40658e3f054603a45558197157503a636a851f01d139262d586d50a3e171c71a80e914d139066bc8e409c8f08cc5524e4584fe1e32720c099017e044c0908ab90b56171c71a82711c81390e2d585c71c6a09c46bc8e43013202fc0898121157239062998e411579390e6bc85ab0b8e38d42968e4301f620ba721c137105d390625982a88a8f137c19d83a507a6151a71ec1f51ad1367614e8286917b139c28645ab917a16ac6ce4e1b89aa386a2d5c5ab1c75384e1f384088b57384c14f85ab1c791a5634a8ae29c7b08cc2968e3d01f61d6a709c0cb09aa08d411d8e131c82383414e8aa51556064c55d4e4181962b5c53b81951659384e12e825b050e384c55745f78c9a17da2d5c29d023616ac1464e3d955e2a6c14f8aa31c7303245344e139c1a38ea6cec4d51c7a2c5a45ec2871c7503a6088813701d118ee31e863a8197032c71f45218ac601fa065c0cb115e148471d8da31b3a16ae1028dfa8a4309e413f8e391179032e45780cb04e209e413f88bd113e095415340cb8196143e6bc8aa281971dcc71d8e3f1c82032c1258e3f115e227c143822309e609142d585ad0cb2193431b85b704ce14842878e129c83047c6bc824b017e026454d4e3f9af22ab22f3c64d0bcd38f611b8e0d155938ee6bc8aae9c73095444f4e3786462c9a716c1af15f1171e14785c71c5938d62e3899e9c672af4718c533157138be14e8aac8b8f09fc13c89708b6b0a542e385b49c5b09ec4b04e2b826e0aa2714c1a70b22163c31a86470b06168c713cd7b04f6085a712cb27065e2cba711c061035a06ac01180851ac53886182803300a1387e2368d1a9ae735cc1554d79823235e270ec22304fe099a709c25b11f136662b286470a9d223610484d10992384c0e68a911b32118c4464e1b9c1a08da70bcaa909022ad26ccc2091c262a446cc8e1a9c2736647098e171c372b940c58a749c33349c5344e17823e081435080869c2b035c1f68ab89c27081408f888784a20a32442c88707d22212708c1df03c22b82702c331065a3812706c09b1541363608f8d8c9b33047c70482051b3134de2358a391a6d38261048dfa9b4b068c03f8da50b1d374e09180868a7f147c57e8a3915f514ee02181e500fe157c29f85830ab614ec2d08dd29aef018c0fe81ab035e06c409d8d769ba738246bd4d81808635ec0b9844b15f52a7e31a8582953b06140c58a6c894f047c1258d81050e0a34147808303fa37f46bc8da10a5a129c56080bf01322a7407d8a71031603243a245778aee299e31a8550894f35e42538aa31af2147c05f802501320c8c54d8a69156a062c06484810ee5129e6bc852d0a3e02fc062802501320c8c07d84a70a7615342b98e131ba6299c7088a9e9ba738346e94e1394d62b34708c18b09021fca706c51f0192032c53e8a7f09020e24693886e9ba7) (ReplayFast.packedGroup 6 0x15426b8c1e91ce535b62af86350ba60ab4013804105f239ac1714d6995ba0ccc1988121169d2b76259811688bb365458e4117822e117408f8b0888bb15ec08b80850102147c22e8dcd162a39f4585832b063e2c3222ec57b1ca2045c57a81e91af22aac1308da102060214020851f00fe1574323856b0b1e11745858a39161a39f458a8ad1890236ba18bc1e904c2004400980df062e069a22ecd790af639446d0811715ea07a4081804100fe157c31a85d30102147c58982ff08ba0b8c15682b11cad1176042843b087e3a3a10ac5331621045e0898116834b065c17f8ac8822f06940f18085022e15ec256845d087608546bc8e511b42040c040851f15a22b2c0cb82ff15920cac18f8acc959301046f141a5842a044c08f8ac6822f08542bd8a9115ba06942bd8e51152238b410a8d791b42040c0208d6d1ad201fc08b855f15462b04154863504c2267c2e98481159135a61978e64822f045c10a857b1522394471681a51ada35e46d08103008201fc2ad85610c8a189c2d085c30a663ab45808261050208fc6b48e6d15b535b66bc857b1ca23684081804115a62c1472c8117169e35c403f855b0ac2191431385a10b860a046b68e6d832206cc10841a5842a06940898ad2834b01046bc857b042a2a447288e2d15ba368408181a51d4e1204732807f0abe18d42e98ac99cca0204020851f0a6612847368117159a28e41918acb055a0ad417182f9159139b604080410a3e2d0c51c832316760ab415a8e6c9ccb147c75d83351cc906966d080cb034a3a9e56081171b6f14cc58041a58206147c13085331b6e06942c786470aba01fc75d8e658666045c6df4e3794722d0a0d2c1a5041622ba6dbc32f00fe1574323856b0b1e36be0d3800f01b12b760898ac695af120471b42158a56085425b487f9b5e2cfc1958b46842b2b5c10a887f03662b726c7c55b00fd2b762bd812115b6363c58e487f8af62b5c728855182422c0210ac52b0af60214256845d15ae35e47288da10206010443f81d71bb208545808b0315f62bf40918197065638b46ba42158a5615ec728887f03ae376404284ad08ba2b5c6bc8da1020601040ef8551024639d410a829315662ad41958db68aa315ec04284ad08ba35e47288da10206010456e8b3b16860cac6ba421583be14ac2bd8e5110fe075c6ec8085095a117456b81251af2368408180410a3e0aa473a829304c236dc10a8999133e16942d183150c6a191c5a28b370aa2163c0cb82ff03420014028487f8af62b5c0928e511af222341548e75052621fc0cb8abb1cca2c0a73ac12116553996149826112192b5e2bd80850102147c73a8d790af639446d0810300822b7408f8e2d00fe2b5c2ad86450b4239bc6c78b169c5b3a0c0f18af895af01fc6ba855b0c8a16847378af903662b5a56ec57b15ba36ec6c7c24d1ad115ee6bc81030082048408f81131b1e38b45538abf15ce2bbc7028059011e01fc2ad86450b4215ec5718e6f032e2bc22bdc4b30af538b6042857b0226048404080411c5a3994567808f1d4e12cc58882931d6604ec0a081af160139966c780850af612b421d81131af2040c04080410a3e3a9c7328aa3011e371c75881af004e04ec1918d8900ba2ad2758cda1155205046c44dc78a3e0cb41988dc69ccb3a9c6c780850af612b421d81130206010428f80591d6a3ac47618d89065a0cc47324ec3812212cc5614eb1810a020409d81411d613ad602c8ea71c5a363c042857b095a10ec08180810082147c26884c9011e119c16e8a391d6a04ec0078141035e14fc19683bb00fe15742af86470c6a15ac2c180df04fe05ca75acd8902e20cb42bf8645096616847378b0c9d4f15ec0c5818f09662c4a716cd8f010a15ec256843b0226047c0908103008238ec5638e2d165601640478e951cc6362274ac51f065a0cc45938e7994722c926c7c57b023e363c0f681e109662c226c7c57b023e2b9c0f18e788af7047c2bd8adf95be07bc0f88ae695bf2bcc0f68b2e8af73b0c08f81211af2040c042808100823a545798abd165e2d3c6b8805900fe156c322857b1b1e2c140d781ab027605140d88adf030e00c40ad4d8f9af22af402c8103008235c403f855d0c8e15ac040851f04c2363c06e4e959d86047c0908d790a3e3a545778b2b15723a9c58082611d6a0cbc1998dbf9b7e2d0a75acea7160205046bc8ab900b2040c04080410a3e01fc2ae855f0c8e18d42c785d3034e12045a18a3906462cec15682b5089639b67368b329d4f35e455c80590206021404080410a3e06bc013813b028a0c8c56d8b43030e0cbc6c4843b08960bbc59d4e959d86047c74a8eb51d8e3a9c0428ecb0316061c56a4ecb866a040c020805900fe156c32285a1023e14cc042808115f22c240d581b104253b1e08f8d790a662aba75ac11f02263a5419a8d790206016c7638aa7155e2a8c555818b05263ad274ac3351d8635e408180810082147c74a85ab154e3b2c6d08aa91c2e01fc2408a390646157c6f98ab3055a0ad431a8ab10ba639b2765cd79020602140408041035e072c0e4802702762a245528057030e362421d844b05de2aca74ac3351d86040c020805900fe3b1c2ad86450aaa047c2998059010a020457c81ab039606c474a8a929d9314cc57c4ec7866a3b0c081804100b201fc2ae86470bba15ac08f80810a3e))) (q (ReplayFast.packedGroup 6 0xb8421d82fd095a07fc18ac3fd15fd0a4616e81bf95122bf20dace01036a0c545a78117168606fc047809101122b3c5888a971b46017c59581cb160212041308e4b169e2bbc148844116990a4626884c908c62732120c44b1399072e0f981ca837f06d418a8b4f16860cbc0df8b2b04822c04240829115de11745484291836a0c545a782411602016406a82911622062c29d8e15115d0a4608b81f7076a0a2a120c059022e01040318e3903fa361457781af051a0a2c0d881ef0276051411f828f15b6061c0b785850afe181432285630b4201fc10881051622368c56741bf836a0c545a7832f00b2010408581f100fe1574323856b0b1e06fc7288b01090209846d741bf836a0c545a7832f00b2042c02081f100fe1574323858f15de06fc580848104c205040d341bf862a2bbc0da8b4f065e0164085804103e201fc1db83bd0d2a2c440c5806303e201fc2af86350b06156c32285a114c6085c6ba8291036206b409d81451b1205bc56d8449088e09040df8d1c8d2b018c2ad86450aaa0c5402c81f3039606ac74b8a968b1b1a545724551839a2cba18ace0106290c860d7802706410c561dd81b51cd2043402c8b470aa2163457e8315164e08040fb857b0d450c561dd81b5062916a61be80c48b1b15440da83bb0b5115ee04780911cea2b322a8c1b507762d1c2bd8afd03d639a408680590082154403f808f01222b345868da30b1915460da83bb168e15ec57e81eb022e157c31a8583062a2c9c146828b047e15441288aea8af706d41dd8b471cd2043402c857b0122022458681cb15291a8e5758b0d031614ea2d4cb4703fa16362998b268af701040318e39035e2bac013813b028a07bc56c81871b1210ec1778df68aa301046bd818b16360a7458643158a662d1a0dac51f1bfe06d42a8805900822d0c2bd81dd03f2080c10281ff16222bbc5958b01012205040c5810b0b1a2cec2d483151c5116a6020807f1b12156c21d86451a4615345998e21169916361958d89088a2d322bdc1b50aa2045c2598b11169a065c35180868887024419581a4887b062c69a8d7a876b0a7458e41b580b204342bd81dd03f2080c10281b51ad22c2457385a9165906d62bd8083076a0ee41dd810d0aa2016428f831f036906e60488089151d06d60ff820303f207740208a6115fa2c3457580910282062c2558b450b522cdc6918b3100660c14028854d0c8a15fc2c68ddb02de0684221843d048206e40da8d1c8b5302441988445034915ee1dd810d00b2045c020857b095a12cc21d8e6d1c022c9c57e8b0d168a0a2c04881df032e0a3c10b85a50b5218d430285830ac6376c03f8aeb066239f459b4e759b462c322bdc3bb0aa2045c256843b1cda15ec7008e73822e12cc7368087161a14ac739457b8776043402c853f0af63a1458183310112078c0d24e7380be2a540eb81b70d8139b603180869cd70df40604d9b836622322a8c5511cd62cac1028d9b163939ae08b82611b6e2c022a8c1170082147c1dd85511cd635a4102828d051608fc128828f1ae212b451c8b45096610ec575818f161a02440f08eb89cd715441dd81170a3e0b746b88e579bfe2c9a6b8c4d10992081414684ad04a2119a2a8c11704c235c42a88db780c607fc0434da180c607fc0d780270a3e0c8a6b8c26105ba0eec28f8a891bfe2bf26b7c1e31d092a2626884c900c638e40ff828188ce12b208bcd79022e0244044828115562a246ec84b31cad2a3673e84b316150a0608982808af72c0454683bb1d0d0a0608b8091011e15ec56182811b2a2b12140c117011e02245458dd90af63944560828115a63b040908ace8503045c0478ec2822f15ec6bc80850a3e0a0408b8ab3147239f472b4add84c2037a08bc121022d170e700887e822f15ec72885c315ba02141408d71039a07ac08b8d9515ed170e56e857b022e0a046db8d6f1af239446d08103008201fc08f855d0c8e17742b58da10206147c06e80db0022170c1308b25165e28e418c8b269ccb14cc73d45c38b862be272ccb3f0a662cea6b7c1211add375e7288afb1cfa370a6b8cd7103d207ac5928e7d165d35c67288af915f639f46b84311862a0c444db4dc38a7e0cbc5824d6d9ae235b26b7c57b022e0a046db8e510aa235e46d081030082147c08f8d6904c207a403f855d0c8e15ac2c78add01b2003c0d38d6f16762d3c51c8e7a9adf0a046b74db78a3e12cc7348b3b1cfe38da6b7c3bb0a66147c6b74d698a3e2c945958a3907762c9a2a8c53f07762c02140cd790af639446d0810300822b746b48281157a2aa42a881eb00fd35b657c81eb165d0a061408d6915ba35e42bd8e511b42040c020811f1cea2be459781eb00fe157432385dd1ada370c5934d6d9af215ec7288da11ad2040c020828115ba2cbc57c81eb00fe0214040851f064635b415a8b228b8736dc58245519ad22b742bd8d79010a020428f8e57064635b415a8ab0850315ec7288add05021544582428195ba375c72b8d790af639446d08d69020601046b8807f0aba191c2c782610b8606840d882808b872b742bd82dd010a04ec26884c908c205f2140cadd1bae395c1308d790af639446d08d69020601046b8807f0ac2189c2e182dd022e021426884c908c2060410f823f051e0a0272bc57b1ca235e46f1c5ab1c2e2af218cc481063115462bd8e510a66) (q (ReplayFast.packedGroup 6 0xc7c035851f036a045c1fc80d50a5a0ffc0fb83fd010e0e3c02f8acb167203f40678664953306d40b9855109660c7c456c551040a045c14583ff1b690c7e03581b5022e05cc06bcdd5164901ae0da851f022e0fe41be817300b2010403580d7063e1544548833316123a6456381e505fa0414067807f0ab6157c32286350a9a174c027800705c10c7e16e81b5022e05cc02c8203095a2a6421d83ff1c022b446b88b091d062cb42218b2681af01ac16e8173036a016402084d109920c7c2a8846b0666298c56185d30c6a157c03f810501ae22bc1ff8abf0896062c456431f85ba0a04566832b0a3e05cc0f58083040a0c7c59341eb85ba07aa140c4d1099207741404acd85ba06d40b984d109922b3417e8e99040a0a02566c06b05ba06d428f811707f20df402c8041159a01fc2ad855f0c8a18d42a685d305c20ab400382b115b20144586818b15d52b360b981b5020a07ac1028ac787fe2b1a0f5c4d109920a02035c2dd0a3e06d408b83f902e60164020806b1c0207d41ff84b30aa221fc54c81eb15a201fc5668887164d2b460828887158d2b3615881f506fa045c020855f0c6a174c174843b02fa007c7254a999ca2221c57c406b85ba05cc0da8059022e010418b855106662b4453185d30c6a157c03f810500d60ffc5668ac70aab07dc6e2406b82e60b7418b85510666016408b8ad1008206d453185d30c6a157c03f80d7020a1744322855501aa14b41878a990b1e019c016806b062620bc1ff80fc94c70ccc16e851f022e0fe41be804114c60ab41588ad91bee1a541734ad98a3e0c6a568c1dd03d607bc7368ae094c70ccc28f811707f20df402082e105d20bf42258a62958707940f78ae282e706d408b8173011e2b0c1ff8acf9baa2b2a561c1b502e6023c0448a8b00be0244457858f04c2045c7258dd915312a2e1ff8a8a95330b7426884c9062e11ac1ff8acd15a62afc2408240915f0ffc561458f87fe2b040e58a8a889b2c140e58a98862f134426488ae862315ac2c7844c82e7147c6ff8173036a045c18b812b06222b3a547c2031cf90c460b9831704c20c4229dc1f9010d04ae130810b00820b74195887f0d2a0ffc1fe8e73159a2d040fc8203019e2c34575818b052604ac029431782e607a408581b500b2045c020807f0aba191c2b5858f062e14ec2268ace8a770c5c0b981e900b2042c020807f0ab619142d08271036a045c4da8a8f0a762b3e6ea8b36951f080c73e84ad09662c2c1ff8b3d032e39c24dac1170ac514ee0da817303d20164085804100fe157c31a85830aba191c2c7826104e2132454a8141034e0c4c29d8a6107fe0ff41548515136a268c4c989b904f611cc6bd818b16252986020843b1d46362229dc1170966158a18bc17303d20164085804100fe157c31a85d30aba191c2c7856b04c206d408b851f062e11341fc837d0d2a14ec170469585fa0ff45a0453b8ad6016400880d8889b09840f4810b00b22b4218bc17304c2113418b8b47040639ca18bc17303d20164085804100fe157c31a85d30aba191c2c7856b036a045c28f831714c2080c29d83f8889b1a540b981e900b2042c020807f0abe18d42c1855d0c8e163c13081b507ce2a3c5758b0d0282062c0d381a11bb612442088483089a187630e864d0cb614d2547c17303d20164085804100fe157c31a85d30aba191c2c7856b036a045c28f831707f20df417082ff05fa0ff45a4469582e6098434a81f514c239cc5a34a6182e607a402c810b008201fc2af86350ba61574323858f0ad606d418b84488d2b0b7426884c90d2a2d1c457c1f905011a560b981e900b2042c020807f0abe18d42e9855d0c8e163c2b581b5022e147c18b844907f207e429dc37d0a760b8222ec2fd1695112608b80410a3e0fe41be82e105d20bf421d84ad08b905ce28f8dff036a045c1488695089207c408581b500b2045c020807f0abe18d42e981731ca22bf445783159ca20ac408b80410a3e0fe41be82e105fa0c520b9c449036a1a8c5308173036a042c02c8a8f152b045c6ea8ae8951f07c4020807f022e3754031855f0c6a160c2ad86450b4207c408b80411616062c54781b1035a008c09d83b502dd2a3e0f8821282e707c402c810b008201fc2af86350b06174c08b82dd151e2bac6fb8b0d031605c40b98013047e16a41744a8f80b2010403f855f0c6a174c08b851f0562111c1fc837d05c20bf4531c3fd15d9111e158804100fe157c31a85d3022e147c2234a61822e27360f98e6c8d4707c402c810b008201fc2af86350ba6045c57e8ae10d4622be6ea8afa8d47045c020851f0562111e225844705d111260da8291022e2d1c22486959baa21fa224cb0500c638e41388adf0216016408b804100fe157c31a85d30892158e6ea8b3e88930ac4224853b85fa11761fe8b4a8893045c020851f05c2111e1be83f8877b157c31a8583160a018c71c8af304e22b7c08b80411d2207cc0c3813d035e05bc01183b5847e02fa148c10b00b201041da8e51040639f457d83bd0522174c31a855f1ade01fa1dac11709660edc1da8dd5077b06fc5448afa837f0b7419581be876f078c0f68ae2876b045c259810b00b2010403f855f0c6a174c2c182911baa2bec1da81ff1d250ed60208ae915f62c2c03181ff035e062c09d81708523147c08b83f906fa010414882b105d2) (ReplayFast.packedGroup 6 0x2a2a06dc0dd042a016402081f115be01fc2ad86450b420044035818b0ba605bc21d80db0a3e12844e38279042d036e008818b00b2010403f855b0c8a153459f80db1a46014459a830305e20e2c5a545d381ba07c40358b050a7e0c3c35183bc82df018c03f855b0c8a16840da8d89047e04ec73381ad0362084206ec21500b201040f88adf00fe157c31a85830aba191c2b5801102de03741308ae70aa2062c2258dda81bb01ac02c80dc82df07c456f821500220164020816f15ce2be42a8818b00c6112c140cd89027606b40d88d7482df07c410a805900822b7c03f855f0c6a174c0b78af314c62a2a0b7c06b03e2132426882dd08d6085402c804115be01fc2af86350b06156c32285a10022062c14080631aea085c0d88e67035a08fc09d816e85030b7428f8b051b02112c13f89c483e3085400880d700b201040f882811d0601fc2ad86450a9a221c5928ae7031605045308d2316463884596488780b20104348c07f0aba191c2b5806b094d0c5e020807f0abe18d42c1855b0c8a16840c58e268503045c1408db715f10a0610a801100b201040f1807f0ab619142d0888715c21a440c58e6f16062b04183840715fd08560858105158e0c5a0f8c1f101ae3a0c008806b00b2010403f855d0c8e15ac10a84a715cd08562af86350b06156c32285a10082062c6bd8ddb047e111410b8e67165907c616e801115120a0457c810b0d220bfc581401181ae01ac08b851f002207c458a8a9115c6085455f894988922bd42408ea111d911260fe8e6c842b2a445718b150a3e1344264852b05ba112c2358a55138a23ac0c38215033a12040cf8b0d129237640eb421595ea07f456a41f1802209c406b8059022e010424f8205162639b414684ad15ea08fc21d81f1151a2b8c456818f03ce2c4408681b483e3045c10284ad051a134426482dd08ce0924583401181ae2b0c0088b0b1612085458a401181ae2c24085805900822b0c58a81f100fe157c31a85d30aba191c2ee8acb1ca22bd4008844905fa26d41fe8b0e95972c5453186949587035c584810b158639441018a8d15ea004417f8b129587035c584810b00d6016408b8041076e01fc2ae86470ad636dc72980dc957f147c6e5458d8316163206dc059008201fc2ae86470ad601ac00180da951714cc5774215842a045c6ea4887822e36da34acb09042a2c52008c0590082035c741807f0abe18d42e9855d0c8e15ac0ce806b022e394c06f8095002239ac170469180b2010403f855f0c6a160c2ae86470ad6156c32285a10a9a01ac5708af903160144001800501be05bc139821688932c242998b14862b2b7c5618b2081af01ac08b851f0412035c0fa83150892375c546845d0aa2021c251872a88bb01ac08b8694889307d416e8dc5096621fa18ac0d703ea045c18a810b15a2368c1ff8316862b035c0fa806b01aa045c296851f062a368c043805f01fa1a4218ac31501ae07d4728820900d6045c546845d159a1a54224445d8aa2371422e80868d2b147c56544499d922c121dec533157d0c5606b81f5022e221c06b81f51ca201ac02c8117008212cc6b6807f0aba157c32386350bba174c56d83bd151626d470083150d2a0ac43948448877b016402080d71ca207d42598d6d00fe01ac08b851f15960ef256dcaf90aa237143948b2688bb11745934acd83ea394403581170a3e2afc1fc8ac51597098436d8086958b0e3c57d4abf8a3e2cec5808b4f147209847628b429517157c31a85d30aba191c2ee856b01ae39440358059022e010428f89b507f20df470082e1062a004456e49b580d601645a78b011c022d0c394c2b106310c562af86350ba6394418a8afc877b14cc1de43178216043459540d781ae07dc08b806b0a3e0c5c6e284b3010e2bac0e680630e561204570431781ae01ac25981cd03ee045c145829d0a3e0c5c58c8a391636021c031872b09022bda18bc0d703ee045c035851f09a2132416e8317039a11ac2258729010d199626f8d148ae7045c0fb828b053a368c56241b59b8201fa096c1e71af5035e03581170a3e04b406b84b31c4a06d473c40d7825a01ac08b8573165612cc0da80d68ae704b40358059022e010428f810d09662b7c2a8807f0aba191c2b585dd036a2c9451c8b2708ba021c0f98ebf15f1117628f80631d6e1caa0dac55115ce147c26884c905ba112c235872914aa271404381f315f208640cf8948825b045c09681b509660ab66ea85c2836b147c2598e69169e0ccc1978e371cb104b6156810b00b2010408b84b315be01fc2af86350ba606d4531855b0c8a15cc1ff83fd1baa2b2c59c80cf025906d628f811707f20df402089b507fa11740da42ad89660ab40858059008212cc56f807f00d6147c5458a390cca2a641308e65138d2a6608b8a988ccb042c02c804100fe1574323856b00d61992545c06b022e147c26884c908d63964545844b138a098454cc533139a2c02545c55d0c8e15ac085806b00b219961de84a784c2037218fc04100fe156c322854d00a200146c442ad95de14cc57941b585ba0b8417382ad05622b646fb8b4682e72a4c0e58af880d7045c0da817300d6023c0488089158e22bc54581f71b7901ae0da811700d6199418f820105160a3412483ff055501ae03581b5022e2a6418f866507fe37545748acb161604142538b188ccb)))) (q (q (ReplayFast.packedGroup 6 0x62c0088ab500ba014c08b804100fe35dc2af81bf155218d410285831bea0a32076c0530022045c0fb828b053a38fa029c0111c76147c6ff805280fb03b4012832280d7147c51c8011022e01046d08ad9004a0ad46b18ab115562acc5538aa900660be4048818b00a21534322857f0256376a029c06b00a635e40088abd1566004408b8dd51c6101ae029806b1ca235e40df406b80a601f456f8d7905ba21fc0088abd156a2a9c0b9805d00222aac04884471c61014e008811700a601ac1018a8f01ba2aca035c05300fa35e41db8011022e147c55a8ab3154e373c00881171b6e2aa402e8aab012201ac55c8dc7062d014e6bc805281e3045c047809101e206e2029c07d00222aac55a81e300ba014c10184ad08762aec2218173820e01ac1ff8aa280a70ac4195807d00222aac0488aa7031605cc02983fd156d014e28f811707f20df4008804105fa0b842e886450a9a0ffc02980cf154505ce0088aa7031607ac0ff8aa902820cac02e81e301220104035807f0ab6157c32286350b42160c75e821682df0c4c463407d802216ac08b851f096605bc557855100c203b40128ad702de01f40f98af882df12cc08b816f1ca207d406e817282df004408b851f02de07c40328a3906462acc01280ec83e312cc6bc8117139a06fa0b7c51f1bfe147c08b816f07f20df42598adf1af20b7443f801100822af45538ab5037e112c15881c905d22a942ea813d030e18142c2817082df12cc6bc816e837f00446f14173802216ac08b8abd1b8a385a0b7c0111c6504ae2228aba81bb018404340d79b52153203ec011022e147c5578af900c23744076406b821e35e455c4011822e147c0358011012201f406b81b900be37642bd80db039a2a444a48ae281b7081404340d780fa0044047857280fb0044048808f01ae037406d811700d6035c28f812b03ea371403e8551164e1204476806b0022036c06b807d0aa2045c09581f51b8a2c9c240851f008e1f5a095c0db00d6004404480d70a3e01f4549855115ce376459384811cc623b203ec51f00d601f406dc0110122035c04780db01bb22bc34a40db802202240b980110112023c2c780d71532113206bc4b30022024408b851f00d6036c584807d84c222a4008806b0a3e011c3cc401180d6045c06b801100fa037409581cd152206fc1998e070892370c0c582148257037400880d700d6045c28f849f040a0a2c146828f047e04ac700816f04920aac1ff808703e236ec358416f84e201f445681f102de381457741f1961a0cb4588412b893e09c408b8db71c022bf419688ad1601037600880d700d6147c06e812b1cd206fc0f88261138e128c5a783ff05522b4c148c293133107c6008812b0a3e389451c85c282570374008812b151e080c700845d164a0cac593412b8022045c28f812b03e23a545958dcf164907c609581f101ba035c03581170a3e098414883ff055226641498ace85230a4428f806b01ba09840f88aef031622a2148c01103e238140c580dd04c201ac28f88a8825707c406e80110a3e0cac72b801106620cac06b806b04c20a44700812a8523067428f852b168637640eb8a97050306dc48b41f181ae004408b81f116162afc1968dd5162109467338ea883e3004406b832b1d49037600880d700d6045c06e8e69037e07c4199832f055a147c6df41f18a3e15445828b4f00c638e41ff8af305522b4c0c58293117106fe6e68b1481bb004408b8db715f2037429f830f065a0a4458040dd9c0206fa06dcdb715e9004606b806b0022036c06e81cd15220c540f8858d042b010428f84d1099222a447684a1033e120469b88ea83e3035c06d80dd15220c540e6801100d6045c28f84d109921124570818b11da1284475846b05ba14f429f40dd81b6004403581170a3e081414680dd049236ec358808681bb036c10280d7022e004406e81df03e20a2c147849f04e2016402088ad15e22bbc0cb810d1cc107c600880dd03be045c06d81a5840a0a3411f828b051e05be020843c81bb045c06d8205051a0944008811701b608142248b03032e12b421d8e0115fa13442648ae108ce384429e40db8022035c03580590082147c10a80db1ca238b403f855d0c8e15ac2ee80dd02de06940f88551164a28e475f8b2683e3085402c84a6834b05bc06e821500b2010400880d701b63944716807f0aba191c2ee806b0a3e06942a887291cad06960b7821500b2010400880d701b63944716869082df037406d8e5100d6045c28f8b0515f22bdc0b781a507f20ef20d2cb0500d62b141de416f81b6394457c80dd160a085402c80410022035c716807f0aba191c2ee806b049a399c75482a907fe14cc4da40dd842a016400880d701b63944716820301ba05bc2568a8f08762c940d28b2c82df080c22e40dd840639442568a8f08762bec0d28b0281b70854008806b00b2010428f81f115be01fc2ae855f0c8e18d42b585dd0b06037406d816f164a2b9c2a88a3903162c9c6ed831908760abc6918b2282df01ac56f851f04c2271c700816f1c162bca0b7c21500b201ac13080df012a045c020818b076a35ea06dc0dd042a016402081f115be01fc2b086270c06156c322854d002201ac06d8b2515ce2be40c5816f1a462c8c019805106060bc4594837d070e0fbc595416f80c610ec14040db81ba07c406d8af3152a) (q (ReplayFast.packedGroup 6 0x34aa2fec49b03b117ce0fb8dd2839f073c03845f18246036a2f5c0b9013a08d22f2c03f05a9178608f80da8bbb030401282ec8bb716ac16c45d987ae1172254c1e1088212a22e9c5c90529174611784dc81f303e403745cf804e0b5a2e6c14702d10e261c480c484c7098c68e45c78b8202fa2cfc3e3002214c22c8c59f0b2117162bd845c8347077c6e481a28b87052421445c1814608da2dfc45d0af60a5a2d5c2b9056e13722cec59d0181167e54f812c81eb00d407a806e8b3b140c1294599806e01c2097c097025d150e0218d88836b010c0da4045808a150a097c1e9025d165602d8e4e8157025c055459380223862065ce170195163e0088d2680a30104028404d80820132027c041009d10a6270842881b3016406c41a380b6068a06fc05901bd0b9602282e485c70114171406980ae01a2174c04505d10b9e02282e682eb010c0ba4171808605c21afc4e306bd0d76271835c86b7138c1ad41a780b6069a286c4df0a19144626f851086b3138c1ac442b89c210aa212c4e10849109e27084268b1b18f430b458b8c7a17c22c2c63d0c19111e32684468b0719342f0457f8c9a16622bec6451b1d15ee2e785cc8af3173c2df45738b9e167a2b7c5cf0b1515a62e785688ad7181c2fe45658c0e17ca2b1c6070bd5158630385e48abf181c2ed455d8c5618822adc62b0c31155631585d88a7f18ac30743cb8cb20f2a29ec6590c3514a62e28628898f189c30143c98c8e0f22253c6470af9117632a8528889b194c29444478c9614a2221c6490a5110f6328852887b3193c29443cf8c66131a1e6c631098d0f2e31684c6879318041ec412d808604b21dec5c71c690ede1f28d54876b13ec6af438780c63502038c05f00e10c76032831c835f018c0d741a980c606a20d5c063035506b603181ac8647147c1e543218a3e0f3218cc51f079d0c5e28f83c880db017c036407380be01ca073c06101cd039603080e481d701840754315861e0372188c0631c850b860088df8855f13e428a42ad85760bb2148c01115010a060088a7e84a3004453e4241802229ea10ac01114f1083e0088a6e841b004453641f1802229920f5c0111505073608985a6837f18ac2ce41a1806a01ba0b9c113017d04c627d8514825f016c0858261034e1654302857101b104ae2b2858481db09e44b040dd80fe396c035407f802229d2035cd79025603c4097826101ba03b40358e510022147c2958a7300fe04c40b988a91332082c48b8a7503aa050c0d04173802234ba098c06b054a068400c8e5102e6017c29582030342050c0ea806d0262021a0d0c203049a05ea0b9c01114e614ac0eb83ff03d504be0358e5100a501fe0088a8507fe01fa076c0f1002229f403580ed055204ba09dc14302d104be72880110a3e29c453981bf14d503b60088a7701bb004453e806b096639446b681f5002213442958a8514e20cbc24082610622191c31280dd14f612a4541843b02fa348c0a18a79086229b421189c881bb0cbc00884a9087e2a0a035c12b01e201ac1ff80ec80ff004406e407980222a12035c06b024203b2035c01114fa01e403581b901da01fc0088a6a80ff0edc08580590526024c09d8af31c0e04bc2bc86270ac201fc6ea8ddc8277024c149810b00b2010c09d832f1c1d04ee02180930526042c02c812f0af2189c2b0807f0656158a076c0ed00d701ac089813a80d736dc035413b80f201ac03181ff035e051409d8db7037200445378a6b1bfa2a7402182931d6501ae035811300d604840b9406b802229f403c81cd00a606e4130851f07fe01e41db810b00b200445378e191502010c0a0832d00d6191c2ae85810b8201fc0d08251133208fc1078d7a8343098408580590a3e0a3c74d823f017e025406f856f0c4e164c0d0820d115107ae008851f1c320a0453241bf84c206fa0e6c0790552014c13081cd0022147c53581bf8526267c0df8998839b01e40dc41bf8626264a0dcc01114e506962b0807e82e701e415480110a3e29c45398a6b1c320984148412b802229a203cc07901e3004453b4079896603c403c41179122224a078c12101db004454280dd8a662a0203cc9cd00f101f6407827b103d01e602984b31bc6004428f84d1099229bc53b8a7d150a098424089c71c323754235824114f501ae2b583bb0022129c53b405394e200460298011022e080414682491c36014c0f58011822e147c06e806500fa037403280530022147c0358aa903fa0c82035c0ed00222aac553818b0a3e037451c830f00a616ac26884c900d607342358df31b06222c6ec8dac80d701ac03b807900a6045c0d240dd9af203b4035807700f2014c008811700822a9c555818b01ba018c6c281fd035e06c4145828d0276364a06ec01100d601dc03c8053022e06fc0d28aa880d70374078806b042a045c06e805301e206e403540f180a6045c0b9855501e101ae06e8065022e147c03e80dd01da147c51c80530022010426884c9154e2acc555818b03c201ac0e6846b0666112c75886b71aed0376029812b022e080406e81f0842b045c029820101b907c6029812b03d7045c0dcc201051a09240088aac825704ac6bc81738122023c029801114be2a8a095c12b1af2014c08b81dd0516004455381e11c5e2aaa095cd7901da014c138801115562ad4553812b065a0cbc4568ab88257) (ReplayFast.packedGroup 6 0x11e4212461d8c3a120a567c52f0c1b03f430680fa959b104c21849b5886610c401f89b4959708a4058823a838f125413781590416071a563c03900d92b16250845085130a240284ac3993630740db8cae958316142dc4abf8866136411a4ab982b210aa55bc06500c20f7c1904ab189f2145a557c4db046d29b61d68a6c955b158c1ac470f892e1c3a555c447154b18e428846c9891e1b2253dc05f00c6127453d4aa380be018c10e8a7e953b017c03083e5016a03fa54cc3e10752267a54bcc210376318a328c65107b12a560dd81b318212a4e5ff81b718a92a462078426951f020c0408065051a01aa546c3d90c762242387c4910e1d2a06032806107ba2a02545c4f704892a1634e8a8387c6017c030813701f92a061a0831894ff126c0eb45bb8aba16ea53ec43d0a7e109253dc16503b1195e32b853694ab09b452a4a7789da29da53cc5450cb929de1228d4514eb15243214a7384d613b411182731a9929b627d851894d7007404080be915b22b41ec4a6994de0d62211c305032a108c464436594d2050c36a850102d212642098431044a14c426e823706ca03dc6964a6983ea359252fc03900e1234646e88d10592230a52ac491033e110c701826482a305440a984dc85cf112c173499380ba0cb42be48eb89de14da457c115010d06a60f981a88e773464286473187c60ea419f8d4e8853103c2144727807e176a38fc25d0ab313ec1d685148a1f06dc03485590a1d0d5e0fb821e815b08040bd404f86060d5c0278d9901591c6601f80288e1b04fc0dd850e8e031064378c50109b9031e08c80a1018d1b8613f8d0b1a2214e2363c1f7051917ce2f982aa8d631034213469387c214c233bc3e106e5198627e85168a8f139c2a3464f868e0c8a311c09b01c907160e286928bbf087415541c58bbe07122fbc4c90a61177e2fb873b0bbe1c9c31186f100b2017409b83ad075e1c7c38c84f107d2192c2b586610a72096c13882a68c4717dc39d805900ba0eb41d7871f0e3213c41f4864b0ad6198429c82790dc1177e31183df0a3e177c38683d71325188e32785f70e76188c53587188c9f0f7c28f85310916126c24c864f0d8e1cc42ae8a5f09c210f2311c3af0e7109a613582688bbf017402b85310916188a0e2c5f70e76015453485df0d8e071413786930de204dc12d8409055617cc15345df94d2177c16dc49b0a6107163808a6905b61ac405488eb0e62071433b8718838b0dcc45785fb037e071233bc49509c229ac1658a6f0cee0d7a475c5f70e76145453484c90da5177e2fb85df0e75178e537835e838b125402b805b03890b6e35888eb05b5177e264851485b71c34358803d058a1c0402e80570e320b541eb82b505b6295419342db80b201742f185df0bd217d469d864b0e3e18c439342d385a6006c16d49b5856a0b52358c701136a1c64534805900ba1ac432587270a3e29b42984a7189b210da537c563089929b638089b50e320174535805709161c3416383270bbe14f43274a6b87ae1c32358c9b50e3229a453587270a3e17ec2ae86b094d717dc39d8a6b058a0b2c3988a6589322992535c3d3067617e42f483590cef0e8c33b4a6987c61a4a532c431099614524dac3e10e721c9c1ba8337067e22bc38f85f909e20fa42c58381073a19da39cc3dd06820dd22fbc5f70c7226d22fbc5f70e62361c39c8655891a1952530c5e70c1610942608358915f016402e833706820cfc393871f07870fa41e145f78bee1c32369c4990a611a561a0837884d309e413445f7936a18e424c85b70bee149c36986928bef26d431c85f70d2a160c457805d00ae295419382c514c214c2531c1650475298602c805d09a6147c1bc87270c961c6252fc26d0dc10dde19f837694ab123c39c49b589ce1c044da8d44938f10f42ae8486938b135c2198431007e0adc16a49b5915e0e4c1d0839b0e321c7c1f0899f867e0dd24b0c53d0b2d22be45786930a4e258431c85b70da71b4c3704961912223ac38c83a50ced22be34989610e4e02a405a87190cee0e94457496180ba015c4b089490c47126432787310c461c342b08327059a1a4c4c9c0b50e312586245894987b6147c29846d380b2016c70e82690da609c413c86f104aa23b609b82a691d702d434948af80b20174325833b0bf222b62f4835a9123139c6a2488b858a1092443c417082a00a243fc341062d1e6610c80868c970f4c32547299c8a0a5a099c133010d1ade05a823a8d6314c4327c48b0c9d1a8e24585308d2b016402e83d107b60f84393864b0e311a461e885308cb305140d4465580ba016c32641c5838a056435b46538c76187a328c63b1a89193e02e805b09321cc439c864d881e121a325c33b0781175602185d51bbe36446f2800b02e1192602e832f0af9191e15982ec80df00e403740d785c6035c0284645806602440cb830500a118f61f181008c6b046405080e48c67046405f4631868e0f6c1f8831681df026c08880ef01c918b60b48227046d18ae1c782ec88b303946cf80a7062d068e0d9813f0345114e229845909b9107620e84dc8c53017c07f462787ca14c2312c38b01860bb4123824f0c430afc15e84dc85130a240b8461b8b560b520e8c1d100e1186611282348c2f048405f460f9a960a52306c03500e1181e0fc821e8c0b01a474685568c0712d42984601896a))) (q (q (ReplayFast.packedGroup 6 0x29143e8839d1431162e3e183950fa913de27b833d06260f541f483810b160efa30bc61707212b462078ad08fb31f641ea87c887030fa41c04aa787ce2a9a1c0c33d0701376e1668de2964702a46ed4487890e2c8a6f9c3e3075a29b406b84089bcf097411a4de38596283a6eec2c908fa2ae26edc0670201375e6a182aa8beb0f542fa4dd589fe137458dc4191635374e6b880289ba313b46974dcf807e0b5c6e6c02702d134be207848d1a5d152e273854a98ef31dc2134d19891a34626e5c03f0b9934be23d8d2e9b9308042324dc78afe1722598c34908322cc26e1c495091a2542548c15915221442308c4e10c2134662858a919a322a426e0c60b0bce2a446e0835a898f097411b4487890e10a21f7c2571b8506960d284c707dd157e23e804b0abe2ae26e1c0b5046d37060548e409acf13f46b34ced881e12120a4c14915a517ee4fb826f128d120e2fd84828c2333b41ec455f8c22157c1864a3d8b560b5a49cc939147936fe31082f29b7b080c0074d139a2635126ddc3491a3d36d61a484dc9b5f02cc0b3823a9b5313bc50e4da18286119a69dc2c71a75366e20984349b33126457c4d97893210e251bc2c71a6924de49b8497091e250a49bca37092224da6c9c07101fd363e00c802705a91bc620986f09b17082c14a4d8985da1192328c4df0ca118a603086289b0713b427589688beb110c2fa8d169b030ad418e4d7b9af6123c248893c9af7254424b8a408b6316c429b45f985da119a2c5c58b0bf135e624f84b69aef082c0cc4d7583ea12da6b8c501083613726b7c479116535b668c850a9ad30f741a083730e72357615a8d55807a0b5a546c4df15192cc627f84dc827b024c09e458d8a022cc2228c61f0b1a11426a7c03f00760de26a6c27b1a41352e1058d20948f291c1ea8a34956b128467c8d8b11d51cee246873b15a52ab624a84468b970b2c55a8aad0c2116162c285ca9a8300fc16c4d37894213bc29a4d35867629a2530c2cd14c134be0ac8d1a94df124c1668a6e83c70f5c13781e29a4f0f5c21e4ae5881a13a470f4a6989c629a22b0c4e3074211e45554327806e01b20f1c2cd091e138c22683d903c615842c2832703762b9268ac43d0aba33e249cc48d127133e620884a1090533b62c28ae4947b28f424a8493127528f64a58497147924e6248848f1271339610481d4997f123c2468a3e98ef34642884c6394c22a9262bc2bb06392e9e2788df0968705242134ae3881e123457148f188fe11cc47840ef81de1022394c2730e51193608d828a8977123432644b989e609ec29b44878ac618421e0cb43097212ec24385fb07812d0e22189c70bea2e9a160c2c1056a10c20a9c153028a10ca32ecb430cb9315626b84cb072129be537835c989313e423045c58696137214cc5c50531152e2a58d44891310442508488984309e44e547298e52342a5a1c63b11792c36223863911792bf62738d1a95bf18e42854a9b89c2078a370ca9b0a6d078e246840f138d000e0f180028c0b13cc370408b8116181254ac46d15bd2a4e54a8a9295cb12345a14ad5961a2bf255ec10d15c92ad62468ad485cf0ccc1734ab383ee22ba1e1c33d078502ae06480aa9553044c0604429891a10a2553c27b1aa518ce050863288d7016428f805d156a28e4559805b155239445538da1157a1344264846a9823147c07580251b3e0c6c08d806a80d3047403446c9892e1b2207cc03501f12ffe6ff831d06820ad41bc4bb5889601125d3c4c1078111ae225846b03892e961a08676969f15fc0e14b4b88e2056424a86b0969307d40c0471f828605fa06bc29f0e3d011606b804482eb05040ba4b47904a09ac41b483984d620e25a0c3d316812d0e166842896830f5c42c4b3f8ea61d3c1d0875c967b0f841ba47c78ea60f4c1eb87c69677140c28082f2967314042098460814f0b3416588c080d3029c0344b378ffe201c1668800966b0f6c1a08322966704743114b3189ba16ac58dc41b00510e1e0a5838695cf2b9c0c58b1a965f126c10f4b2b843e2ca61f182da964f026412380be95bf13a42068adf0a19053e225814e96470f4c19d8358960314d46888d44827b04f45804b218bce0d6258ec4010a612c6e0c38c56959b12645664b19833e341a58acb15174e0c0c65f4b1585fa0bd45d24b1187c202e2587c2fb06022ed257ecafd19ca0c1c6734afd86062bf2586c2f905fe0bf46764b0b8282150a584c1e71bcd168e2a588bc894f129c2d14b07837a35d2582cbc105ea2eea580c185078d2bfe6cd805295fb0c1467c4afb881e12342134af9882610ca2cac595171511a6206842488cb11a4265846495ef139c29a4af584f23572579c3e51d5d2bc61ee853081af004c00280d695df12642184ab9892a2ae2576c2cb1749096627e82590a2d2bae24e853095d30ce41ac4ae79892064463b45b1852a15ec3314595830a2e7a2b2c5650b6115c61ef85308aaf12740b28a710469143e2098466878f07842a14045808a05c20a7c1ef02e101a61e38d60801f053c0bd400384c206dc03480d90006003c28740698ae2365c72e85570b2a00140344ae58776037a287c1df0a1d05d60f3817495c710f42ae84828bf715742fd4ae182fa007c0434adf8c72182c2124add867e2b6e28184dc95a3124c5684ad786860b5a56ac2cb15a7103c2124ad18592) (ReplayFast.packedGroup 6 0x2d9653d80631ace1d0c35f86e90d9a067c5c7820b0dee09545c84b5594f6060a35ac6b516ca2d540d98b5896cb06dc0dd8b728e070f6c18c46a98e061c720c1ca6b0d52060c6b3873c8dbf2e140c48b76830729ac3548183088a1b7c2388d670d7d1b7e0418081003e1cdc36f825905161bbc13c817d17091cce04184ac8da3008400a82d68d730dbc16c46a98d521cdc35f847d0e0d1ad65ab8b71037a2e3a0c1c1830d5201845b28063172a1ba435a8261175d1ad60418081150a0a2a354c4f90a2e095c53541838d721ccc0c1847108de1aa20c1c1830106007c35a817d170e05b412b86d08e671cdc23886be8e072a0439741838a2e020c00f84fd095a060c5e18441170d1ae635c873308fa1c0a6b6cd6d15a53b361668ad29d97392c2314ec9826e1022763c54d0099052624681489d8b09fc4d34e9b895612da746ce9b169212da160c2c1063938fe139826b1a4138160ac8afa98f708040074c4b84da38fa2e7c0190b9d2e2e013817a96fb1b5471e8227046929d624e84328b2b381401444a784fe13b423a821114ea22f2108c16d1d19056e0ad859516f9056e0ad818b030e316a0adcc4b032231ea09fc193030a2e2a018c09103be04fc01881b303220844253815a95e3147c5784ec39c620ad40354ec195320f841d48ebf807a0dca5dac27f044609924cec3e506f125be4ce827f12dd16d61998bb4835f07fc0d744c59a0e09cc2da4383898a0e0a75ec141025d3aee54c83e107fa04841ba834501813ae66b483189d6b005c75a42678446099a75bc12101893ad601282d69d671274218414b829607ec0bd4eb1810a02fa757c4f909f6060404280c49d5b044c07d4e578142395a755c2bb05e53aa609d8ea7844a095401d82369d4b1754171800d801a004c2a14ea389360752750c09901853a6e10181809d33047c0624e9788320bac2334535816a356a274c4e9094214d22b8c51f0ae10fbe11283ee8cbf156c32f4e9584aa356a749c2550c313a4601f8c1895d30e5c574889094f3112c2208cca8d4313cc53c8d5283a7296c2498a40809f018c02f81d30d4100be017804e9d1f02440284e8d8446090a743c22107953a16111827304853a0e24d821d096d3a0626e836304752ba631c85e715d133b62468cec95a71234569464f87b6193a071c3df01c5057e24e815e955302645544e7f947201aa556c4e1155939f61ea83d89cf700f469c80b89cf313ac1cf850a9a770f5c69d4e75807a0b52215c15708553406030806506312efe56a8bb9177e2f2a67bcd0119ee0bfc5e44e05845a3812739c415059e10c2385c3d307ae1c2a001c08d0005380670084389a6b0f4c69a4e7193ba12844ef4e6f9b4601aa22dc45b09b939b609b863c9cd309e43c24e0d82460a2a52fc50108cd054e52f8e0d02ca054a733c31b00d5057e20b815f086504460888d6082a712640ec815303b536d62818db49ccb31ac5e581871911076e0ec81db043206ba70dc1671c35314608080fd015e3142731c2250e0138fe0cf81c08c9f0fc43274e0d8932383452f8df50a3e37fc035835703e10c2e025830a83e306e471f81f09cc337fc0354e3b83660a5264ac2cf06860de262cc497092226da2e2c4ff0b8931460308028869f0d3c66c4c1980ca38ea600cc01192a30640dd8c58980330040d981bd1819300660081b718a1397613d827911f533be13c826695ff06e40358aff041933ae041821e869f33ac2998cee81c7038c1a741ab83e606aa56dc34715b5396e5228d889c9314c472480fc9cb3067c1324e5782320302729c085043d393e01f84309c8712642194e0d94be12641f181371c1938fe6c2888d036e014a706c53109a238fc7068436828b05140d64e0d81fa04047068e809c83046c6b04e3f81fa04040308e330136383401e806b1c770ad40144e39843a076a71bc5b3096d38d610e81d5055207f60fe81ae95ff361457f4e33804e008c5508e3195b201aa717c253023e03026ddce271c0a36ea6c5c26f1b15297e24c8a5f1bea13546d78070877316dc31783b904cd38b6100817c9557137c5554e2984d609e414b4e27844a2b6a712c26d1c39388626f87cf09222c3252fca5f0932059421c4bbf85ee2efa070c0e1064531e60cb8c789c37347c70a8e1a9c3f140411684dc92e712640b28af8813f027c4b94e1b815e08da451c27912a9045e45181169c0b140c2e24a5f9c0a297a70cc43309b2105420b823b1c2f02bc0144e15844e08a4014422d845608b2708cd0319c214cc680422d845a00a2702c1651c09228e13d827f1145383e101817c9a27139c6894e0b995a33841308c329c0f273c13c89fe9603139c5804e058072017c70282cf016a37f24b9c9a104fe25ca702c0390932380616a8415086537f6565823b044e00a26fcc0b5047932be5d58caf031631fa6fbc23d0476089412e4c7584f23aaa5cdc99504fe259a04fc27b04f2258a04ec09d013e137257bcaf718ea063c5cd4d3d844605b469e434f869e0c8a57bc18d032e2e0a32ec65d15ed37d61f185308f5337d41cb8df5074a1ea23eac4e70e75162e3ea858b07460e64510477f8efe0e841d2877a8eff24ac1d3877e8f9f1f3c1d083a50f811f3e50b83a70f9d1f2e1d083a70f95290e52183a1072e287a521ca170736290a6fac9d5073627aa6f1c2cb0291291627f84628fab)) (q (ReplayFast.packedGroup 6 0x9840fc8bdd012201dc02c83c7012a00942c08a9f1b62116c6f2404783da004c5f7820317b207fc5ed814103f22f74048820517c202845e980a501460f1c543843b08a62f945f6818d08be04ac0b8401383da004c5ee81f303ea2f6c5ec80d70b02011c21d8b09009a2d42023c0d70b0207b40098bdd03ea2f6402180a117a607dc5f081f317b609840a0807700b20f1c197854f01be2f94225814f16a2011c3ce40df83da004c5ee81f717c2009433982f281af02845e981ed00262f740fb8be103e62f6c13081f517b2050403b83c7012a00946f58db1034e037c240845680270294051802500462a1c0098bd901ae2f940e482f3017605fa06bc01317b202445a8810517be02845e980a3014a0f1c011824d01ae05fa082c19717d9004e1718091020a2fac19a8b5100ee010c0508bd300b20f1c6f28ddf0a423644002810d17ca112c0a781b5002608fc2d482e8821b01dc002810d0bba2fb41c5830717d1043636c8bec820b009408283330c562f92082c09116a201dc02180a117a601641e38de5004a00143158be508960a240da82fd047e0e245f4407783da02845e983c7003a01dc03d810d020a042c5f58bd517c217c4559820117de2d445ee8bd9031612a45f286a90b6912a600280db17d9117e08583c7012a0094130831f08b7037c195845787660c6c5f34455871e0bca197c33506660cbc5f58be517ce0e3c75541c988ae117c26e40d7950e07245f78333087601645f682ff01ae2b221e3c1dd03db007400280868393115422d414d83163a3a026c18f17d900165a88bed000a023c36d40058cea05345ec818f020600145f2844505fe3a940f6811f17c1001654380050dca0e2c17680250c4a2f7a002cc5717ce01740a68bd9031e04845f58675020612a45f785291cee3a7c0268be317ae0014691843b0a860f1c0f381c88a5305345ec8043020615342948992898b09ac262452983c214a236cc18f03de000233ac12117d60cc419686d917c902460488b50842f079410b414d8cea05320e4cbdd03922f6a372cbe9019e1b6e0898bd48afb0f841bc414d810a05340bd452989662f72254c04103de11042a1857d000a3b1a06dc011010e11240ee820103ee2f6c5ec8bdd0282036c0b885870a5212a424086d998ae2f9a36bc3050d5f0bbc1598be281b7004422080db17dd077e0ef81b304251aa617e83fd17d1188631082ec8d4f16ac38c46858242030233dc44517d905360a1814d047519d61268bde863f016c58542e3831a2fb2144c44b0666377c54f82e30026053a005c01117d90006220831f0002002c14440d797be040c33a8bd502e602840628bd30216035c5f04675820a18cc5e94673871e14cc5f5466f846a356c334c03b017118a60cb819118d517f661089fc8beb27bc13c89ba8bdb17b44b6827f133517b613d827912b90d9e4b7827b06cd0f7e72e88fd04fe2432070c3df01c10c7e0f7818f063d167e2cf8c5f18fe061c5d5459f8b3e063c0c48b748b3f31140ca8b828ad32bdc65743c5823a0f146cf45639cd21e1a0adc189031e2dfa044c15b0ad202242b1815b0ad202245b943998732218c1d1884887330e741cc88468b3709ec451456982b6064c0ca81891701158e0c68b6e897f09ac410448389e236a2226c4931251108613787fc86cf09e44af41c3936a0b4a0dfc48f0be9034e0df81c28023004400a80d300be007c01083e318a10d6e68585af1a0d004633d801108fe1a12150c4990d250a2e36d86d706261b9207bc05f00c617f2069c0830102008407b813901a612641458e311be9034e07b801101a61bbc23d86a681a70d9c04080f702720f8c31480b501520044241847b0d5e0d9c07b808102720f8c31480a9016a0a8413583bf024a004426f80d30ce619bc19d8a6e81a7137c1d280d306b60d7c25f84210ca1034e2f685630ad21134069848b0b3d120e33a87250a8e1c5a150c2a100210a661358298877f1c2c38a83d50e110a8636c86690a8e1b6a07bca6b1d26007c551801502d229ac74a80f71546019402f84990a6201ac15081f081ef007400a80f716210d9e040801d002a2a041b3813901723a54535436787fe2ada158c3df0a3e0b6a13bc313091e120c1df425984ae2a3c0418b2f0a610046008802104b21564176425984b21b3454286f704de1c4c13b8743091e1ba40cf82b10e5e0c4c37486f7010602040328063051609e464f42b180ca018454083db0c9e0c8438e872307ce138c13c8ba684ef0f5c1ea86a884b3126c38982590e86004416e8021002a018417686bf0e0e193c23e872f0e6e0c4c56682e10d260b5213ac4e115c50966008802105dd060e26784d908c100460088d6714d502260c78197032a310a008ca85002101560cf86e880231bdc34e86bf0e86060c0cb818f0082020c032805f00aa018c00f83370dd2004410f86cd033e31bc6498c91180e323c0be82ff06560ac4044827704ea10ec6f040118022020c5958258866f020c040828a84b3017c0318a7e8307020c031801f030629ac12c817d1ace1d0c39e86e914f61b340cf84ad066d0d7636d819f0e550cde19b8441087e31c219bcca9088a31ca12cc18314d62d94104808300c612645668d99058a055c5aa821f04b2095411287430d9a1ba411b8491033e312c05480530b3614c437885e907a20d9c19b835d0e39) (ReplayFast.packedGroup 6 0x20422ebc33f0ced04e609c84088bab049470940ef875203bc54c45d184e616fa2ddcd0f11d516d63de848d0f810e261c488908b5309e42a540ef8c9e0fc407740e581ca0c622d3cc7b08c50fce24983f286cb13bc1b2425984b609622d2c491189504fe0c8813e8007042c001410789fe041a0f8cdad03e1168610e8ea28b1b13fc74b458b893638e22c3c3dd10fd160619f8ec0823304646be435d822a147c1028dc5002600445a2806115760ffc5a683bb1b462c4c02f852b1b6e075c446835d1605158e592851f1cfd154e24d8e348a9b126c0ed4543892618421c0c4f1070114ee1358cee8a53147c56d43318662162a290c22b1ae112a623c88f088bf00ec6ab408d811a2c1a0c0c20103010ed61d581210769116e24d862688af09cc228421189ea08420aac17702a911561f0812088a3088c545442b89c622b2213c60b081610921fbc5f311d90fce1eb8a60878f137c586439187c63b221c4ce451c510d962088ac481c30fdc070435989c2138c509433382ca37da198c33107361f2a198c331073e0e9450843318f6e0e5c3dc432f80b63692195c03d0d710c7e31a864e85d3073420442e78132185a106c2e50512096c44082e70112394c2d3418983d608340c4820e85cf0a2412d82e70a260ba4750838501323ac400742e99afe0f7c07842e79d5e1452172c2570c310b8e12d8289846a09f6267851684cb096c11a84cf0a3108b61d7851c82630eac0984121867e267c1b9803d05ae009415c82b505660e440908d8d017e2c9c0358adc842f08946dd4213844618ba0ffc03308c507ee6a182a883e712346f1411d823a1fec13587f8823b09bc136881e81d7138c2f140e581ca03ac08e831683bf077c0f988d683eb006401180b883e723440ef82c7119107be05980af163507b601e85da83bf029c46841dd807600dc07f41bd890a16ec13241b7844a06d67318dd28367126c57841a7910e3aca0d1c1651bf9066e11480c2812314bc0488a710475061e2e8851682e3385471884dc82b731d44b4414f87e603820a6c49b159d050e011801702d104b60968c8d18da061c5e8412d82b62e340ca8c4c82573a9c749410d88f6056424a820b084e31dc309857b0ade0a6c067819a820f10641758460820b32f464d82611861037e1128e9304aa3a5415282a704a600ec1b240db84d620a2005c00b1836300c0d98c0e81af33e42088450814b02140be40a3843a0a92050cbc9179a14cc5d8409583ce0c7a048c2cf05a20dc46fe407b893a10da03bc27f04460e7c53b4051833e088c13f826d04c9013613d8d8a808b0e5c0224047858a10aa022c339059a0f5c1ac404382c602dc11d403389b2132c1294013840a22ba006c56304f609fc3c7400b8016325c0dd8c5a801706f40db8c52800f07d471e8e95043d00160a186a68003002c0038be50066011c5ec81e116a2062c0488041000a00045f68011010e07fc5ed805b001a379418f8a6708761914357400d800200145f68011010e0814006400197da00045f3805d17de001c5f2800b0066011c5ec81e116a2062c0488041000a110406d8be1001a19240da827b0b42085a006cbe1021e041c0214001808e001c5f2803317de00345f0800b17b207845a8818b01220ab41c5838f17d22fac0878bed060e0002006c00717ca002c5a88033008e2f640c584a88017001c5f28b510066011c5ec818b0026001454380bf018208fc1c6838b071e2fa45f58335065a2fbc5f38bed00160aec6e2830703fe2f6c0968db90a9a0534322802b17c608b42c68d22800f004c002800d00f6001a006cb51006602440238bd903c2062c33d804517d9001e735800d06560cc45f3800717d50036019804717b207845a8818b01220032003cb51000a37143548033008e2f640f08b51031602442da8bef17da07fc2228bdb1612161c6dc85d70a9a0b94003814c808f011c0fd8bdb04062fbc019809116a22fb40cb804d17ae068c0ef84810b4a2f9c5338d810c8a2f8a026c033008e2fb45a8819703f62f6c0ee80910026050c0268e9117c60c14322855300a236cc109819f114901465a881971b022f8c18288cc809b050c0198b51032e011c0fd8bdb04062fbc0ee808300262f9c24080770c8a2f8c01f802905662f9417f88cc808f2fb40028011010d00ce5ee8bed002201440198011000a110429d8bee806700445a880050066063c0234033809a2fbc0088005006602842328095010d028600880a280670044019805181462f62019c04d17de00445a8800503de27340438bdb01422c246dc854d00662f94199804480672d4436b8b5100a200cc357404585fe0112026c0110099028e0028e4a81432d440488bdd002600140fc81f503e62fbc5ec8bdb0882063c58485870bae02845f282ff1cd60b9a050c09117ba07e45f7809583ee2f8400980050ce6030203bc0050aa636cc2a680410022021c725820304022f745f78be10122065c324827d042d003633d85d5001a0ba2026c0050a75011e7258bd880872f541ff8bea80270f1c04a802501422f4c02c81ed00ee004c5f781f9040a07fc1018bdd17c22f6c5ec809104c2010c023804d17ca11545f5831d17ce2af41968da6809b07b40098bef04062f6402681ff17b605041e381f917ba0b8c33d8170809b07b40098bef04062f6402180a117a608145f081ff17b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11454181e3021e01144488639109a208413f8d13093e3a0c42387130ffa0f64556410f808a053c4098a7f021e208441983e1044606921afc3411d71053e022814f03c6044453f88210726211c426883314e6049442283d909260ca626f84471a4237bc32d820907ce12e4204849f03f714bc25b41e3808a204a0a7c045102629fc087c6111041029e1f181371bd223b42ef86c702361832022c045014e043c0f1814f072628d20f1c4ed026e09c413f8e9d065226aa0a7c8910c6e352427683e30a960f9c1c883a9029e088c122414f935e268c4d384f71352161c05a8bfe821f0114053897d1302139c0a7827111ae043a0a7c1371d3a23fc6978894821f0f8c4c0854b1a260f9c24f84a1072225fc1d4897907d225ec28f83410b0e180c0a782ad1b8a372471540a7808a29ac08784ed03c609fc2768137014e0e4c198839107ce0fd429c81fb1a86196c2f884b70b6e3a0c0a6877f01aa3892053c35f04fe088c27688910c7218dc3058d4905a6090c05388c3142e11ec6978afb077224aa053c3e309be029c23d84bb141a34bc57d89290773061410e81b91651029e46080a7119a0f5c10a8a5505b622021afca1304fe088c26f87bd074a344c24f8a0907ae1c2c10e8dfb1651078e09b89ab03c609c474e8329921e229469789ae83c726940f1855d1145078e09b83e3112218e42c185e71346124c16683d706522c8c1af410f808a04dc4be84e7021e09c474e88ff112a34bc4c0410f89ce25dc44a847b114612ec4ba4045808a078c53f810f0c220e4c1c4c0b5098e2cf2087c1e3050e29fc022899d151e0f8c111810f0f4627541d28a76821f088c29d86fd0df6285c3db840f021e06961c986a107ce10240928a72821f01dc11184ed09be342c302867b0712043c31c8335094a04a41dc81a48a77088c26f853b074a16d454283d70f6914ee11184ed1a1618141c4863907ce04942db84090a760ec44af80d50c9e264c3284a8f87c6257416d8a7d8a3e39824ceca1313b61ef430bc3a50c2d078e1438a7f008a26ac1f184ed135e05244878d2f1149052624d80f10a6101164be8955008a25944aa80b511ae1cc4263899d0b5229f41f38d810b0d01164bb896504d6137c4c0848d0292147c59488ff12ea078c1eb830f0c6201120a4c48d12ee137c4bd814912e92986111827f14c22a2a133c27f1a1e380c1338d5294c316b435085b704cf0f9c13380d51669267e1a08731029e03122b2c9b1144a02d41f28983098e0dd41c985650e6228822b2c27f0702159422848d7816a0f943c48393133e2982394ca1911ae34d204ac27f0446139c33d8d0b0e5218e431b86430c0a04242db8d490af60cd45da82431c8e024c04a4a83908e0e9459f43f7826e2a0c1fb8390950f25dc1d2878891470e4c45185a2879f0f3c4234a8589e6111c2d682448c27184c4234a7f8b3625942cd827f132129f64c1896512aa25ec4bc83e90b5105460a881ac94f3138453e4a7192ba116c0884a6f88ea289a533c47b0fcd29864c1839f12f128ee19f8dd492d30f5442244bf86f21cac1a2834302c605740144111897e25a44c840ff822203fa51ac3e5016a218c3728b3d142300fc56b4a0b9ad2161a503c16f118126ee0cf84c492bb25744c8826f121d131e05a84db098d1bbe0fa823a8c27214c1cb88488adf05645a5820b0c2615bc37749b39b0e18520b7c16f1199266e16687b488431084419499387a60f5c503496f859a21124b4c26b1065257e249848d14190f661eb8844808b0f6422185e91c06257c4e989e1008a275a4afc95f033e341c4c18975008a25e24afca0d1462011450f445984963a62190c4590641157623d88a48a13089431044bb87e62b7a236c3a512bd113624a844c879f0f4c42543cd89da1622131c26d1cb1097e23d846d119506fe2078313079a0f3c2ae856b0976097c68b4149881e0c4c19d82cd07ae09ac5348149037e2a6c284826292bf0fcc552495d84da09ac48e48f180da2b1c01a837891af28646ed8a2a91a30b344ea41118222040245dc0b31c2d22be04c80c088570ce421548ad82ca127455f48a387ce0e42446c33904251cae395823a90ff02d435b84db1339218e05a86b709b60dd2087c10f14ed1cde39b823a903f02e474a47cb817208ea3dcc25b0a391cde26d8b3c8d2b0f7434a472f9a7e0ebc2668b3c8e57136c1bc472584de09cc71d8d068e3b12746fa4719816a2abc4ce4717891a370238ac7150e2e296423e8a2e8e2f11dc2388a2a8e2b233c47a846f11ed060e26c84cf09aa136c2338dbd030518b601f862c8e2709b43fe470b945229544974709934611e44d946ef88e23412372c3e506f515ce0ac85730b491b6e02b805d17f51b6643883e910d51b5e27084e314911ae61f0837a8b2b36d42ca46af823a111a2c4c4df0b111aa65058a35059628ea33dcd0b1a2212e233accf3194a1204674467387ae211a324ccd514f231fa322c86907ae218208fc11f02260a9c72943c59ab60a1a034c06916660f141ba462f899e1364231462b9b8625342488a5a8c1f09cc3078d3c8c4f13840a4429784f20a5a312c84f08ea1f9a30bc2730c23088c53b45f3824a16fa2f1c3a5074e211a14bc2971c8a22f22eec5dd08f611fc4ed45dd9ade22ea1ddc409022604e203ec5dd00f90cb602c83bb065a06922eec27904fe) (q (ReplayFast.packedGroup 6 0x140b280a1000a1264051c4390866380426c803d14c5028600280a1082a006c24c89b502a605f401282b7138a137c40f8635023a085c381834708ea213a050c507000a054c051817d056e126400882f30b3a134426580a1096e1784256808501be047419883b101822a3469c8bbf0b51028605180a11a720b540958e5301810286002850702a6028c0be859d09a20bcc15b84990022365c68f8167036e16d42a383b10c0e092c5df8d290b52028215bc10f042f11fc23987f0836f141c309847f08e60e6c472417d802214045668d99007e05f401282b705660ad4563850f036e01ac0f88e6f1b2a0d5c1428dd682fb104c2ce40a3800a054c24c801100e6179c051801b082a0ad4700821702c7058c03540a3800a12640a985830bce363c0be82c50a8a1674216831d0c6217941ee811d01462a342ea85f5126e0cec104853a8147137c1d383a501460d1a2fac11d11222a342ea8643126e0cec2bd88291c8e20ea2f3c011000a02ec24c84311b2e105468f45e5821e2d042398a468b07104c2eb858282fb05f47078d748baf1404255817908c517564488a8d0c722c8449b45b581323a522d4c7fd092e21122cec49915de179421945818a82075a2aec271053a35e468943479182232c4668347118d152e008843908660b4444345478022221c04c8d5a8a8b151423a847f0f7d15163b384730ee114ee04487ec8953211c23f87ea87bb095411280bb0cdd0ee620b8316814711d450a40139d06004c0514347891e0c4c68a43418152151a141c027003605a2002c00504bd03861a380e084bf12a412f84a914de232209cc13911490016280800507720d041dc828286830a1411282551d263aa4129431986820f74072809b06310a0e008822504aa3a4c0a18ea90b3a0a0c04345098022350c74d80868773004474184ab010e0a141dc44c780223a0c24f84ab1a26021c13883b9826a3a721afc51f068213720b1c0dd03e104ce6848e1e803300640b1823b00d300d42a64033844a092c72f80c0800b0014099803307ce127c1f0801116020e4c51a806906be37fc2f8806b095e34a210cc39b074e1db2019c133000a00cc1fe82188267001401983fb098e141c1d883e705020b6c49c85dd09ce152c2d4853b0e120f5c328826f0a122572002c5dd006604cc00283b90726224431c860b093e344c13c82710c760f8472b85dd09be2cd46ff870900d60b6c2da826f14e2142623f887c87730f840088409141612bc009839f9bfe01ac69541f7873e0e9c4d34005806614040fb80050a3e37fc035824900fd0016280803303ee05dc09983e1044a141c008850908c2135c20c831706f237dc75a8004862f02dc1dc42198aba1602099c0330a0e0ec401984c70bba0b4c099849f0a02344c14082790a122efc2a241338a0200cc0fb817905a6131c26f8891050218e42848461177e135c20c8539063a04cc1e883e30222111a099c01105b6102418b8133043114e629c895f145116d649c8e7d122e22a44d48ddd13851606280846105da0d0c15986768abb0f8426b84190baa0b5c33b4545914a11ec4d544c783fe131c23d8a1b072e284a263c8c5072e230a0fbc4650c5e118c2688620806716d4019413988f222aa019c033020e16041d484c6806716d401981790b0500ce09c8401020e00cc2328a4518ae134420d863111220b6c49c85070022101c0fb82198a0e137c31c863b043228cc5a3829b9cfa219210ccb410d5d07de45d81010b3237da09cc01102720fd40438179053504e6008856505a6041c019808502f2291420d813907a20f8c0fd81f7043224e4050c34f01422a34182811082730a0400881391176356c301824b05a60d3c05081df031e31e2019c5b5006514e64af848f141100ce1c98107021a00cc1fa80110a7205e404345398726041c086803305370e3c232410d8b02131a019c011006605e42b2403383fe041c2ee84df002200cc522831d049602f420584d10c62021c08683d107c607ec10482191272108469082790a720e944d2410d8f9e0e4c26f840905b60494300877f1272081c137819d021a111c4e385c90536281a086c5450aba230c0868a128bab3afc1ba45b58956160e0088565817a021a0ffc47f08f20e8446e4033820e004452287cf006602f418e82d3010e11240ff8af703be32646608481198d15762a287cd07aa1f122a2c3a1132514ee2fa8479134914e63c884790f35131e16b85d6894b117c1bc43d987d22bd21dcc0b100510e461058e4683ff14040fb81f903fd0d260bb8a5e85d30d246ea41e39796399431486d5196d06fe4b4884a821f0f643398a02814f0e944234077808a214c03b8045136228ac053813707c6260c0878a19016a1cc406380fa821f0f8c09b822304fe13cc08781bf0a8a16e20dfca311c3a2ed406a819d033e03ec49a82330b41043e51884e104da24d4594851f144a0cec0df8a0e80ef0114515810f09c201dc1c9885313622784135898304fe13cc1f181e305d20e2450c42e987ae283a0f1c5bf0baa37c203bc04500ee214a087c493141d01de02289e11362260c5188077133e159203bca2b091a09ac11184e104fe28643948a250a3e2ca449a8a0f07ae2952022c04503c6043c426882104fe01dc1f38a670b45053e1f0814e834b0ea42eb407787c21d3c03b8849029f2a641d482e8821f) (ReplayFast.packedGroup 6 0x2cda110c0bf006a025427682211a1618dc6a486391ada0b140d283470c1601145688822844300d405f809509da142c31c860b15f61fec0ac87e4806b126c05f84ed0a0e097404a850b0c72182c57d81571bee08d426a82270a9a00d434985ea817f1234276850704ba02543508d0b1ada346431b82c502ae1c646f384db044213643578355017e37fc25d809509da35b416287191a32055c246860d09fe0f341df8d4709510d5668586371a9218e42db84ed1a32123423f83cd06aa115c58c8159114d12ee25d83550b020f32350c4ed0a0e097404a850b0d5e18e43058afb02ae37e43508159124212ec48f46af812a141c276849b0a1618e43058afb02ae379c26a8df48d4322dc25d88b48d2301fc349467b954e053a2f3c5e710e51606135826f122113fe68586390b6e16044a08b191379043627f833f07520432337ca7b093a10cc26c866e818f241c1f98900818b03140638ea11d59044e0628ea1022619ce6178bcb01923102337cdaf1c3119a6135880e8cb7316448c41a79596069c03d84d90085097e12f871481df0f6c07741a3953a068a328c3e510c5193e02c86da876b137c36b427789f60ed206bc4a101ad03361ea8276805f0334017454387ae150a0d3ca7b034d18d670d84a88c5300f42f545c19d42170406146259072209a309c26f04d61dda308c611074a0e843d146118f4e0e9c4ea460d8c1a248413689948c1b09bc135891289d71d34135874a88ff13ac28586371a9218e423f811d0a4e137c6b68d19081e0b140ab887f0c22184c13689950c1a265a309c4df08ae248c446890c8c2304742758d6d058a34640ab887f081e142c31b8d490c7211fc29384df04de09ac22b89150c1b0ce474387168c0b2104137880a89d713ac2768d8304d625622f9c5f310691806420826b105d17d61d3839b0fa517ce13588228bcf025442f84bb10cd179624d86928bbb33cc67e82f917a117566788cfb05f22f3a2daccdf17660be466d4319863a0c621dfc3d11a020efa2d7c2cb05921f122cec04314790f2e26e85ab06d239d2046c0570119011e023871886ab137c207873b06aa0f2a055cc33185e31040558bca88af24844898457127d0e0e1c18a8a88a321bc1ea885e868f0d1c139845110050ee61dc87e2813704dc1f18e6d013603f22c1c82b04d620f22c0c4a10cf502fe1f880be8ac7009c15e8d0c8abb030c75083451679152e43383d710bd151e18b8df68a8b2ca412e8b168a6f126c2c085a08a13097445644c7901209b441644758fd2123c3f940e3804e009400d81690f95038623a8786817f038407180be895308d411e80b31c29129645d823a88ff11fc137826b11f511fe4a9826d11f911e641b83d7106911d63d8877900a21e3a1eec23507ba08da239cd6b1c7a0a921eec1430cd10e5e11386ee86b736846864329902e0f5c40a417182e21faa04ac09506520d6c04a862486b70254194847308fe02543f8434b87e2053a194c15304bd0b1e2c081d481d70b1c07541a387ca02d464a886306ea0d1468f409583460d2c04a42fb86321ce215bc2b71252123c49942b78922125c5064095812a0ca20dbc44d125e12445144139859e089c18b4095836e25cc0d181b708760d6c23c80050bda0a1c24d847f056e04e42ee826b012a0bec2b1869286b7068c1f0849b002206cc74185311bfe142403581350be210241c984c6836f068c0db834b800a0f8424c8e731b322b3400881610a6211d418b84c9153205f2175c1f10551043654c810d05d60b9a10bc86d07aa216a0dbc1a3036e11fc23c873111c60e6c23c847f056e342c2d7835a836f11e423f87ee834706dc4b981b70346054c25441a387ba06dc00281a30696290c3d483a1072e085a1a5c005036e0f740d18d99159a1264252849f069611fc53f8d128697139c6a286371a1e14da0d1cd9902c22b3401f8011082613fc0d182871d8613741a586a68a6f045c29b4217925a124410b44a5896e38f429d43dd836e366424c800509be12942a283dd12ee24ac50b89a5028a088c13f819f14aa014c348454592e606da1eec4a5036e141c0a9854507ba184a2a2c005036e12646cc816108ea129456682c502a60f740be84c90a620f4429d849f10262ba47628d128a77191c23244a5836e25cc252847f036e3664002814509be226446f8883114e09fc0cf822300a629541e886d281cb0f6c07244a587420f740db8d99159a00fc24c800502c211d40be84c905aa0acc232853109661014154855d055511d671e8e9b02f50f760db84ff1b322b3401f80050346186c16a8ec31ad616321dcc26d0fbd085e1c984df072e25e4496821714090d6e44488f300a204e21a3c19f06b50ca600280458a0e011215bc005113a11fc4be421784f609bc1eb85f3065107fe58d8462836f0014283804503fe0014283804508fe04e40db822304fe29da0dbc005112a11e444e41a38022060c1758e14813b027405c4101806e00ec080417d8826143c15985f882ef0cfc2098e2682e30f5c3f44133882a0ee2050c0111a3d00160028499002202841f08e7302e204cc0af8317034505c600b82d102e2152a099c00502a601cc0508133042e18920b8ce73002210c426b84d109961292099c4991ce600442808acd1b32104c01f85d7010e02f417685f9167205dc2598d09026607c40b840a18142))) (q (ReplayFast.packedGroup 6 0xf416c4007800e17ac30287b906620a0430680070bd618143dc8331050214ec284822f0c2e2efc12a80768c2f0bb41788acd01c5142601f85090c1b1264695453b800e17ac30287b906620a0429d8499095e12d41ee82d3054a136c267822518f601dc31784fe8a77001c2f586050f7214ea302c3b104b6145c20184c9099e1b4c1ee45eb800e126c009825b076214ee19882811a55001e25d80070a0b116415440078976096c19883b10bd63a54003801b007e059c089c07705da2efa003c4bb043a17ac003825b07620cc4140822f1d2a14ec17885050c362efc2f381130beb025442945e78ece1efc3e18791094e1e2229dc4b308ca179c29d82ed09962bbc07145eb846612ea009caa30025179e259862108c9160625a8b1d0a3e37fc06e4557855a0372284cdcd05b113fe1788bbe8903120468144ed804a006c05c44c1884219d417c83888977170411283528953101c155447f972e2f342408bc488af2e4c0dd8b78887b2e4c5de8481176d07c60f882a4884b00f401f823c88432f1c5cc848117a10fce56a8b04873b1dd41ce88e6879b02240c082a8877b0954535435b89ae13341ad439b91ce228427b88ee871333f467a8481194d0dfe46d87c9127a012c35a4033850a00ca1b2c4d90832106c1aac317046d0ca61948cc283e713840f94353846a08dc01d8d2c86532ea417c8cc88537155c0b28629047909ce271843d0a7e0b2c21284c114d103b629380ed10a9091620884a11a6e0dfc22742138ffe0f5440241f790460f5441440c7818e20d20ecc06300be07620d3c491155503b6247829a81c30b2446840c787aa20ea034c48f1221011e64a872b05a237f2022c2c510fd00d601a8045008e1e341d38980808f011401a87cf00d213b40228095008e1ec428686371a1e19ea034c045008e00d42fa87c0808f011c01a83a7008a2142023c035074a0e9c0228213142d011601a8045008e01a43c583a10f1101a60228047006a07dc3a44047808e00d41d380451025011e01a83a7008a084c5434045808e01a402284ed006a0254063850d0c72190c2db857b0efe2c640068d8b0ec5031e0238045012a22f431c85b701c1011e0348035012a0e9c1d280ed008e2692034c04509da00d404a84df00d2069c13983470a1a18ec0638295063e091214ac491091e1df2139c1a700d21d320d3c1a7006a0e4c0d141a780d2011401a8393034e0a54194834709da025449c8272868f09bc3a343298726354214ac069006a084c06342738a1a18ec26f87590e760b145d282458eae39f43a84213806a07de1c985070711069e03480450ef21eb46e8876480d3011427680350726025428383a700d20adc1c48421063e06fc2c44069806a03b404a806881db00d41d3804509da025448e850d0c7216dc028899080d3011c0fb40458a0e0d1c022825d00d101160768045068e00d404a84ed0a1a18e426f87590ea6103c39d835304261d2a076c0350726141c0768045068e13b404a850d0c72182c0d381a5058a2b4c3ac41a7808a0d1c0638034808b025401a81a7008e01141d283471049069e02286110069011601a83930a0e0114076c16514f61cdc0d381391bcd031e3aa839b0e9d011601a83a70089011e276850d0c6e35241118273048900d604a8035008e227c4b885110c8615ec063890901da362a063c035008e031c40d40bf8a3e0f6c16d4047812a13b428586430af600d402383290c0a02fc14a8273105d0a5614a87f30416202a194c04709da00d4283825d00d20d942f340bf808e00d442040478a0e09740238095017d011e04a850704ba00d4276850b0c72190c2bd8047018e08841aa832911e6252c6c5827313910ca619483f3127626dc1398d8a86ab237c4a18d8b04e626fa063c0350a0e0974063432991be0fcc46c40c796520ef41438b16808f13b401a850704ba011c11089f3012a02fc04a850b0c72031c4fd4221809a0882023c0350a0e011c28489fa808f00d4283825d0652126c01a84ed0a0e0974023849313cd011e04a850b0c72182c02389f3078e0f4c2b889f886530254276850b0c72182c292804713e6031e1f989e6808f011c6fc4035812a0d5428886430af600d406387e1065201f46c54329806a0ca406387f686ab00d440880c7865200d4283825d012a0f3422b80c70922123c48040c7812a031c05fc499017d031e04a8221018e09bc1aa8aab130e0f5c4c240c7812a144431c80c71205115e0a985110c72088444e889907e6225a1e6c329006a141c12e889311fa1b3c04a835512da18d401381ad12a6067c64d435589222a42194c50704ba0d1c0348095006a0d1c1aa866906ca0ca4555848d10310d9624d850704ba1a421aac03510220d1e04a850704ba0d1a026c719153a0b3c31a40358a0e097401a835506ca141c034809509da142c321857b0c7216dc22b83cd012a13b428586390b6e141c03484570c8615ec026850700d2126434888010c2e1fe222bc7df16321f8a1e6c04d0e8d0d96283825d06aa025441987e50e9a012c5d5433382da0d92034ca7b02ca0ccc2ab8235027201a21dfc2cf1c290d5601a84990a0e097404a80be80d337dc1cb80690bd50d1e58f8b28844337e405a862d0e3102fe58f8df4806b00d4283825d012a0a1c2f68cbc806b13b404a848d017e00d46b68d19023a0f34110817102b2) (q (ReplayFast.packedGroup 6 0x1bc54c82d280df01dc1bb8d43043a12cc1fa81a902e601ba06bc00301ae0b4c1b8860281c7056449a40d78462000c14e82a304b6095400381a1034a087425a853109660e5c0718d2907b6142418d81a9127201dc03780f9021a0404183830108ae2d6a037c53b00dd02865178983144a13d40b680d680db11fc5b18b6717122e5c75e8bb0800702841198007153201b414f8003045214ac26889b500d508a6001860d00d9039e5df8ad5161e0fca001c06d053e29f403681351a56122c2028407014208cc0038a9905a6150414f815704b6095416d84af063e37fc0a180e700ee051400180f902020c0404a830708fa10f452d410185a608a43e381010fb61f743e88ddb0ce908a602583a3074e108452540f982e203e404a8100800704e4001809508fa21d2001ccb7186632b467080031849086650183a5141d048651689811462129c4d7406d855202840908165000e08bc0b3806d05d60ef40b080f5093238da0f1c87908ee1fd2090c0a10552078c0ae812083c7028415481431b1905ce59f83a7022504e60ef87ef0fd61fcc24387ec824307f429b4113874621a207cc8e107461dd207ac41301e9035e18980d681eb171417480288143028407a823b09b2390a07ac255039a395415440a181420e5c12d825501ea101c25d81ad05a60a3c284808903be00c404a87f481eb095407a823b045205cc6c682a881eb0284169825b04aa03d410a828103d60c0403b40f581420e5c12d8255051e03e472a82a901ea01dc0d681130242043400583070d6904363bf810c824330040f1411385a6077c090811300632eec6338cb300623292090cbb9196231940188ca282270c1c04a86b5111d04364a283a30f0504063bf83a1074e0f1c136879481430f8400381a515320ea412a834b04b6043409085cf04be05fc26480f901122b1c49c81ad0141024626b84d90996105411d82ef05cd011e04880468143002c4478213054900e624c84368067044c08082d2800f001c05080330072096c09c84990a2e13246fa41398142001c019803905a6044c12d80b51bf208dc6e784d505b500e600383b1016a0f9409b80fb02a63ad401c8dcf16522a8474e403982a602d47368039026e173c2a9807082270f9416940df816a0b4a019c0a1000e00cc0a980df020302d43288a1106e9037e003815305a602860508033000e037c12d85811bd1037e00383b1153a02d443f81371cda12fc08080708143001c1fb800700661ee40a98255014208cc372833105020b6c14181128143095400380330f72054c43f8331050214c403b8bbf014208ec26d84cf09b2180c17884af0b4e38aa050c2551d4101be0ef834e80670f8c003c033000e028409c836b00de12643698af11a4a1164035406f800e028409c836b01be01bc3238dcf1d06087424d82db1512075a09cc0a101be00fc0198233000e08f41ba84d306861b4c16b40df806609540038acb018502860198255000e028411983e106f20d1406140a180660ef412d8255000e037c050839307c219dc26684d309ae0d0c2988077072612bc176846104be0fca050c00700660ef406f825b04aa01dc003823d0e5604e405081a10b1504e6003823d0e5609941b1851f080e0ff430182a90646046c31140a1800e00cc12d8265077a037c11e872b016e01b412a8dff043214c405084af05da101c30182a90272361412f82c2827311940a582c3012a0dfc09c847d14b6263452684f714a50b0e00584c110150a961dc83c6814300cc11e800704b609946ff872b016e01b41de80df04aa009c0d680a104be101c1fe858105e20f3400588850ba90286565872b043202dc1b1823104aa0ef406f825b16363a0416184e505ba07242038581055202241388139012a028428542658066001c11e8255077a037c12d83730686044a11ec3e1000d060e01f82d68273060c46d40df8272037a10ccaff053a01aa0c1c39b11f104e624c8417086d037e24c843709b2105418b823a814318fc31b85551a9217bc18480a101be0b2446a838111a5037e1c188e2814322741648896806700cc749823d000e29ac11a80df02720dbc132807709aa02dc11383210566133c26d80a10b3e060c10c825f19a1037e0038033046a136c33b84a9000e00cc11a84db0b0219da050cb7d18f60a92019c013006629ac00380a1007e0ca46e740a1806611cc00383e1073a19dc26684d309ae0d0c28c86d30bf201dc27f82190c0615a2019c00707c2004c74a80b10066373c36982cf014207aa019c013000e0e7433b84cd09a600cc06f439d8b0212a21aacded1ae50ca60b082cf0641086610c839c864338541aa40138026177a171cb15065107ee0fd8441088a33320fdcc7d087e3202003c439000e0b8c1d883310502183400382e31d2601dc1698439000e3a4c1cb82e3097607ec1d88331050217ac2578d2a83f706b419883b10daa05fc0bd8d990956021403b81fb096e0ffc245807305a630045df82ad0642084c0f183b9111e220c2b0888883c7078c23e8095129912ee2d081af1d0503e62c580f905b510e600384bb1d260e5c28485530872141400382e31d26181221cc007093210e472184d9082a39d411d460586620ec403b84b305a617ae5df82f10c5e185a29dce6508fa02544e58a5b129a1f6c0cf804b172d142636a80ad0551027601e809c85b3) (ReplayFast.packedGroup 6 0x18446318b46819b0fa406640ed834a053456e40d1828a03b407f80d1000a000c1e388bd0c8615ec31b8d0f09ce0d4441a868910be1a1c41187510e7609e414b8e47058a1994093812903ca0694251854f10ae0f641e44145891a034442f40ed81a203fc42f87e909ce34bc11288550ffe02fc11d885906821d42068c0ff01da000c1328225000a22f431c860b01a2114456881be81a3001445e86430af619042b386390c16124c0a2825b072608ac16282c910a220cc3f3874f1c8e1a5457d819101520342076c0ff0006124c00281f709ce03b20fbc00504ca0f5c23c8171104a22f4321857b072202fc0fb4265892600141e3425b952a00143ea800510ee22f42808639084e0d7a115c2c91041084e1648a14821b16bc08641f790020f5c3ff41038836040a0f4c1650cdd068e0d18a34819b0cf406641e3893612da0c2caa90d0a1022076c4df0a1a03b42c4415595ce06145bd414585f61ce45d282b50631040e1158154818f101c61a407b814229fc16f8366807300e453d80910a0e031c112803914f6136403d81030006078a063c0390476057c0d0854c8123390c26c8415082e129201cc153007101a64438e428073365c07f8e930072141c73d8df6807303fc1128069047602dc0588039034a0a6a034c0ff1d26089428380690a02104c0f48d2504ca0a12034c0ff1d2604741678095117a190c2bd814501220e4c03483c7018e0c6439c4069856e01a41d382950f620e443c04091828a025445e86430af603fc749811d059e141c04883c7018e0c646fb4091828a025407f8e9305a20b14112809100d207dc1098acb110d084e2948add1a4a09920fbc2b7117a190c2bd863f0aaa07dc1c8830d00960a543c04145812a22f431b8d0f01fe3a4c08e82cf028a11d41e341458fe21fcc27484a111d60c741f385870289031e06381451b16084a0fbc1f7092e248c492877904b624720fbc9e513c6274c12d87a4828b05140fb429b910e0a3604080c0850b0f2c6fb426580d60d5c57f425b85be0c2a034c65b18b201a212ac3db064503fe001803481eb082c647403781fe00dc07a423d8b56051a027c0630022017c027422995561d6c2488746809f002c044804e830b2b9c5c381851739089e51f8a530626296a0e0c26f0382371c6c54147828e107210dc1dd1b25086622385ad1a79074e65f81d28403061412141f190e20f54430402b82b200aa0f4ca810826040c1af41e384ba0a6a021c043046a057419041cf816e28ea0b4c1691085073658d8e80838713842e140f981f2296a0ddc2df071105ce1f0840706f505a6135883081db152c5a0863b01d9056e0f481e719050536205888a828b09e4063413d8926117209cc40d09c213cc223845d0cae16b42e485791d0a1c94220802a826f112c09e40338066203209ac36f020104ae6158bad019230da067cbb31872032461640a7819e029a08dc11b0b6904863538238823f211c4b7884c8237046c5d682ff19ad046e18282f7175d04363db899b0f79041e54b8ca0820313b416c4013820e0404009410799ae2eb417e8cd882070b441df410186060bd45d740f99396067c4a640f580e203fa06bcc9d18c206ec60f40cf84da09bc4d040ab8f6609ac3d040a7923609ac49340a182b609fc63a899681372e6c13c827b12ad024638786c90d89015602a86cc806709bc421403199b22ec41828ce0805713845a14017868e1d32009cbb105f23372003c0cf1869000e0018007002e3a4c095813707c637a44768285002614ac0e78e48802700ac6f440078006004c04880030062001c53680328123000c00980030062135411a823706aa07c40e680908063000c00380171d2600c4281822502ca0d4c2ce81a48063000c00b80071d26140c112812b06a60cfc0d28add028e10b40b44017800600c41558135002d00c60018a6b00610246153811f0d8d00ce26a8235028a014c0f5800510f620340cf88308063087408f8d42802f07342e3400380060ef428f8dff00d60a740dc85e11c11000e00b800300570f8c30140178006054c001801705a6001c1d48032802f096c0018017000e00ac58e8e2b026e0ef412a828f165212bc0a68d8502360a3410080910062097c0838e5b0c5e07bc11d40918466166473640318112077c018402b867e2bca00bc007000604dc1f18e2b08120fc46fa813716520534720801700e2026a001c003053a29f4015408f842a0bdc0f5406f99fe1204656406d94c6059426c8a7480930dbc73d402b800600ac2008602805701240158003053a0a8c1de825b04aa001c1be86030a5e01bc11782331c7a059c0b08165085a03d469184b315320f6c1fd81c31a8606a4319810300da179c04785f504320adc3f38121014e0282047c5f5015501b60b9806d19ee023c04a81e2811f01046198cad1882338467f81e9011e0cb2037c43315f20242024c007077a09540158049045e05840b380f50da62bbc1fd841505de3152024c4351b360242015c00300de00ac10e8dce8057095412d807700de000c119800706ee095471e8157053a0a8c1de825b051e039c6a1821d0436180c259810302860a0c1ed8d3305de0c6c2318659163618cc0158049012a05cc036813900961d72024c17300da04e46198c41185e012c02480970ae901be001829d05460ef412d8255000e035c11d82270a12)))) (q (q (ReplayFast.packedGroup 6 0x3d432e863f0c6e0fa42ad8d0f030e063c13c80bf13b1063e4d780e507d20f9c1228d030762395c59a89a8830f000c4ee82791359060607284f104be026c28686390c16060451388cb145a34bc5698931093607ac349821283030394278800304be026c28686390c1639c425088cd14522d2c499818104f226ba0c0c5a307d203de05f8a2281cb03dc50e8181118a03dc50e8003031e09c41438187143611c40728665015e2882093c4a1091a049a0c7c9a7118a03dc50e8187143611c4072800313ae09e465e418782a62122072c0f70906000c4eb800b04ae2884002850d0c6e343c50e818701ca23aa0c3c0f7143a06062508a1e8273095c005412b84fe084208fc27f037903de09c812b143603dc24f8a1f02fa28842738095023e199428681570c72361c676819d0b4203944eb4139925a04ac50d88c502b204e4510817d89f2045e6b38116827304ac08f8a1a825704ac2808003118a275c4b9892d0416359c51080050072055c0cc816b02fa2b32095c97312f203dc2798a1f093e24b44d3805104fe1b8208fca1f081e1234087c09515f903de07b811f000600d451040f7943e0894280800313ae23146b38a21012a22f427386390c86182c2bd812b143634bc57d892d02ae126c11d810f01ed04ae280800313ae231420989730072118c496815702d635da08fc4f9022f002c28b410f934e39446728e4681ef1bfc23181ef1091039613c89a681af2784061c279136102e62d483c6815b126416040a1917e09e4458409b945e1284518407d8006097203dc26f1a95012604d82f7060a2daa01fc19f0b4a2584676401f888e064c2e9401389c6349a006c28700d5002e001825d002613e400584d1050e01ac1568c4908ce080c5c58ad88017000c12e8013001a002c00f84f9007e145200fc00b00060974009800d0092104c397801e809308bc27c81870c420d6a00fc00d045e000c12e801309f21c9c006822f0006097400984f90c42004c001825d09f2002c03d800d045e0d6c26e84190006012400f80bf02860c7407240498006012200fc28702220d641e78a7f1066007c08f4049850e01f2006c19b0019007e09284030d4616fa007c20b0381003611d800b8006097400982310466002c27c800d001e37d431084af1891003e26b81ef0106003a006c003001a07bc050804e801b13742b185f8801708cc009800304ba002c00f8015003a020c05c817b055e0db412c804e801708cc118800304ba004c27c807b0092002c56580b70399002e006800a813730ec17f8b68801b13b41cb81350726000c58e849b05da12bc23280ad023600342f6809b07be0b2c2af8116809308cc0248d9a801704d41cb8003050e29fc2008b1d0c06068424d820d035a002c549828480f7000c12e82af0027000c009828700d60c3c078807b05c1028607b8cea807f2ca414d40138026035c11983e3165218cc10d401381ae08cc11780c3000609740098513014200fc51e40a1875e36fc00180a1021d047e08f874e821f000c2038287021e044453f817f036e04e408fc11f025505fe20082da8027035c061801305a617946e7401381ae08cc35c80030186004c53f828702fe0e643a7417f823e3362083c3af0ca1035e06b800304ba0ebc2ae40d78186035c17882d300060286143811b06ce026c05085ed05be0b2c2378ce680270bc400940d781ae3a8411d8003099e097416d84010a29035e06b80c305a6000c083872f04b9041e06b80c301be035c061810106e2173c0bf829d0fcd035e06b819b0475035e001825d052e144c1c980c3015208340d4887f016606dc6fa80d7118622cc46288c104de0f5c21540d78006035c0a58b49030201c453f800b0d6a2a4c0cb8c8e81af000c04481d114fe0a1c0d580d7020e1b7c0c78423188d06a61068d3f00e61f9c0fa817f0006022453f82870352047c06b429d8c06022214bcea100060a5c12e413994fe1ef43c487bf0f461dec09c87908537101c2cc863c850b1ad406b8423189d030e14282a11a72030a14bc23b099e1452142c285051b126458e407d80fa046a142c00314ca0972009c28700fa004a07ac0050cc9015667580630d7e1bdc37486cd00aa09e407a41bb80420bcc008806500c61d0c39e872303761c1a02ac0550e85096e28085168163059430c40a589fa08946ad80a502c21862057c22509fa02160578d5b0162021430c41e78282079c1974239900a0fa440141e5936612120e7c0b1039d057628081e4829b13f46af814c815f08940578d5b014a057430c40af844a02bc12d8239028602167178d65010a0302057c2250c32356c05980af027638ba132c2791149096e0fa80a5814a38b40f240a584a60294457422b8ed20b343b5421786720e542e54213883e1aa4166821283ef1d945a587ae83cb026471741db80c6017c0eb414d803a0a320a2c085095900ae24a802a824f1ac42dd860881a300e4068885b024e000c01c80d10b05049e01c80d1024e02540a28217117a190c2bd80bf0fde201c1c8882a828b03fc00283c701a200e42478872824f000c01c883d01a3000c06885f301a2000c08880d10006049c31280ff000a13ac73c86390c162b44300412781a203fc0028003024e09ac30084e704561cea094c1a103b5049e07f85030c3200e409383a908a9049e07f80d10a4e1494002800301c2) (q (ReplayFast.packedGroup 6 0x147c6bf8e7e80f300fc24f80cb0cda03a407a849900f103a6001877b015e05643d18791001f12440074079896e128400187bf043e394c27c8413030100fe3a7803f00061e8c3c88279093615c43dd8b2900f203c41028e0d0c9a37fc2c9403f800602bc00a80e90ef603d43d1820b007e1e42065c74f0f86025433680af117a18e40a9860b01ea2b4c70282c50ef6032c08640af815e00543b7876909261dd427387450ee60254207810f0e76055c162887f045502be3a280150ede0f8c08384f909f617dc3b8876d015e1d8a083c1670a2d02be24d875f0ee6107c21d837d0116041c3b0408b84ae02ba024c0490115047e20d8348813302640c2410784da047a026c0030fce0514452804d07de023c1438052809b000c459826b002a03d4460804d02ae230c2a188cc811f0edc22d800b0441014e28f80531ccd013600a87e7028a0b9444a8003116603d402688c10926041c466808f0ae2126c440826f08ba15e458c88a4811f005407a88c1092623340a2800311660b94047816f156a047446541078fce05141eb8107118501363f3814509c2138c07a88c302aa01320b3c2570ab2002a0b1c22d02ab095c098800a828b1f9c46688cf012a000c01a814502ae045c31c860b15f6054c07a4145919a233c04a803901ea139c39d82c510fe077a091c01501e9045e00288bc81eb26ac00188c913b609e408b8a2b00ee139c002850d01ea190c24f857b1c8e362c10481e3125d045e08b811d8ab205f208bc00313b609e408b8d6712fa126c13588c9144e34f430785490412198c6bc88ea822f000c4ed88c9125e0e442e485b7022e359c4be4117963228a2089c3850b99033e12580ce81ef362c1378b4f0b9103a63de81590ef502e612b84fd044a01fc21285da81472d6c17b8b5c811730fc61e82f916d9020620781c2802b12644a4801480e71284199865f0971011e27784a102cd00b607485e3167d005e0018df6802b00540aa8017005a0f841d78408805b005c6b38499008e00b403982d500a6005c2ac8139051a1472023c0170ab2045a016c0170ab2126408b8430802f055424c800302a6011c01c809501ee0c9c0f58081005a30745fe8b61046614c4146800107a2309406487cf002e0a541e3402d808e00e424c809503d6000c0a980f7010200540aa802d046614c41e8808b051a04740c786728117025400b8b3f045100b60018095175630d46698109023a00b404a80b901160e9c025817108ea2a32045c0950f8e2cfc04581a70eb502060f582a0808f054c001801502aa126404083e108120ea4023825d050e027c36c8cba8103000c051808101d31d740898852810335ec01981f110a621c44308a3710d101ce7278432802b00541fc80811bfe048c035815500e63a740c8408180e6126425b89730289005600a808100e7054c0398dff0932058c694408187ea1e640a9849907f603a200aca7b1bfe02042ac800302a6126467580150e6612da00ac05f0042005456681630d3a0b540bb8034810302041fc419187f62bac72940b9837e02e2074c0e908920b1a007c19f001d063e1f083d11c421dfa0aac49905821264695815506ba39bc25b41178996045a0b3c411091e07942274155893225241cf40b78fea059c0aa40a583f61922034c09111ce0b7c4674047814a3a4c172804714f6063a023c0a5008e2b2c05b806882cf21ac16f885282c3394c4e640a582c2095c12d80a482c30594001818f02a605941938191046605840b38d090afa05840b38d09032208cc1678b3d06d61b4c18e816283231264348418f866e015207ac27901e9047e20884a10922067c111811e830f061c0c78bd1032231b20c7c19703262dfa0c3ccb91742065462e418183f23b2a0bdc6d305a505ae2c28b4a822b134408a40cb87ca02d425f4091939e1cf447b816b02ae21e4065894f02b2024452c416b819623dc00189ff129e0e4410585c90afe169452e411582ca390a065c0cb0006381a065c49b019616cc08a887881470594051411582a62ca412f8b2c819712dc05f849b10f20f8c074873d0f32048c06540e99cc214c2065c73d0f32000c4ff89cf04f2126c72681151292295c43c83e31bea03f42a881cb1bb2163c065400f84f2003a047c27b1129014e02980e900360094013830f1832023c17040e9830e01aa029c07f03d6009c0bd820f00a622940b5818080a7009c0f5817b041e147c26884c9031e367418880dd062a03c40298a3905c229fc1308467088a0874074819f1261063e0f5851f0a5600940108027096e06e40d7818d00a6225446688c7033e09fc44080f103ae39042f88dd90b2505ee29586d50aee05ea0b5c4d1099205ac0c6858d08ce155c0dc418780060a1a0c0c955114a05b44d6413f80062592093c3af034503de0b28038818704fc24f80c3145e061c07a40c3800604fc24f80f7018622cc467826501e903de00189db145603d413c89aa818704fc24f80e509e2097c20681810186197468d83e9089a123407b40c38006278451880c3024d060609f814502ae06041018ae0830312cc044413f81ca13c40c0813f04be060400180e509e2143407a865d033218fc31b855b1a1e061c0c7827913b622cc4ef8d2f123904fe12f8a2f145628c44d88cd5119e000c4f0827904d6338c09385b1049204fa0ccc25f0302000c07284f10a1a) (ReplayFast.packedGroup 6 0xdac16d818301a23ad404880c11ca602da010c5ab062e07b200dc5ab000625cc6aa8df680330064010801b0176191a010c0190c8e0e2c00c802105660bbc209822509ae13440e48b3b0006008c6ac841309a2135c01e8dcb004f151c012cceb009d008e6ac84d1044a000c16c87271bed008600c82b30042106c17740218046006e1598b3b044a191c1c680d909b9006600c8027004a089401082bd00360aec016806b036a0afc2ca82f0805b006415f82bd003600940108027044a092c03f8595036a0bc2014c01504bd00660238b3b044a0bb4177806100ca00b41c58031010605e41c680bb0a42114c014820700320542018c04705da000c032802d0062095c02e8087002201bc02a83a1074e0694338405d817a0bb2018c49b03b61592016c003096a019402382ef05da018412b84b3159a0e3c1c586931bea00b4018805d1c210196125804680c3092c718405d800a17f423e80a0808f2cec17782ed00fe011c0018337017608941c6805d08be08d202ec0030789011e112804704a5016e38f807880b321d4015880c80af18cc72b82470a51011e1c681c8801b00540e940098012000c3d9800d0eb9002600187b3015e01143c183910af602ac3e48497006a00243e8403589c6176200fc26f00550026004875c801b0a3c0f487db00121f443e482cd07ae124c27180af0fba011405586270a8609e400f400982a61f6c05a80af0f92124c01f8003059211f46fb8157001a34c43ec80bf0011003600180aa80131e0c3ee80af02b2000c3d9800f0089000602b8001001a0a3c01a800900b2016c0068001051e011c01a405780020034147803500ae016402d8047822e18e42db804680af0004006828f006a015c30f863b022d015e000800d051e00d402b81c500b2016c02e811700c218e202ec001001a0a3c01a84131b32175c000809500ba016c6d580ad195501862db82690db9015e02e805b0911003600180150dda000401a86f30013045c32986548003000c0008683001a19f402b805b0cf2082c004867f04f6018429180f68013359c00440618002000c341800d0cfa018434584e30cf2082c1378d4d09221a5a030c00300021a0c33c800d0cfa082c004805b075e356433f84c50d0100360068009017e0004347806500b2017432583c30d161a341f08060801b17fc2bc800c80c7138409e404784d21b8a006c0010006016402d868104d21a0a004c69b0003000400485970a7a005439a86550e81002600080090d96000c37a8057002a1cd40e386bc8013000437387110006000437a80091c0609ac0238721001a1c6c27183d70886124c0314047800200242dc85e9008e1c6c69d8704808f000400485bd0ad6011c0d9872c808f0004001805900ba192c38d800d07861c82004c0030dea016402d826880030f8c000800905b500be6ff831d069a0952004c46b1c66147c74581fd1cc1000602e805700b600042358e231d110006001808500020eb409c827d046d00066fa848b0346034c0178001055e039c038801b05dd00066fa80850916068c0698015005e015c02d80010012058408382af01ce028c0e282dd0d561acc35d846f008d00be05482d2801301d4004805700b62d5c606802f1811021604280b507c605ea054c42f0ab204e41444085816a02a46fa848b07c6021407980d301d6028c301810681d702bc34f86ab0d5a1a9413783d7074603aa051c10b0146012c335820b0ccd028e02b80a316c1042e02e805700b6315c6058b5f070e062c602410780ba015c6098c1716b20be462b8c1481a7015c02d86eb0d86013437e86f904de082c0698012810b016402b805b010a2fcc3278bf716a60e1c62b816117e22fe45fa82f903160132042c0b300e10196608846a80c7005439a4043808613242668d670122001429a86930bca0f846e788f10916131c6628c1d078e0c9442e4043844a021200ec01d004a010c0a1400d802a2a640d28d5d007a00342f2406195d609da01ec065007a018c03082250a060cfc082823d0349041612f81ea80cb0f841128105007a0cfc001810706f2073c1198a81066e0192083c105007a0cfc0318d4f044a1c0416b4105807a01fc1198a98807b089401e823a81bb03740dc403d80c6089428180bb034a00f451e80d98a3e349404bc07f1b1a01aa031c22514c6089408a8add093a05940ec813280c30eac281851480bf004402f806300c2041456186c080cb0044032806300c204141458cce80571034238802a80f3052c5a481d480e709ac2e8406f99a208fc030806300ca30cc656824d049632246708e0b0282042c0398c2f012e04bc06c806f0ada2a7c399843b02e901ce6688063195a0934125815b00c2382c02f8c25047e08cc6448c6b1cca1644386404580f20114001878f015e1e7c0868d590f0a01cc083410d80061e3c086804509d6184c3cf852700f20ebc1d68795007e1e5c09c821700fe1c743cd410d807e01e402280150f361e4c164879f0c4e0f5c3ca81270e95041e157879c80f301e4057847d007d01160228079802a1e6a022c74b0f4201e43c987a1117a18e430584e70f3e2bec766873b02ae01143ca40e984d60862065c16b1b1500fe01f87c080f311ec057403f819600fc03c849b09421efc15780e909a22c72074c03f093e01e424d80cb09421efc74182af156213e46248463163a))) (q (q (ReplayFast.packedGroup 6 0x4c000804b013e0a1c5d14013803a005c55880130032213a00ec167002d004e0008003002600746fa40198006007c00080190c2a005407a804d08e2008c19988128047007c4284019803e044400a80f509c2006429c8446803f000400980170ae200944bd801f07ce0fa40728df51be6398200fc0130ae200944bd801f0942005407a840d0052149427780270c39007e21d801f009a004c02d8023130100a601289810942006400980150ae203d44bd8275004f0c4c4ba4025802610ec00f805b009a008e0b6820f1be9007e00a804d003203d4011801f000223fc27081b701d2243a011c003002a03d448e8019009a2574015401987a200640118003000223fc53f82870291008e11f83d10026000c298801d94fe006e14380f080330064026801501ea006c06580010b35006e000813e803301340918b4b0ade18246a4812b00062642009c0130a5614bc16d4013809a006c07a800312ba005c009891d13a6277c4c88d6702b200640cf896508522b045da4013809a006c07a800312ba122c01189291266243c13c802512560f5c00982cd0a86007429f819315a5009600b8d670a56023c3fe40238a56005c026820b004626bc5068d6704f2007442883d7011e285a011c04d003603d40ac852b002e000c4ae8d670042268c2a18821011e2692010c159001d007600d80f509c2000c4ae848b1a42117448e89df0ae6264200dc52f0a561b4a00cc00313be103c20f852f002e0b140708277075e03941578ba51ce203344ec40178002005403b4011802200544f7801713e222dc2388019093615644f580bf011627b44b38e8d07d205b475b8c8a8033005449089ef002e27c445b8b4b0c12352400089670256265200bc11d002327d4002c0ff000300046b3801710a60064008800503d61794000816501ea005c01f884708da2112002c001002e359c00288528033005400b8d670022055c00080f5036e0064000810f081e214200cc0030036013200bcd670022055c000804d0006054c07a801700422ca41f181b70032007401185690466086c087840b00ad008e00c8001009a00446b38153002e00846fa8b29050612c418e86311b12030a00cc001009a00446b38153002e00840118df51652050c0db83e301ea055c001802515ca009c6758e53096200a445e8e45003100a628081ff1ac20772013c3e30ad208cc01b4025809a000c594801a8047359c0a98017000a0004026802101ea000c594801c80431324268851f03d604141078467031a28e406e40179ace00040018021002e01fa010c15300220894594813b0166093411b40118022008459482e500020344429402185ca1864000804d0006062400bc1eb1afe03c400280d6802300840018001009a089411d80891ca622bc012818905ca06ac0088d9902062cc407a88bb01a20072008c001009a08940c4808905ca000c303812d0136001401c88bd01ea06dc31c860b01da004400b4021849a186200ec0e3003727845188935001e26c200cc001009a000c4d689dd072224c200bcab908d224c2008c2131696128449940018032004400d8257003a008400b823307fa2c742038401096a008c0148015095e126c02485d5005a04242ee8335004e00040ef802f034a02d45e080d100d100060008cb318ce339c09b8c84805f01040ef82f906c602d44788cb518d2321c61181e1011900b60448187004f0924299811a8047008400e801b163a00640114017803a008458e8019002e006c011c4af004d005e00a8017005e0a0c01080110036095c00e802d004608941c28146805f00740bf8020805b008400e801502fe000c01083930036095c014802f0a2218e4305801107621a541f0801d003205cc1fe8b1d0092175425a8031019e046407d8239005a0a4c3f2883d169620fa018c0030022006400d825700420e4c014802f0a22190c2bd86390c160114018811b007609e43bc403b815e000c1c881f70f5900c6125801a805f0044010801b04ae0ec41f0802f097e1ccc0dd402f8036095c008802107621a5404883e106f20d141a18017000600dc05381f10fea1a7468f8058804713342818022805b309c0648b9e804f093423240238afa0ec200bc01b04ae005a010c0110032039a00ec0110032090410a801d05ea0a0200ec52d0a3e134c00d825700220ff4148801d07620de411980b501a21b6200ec0bd0176358c017809680370054008801905c6356c00d80b5003a19841d8401d8c32356c01d801100320b8c03f8b290a06044a00dc6191ab6004400c82e300fe100458e803b044a005425782db07ba04ec05281a502ba010a008c0190006008c280801100360934287401b88261404112807f0de2356c11285ab01620da404e8635066e33ac02f40118046140400c8225023e006c03f85ab0062004411a802102420074393401b804600641268a5f05721344016811f0a02089400181830036009c169403199962eac17e8cd1065608da016c501044a095c05c851b00fe05341b0836509b9008e0118d67002a097c06f81eb002a089409a810106e2026436885cf0a060082011c0151ace089412f81eb1ab6093c2d580231a8208ea011cd5b049a093c6b3825f03d600641128023007a0cfc6e5823a8047097c0f585ab1cae008c35b83e503ba0b5a011c00300460f8475d83ba8047097c0f585ab0006) (ReplayFast.packedGroup 5 0x5e02d804702a6001403884e1009a005c022801b07aa0192026c047008a013c001805904de03bc0268a6100a9013e02b804f00fd015e027804700ae138c04180450037000c02c826f088e17241c8801a8107015c1eb8064809f013c039c0bf002d013e027807300ff0054038407380060164027804704de015c1e984e3088e172400d83910089013e022805707a6138c027805580020152027c1b100060164027800d001f088c279827904d6111c2218df11c7e01cc2d68e0307da0fac049824303ce341a002c005001d00660028018801b00140064009800a002203ec00503e101e60028168806700140194077800a029a03ac0050c8901c6002862a80df001404f406b800a1a62034c0051341019e002893c80cb00145204063800a27a2030c0050fe9017e002886080bb0014406405b800a21ea02cc0051401015e0028a4a80ab00144c7404f800a1cfa026c005149d012e0028944809300144934047800a2542022c00513a1010e00289b88083001448d403f800a258a01ec005138100ee002890a807300144214037800a20c2018c005116100be00288da805b0014447402b800a22fa014c0051141009e002881c803f0014470401d800a21a200dc00511f1003e00d8875051e003c4e5401b800627f2007c5fd13fa23d41358a5b0036005c158894d0c5628fc1058d8b001e26ec2bd8157131a00d411286b71491006e1f189fd0766006c06a801f044e007200fca5b11ea253407c862b0416362c00789bb01ee17240ab898d00ce16dc11280fd04c61adc09284bd14920f4c14c401b8766296c4fe826b003628fc006822707aa0f0200dc0f913fa09e4000828701e22ca443a4017802a005c001801b13ee00b44b580130f56007c00882cb07460b4c4cc828704fe33641d68028803f00b400b801f004e02d4047813909aa08da014c01b00061eac0098017003e04e445c871900962bb40084027802e0edc00f401b805200540168027051e007c4c4827b0036009c52888e9005a262414789470bf6082c30789c2804f00ac013802d12b500ae00b8d67004e00ac44d890502b2003c4c5402b802e359c015402d9ace005a015c279051e007c00dc01b165100a608e8016804f007c00b823f07c61564062402588fa004a00bc005002d002e000800a802f00040018016803f00140008003003e005e477807d002d008e270849300c6348453c8d310a92130c100401f802a21b40b187ed0046004c00f80250f8e1f340f987d6804b058c3f68023002621941d18b41003e09cc24988588047004c00a847d10d9007e06d80031075007605f849b1bea37fc1284019813e0a1c2a240178012)) (q (ReplayFast.packedGroup 4 0x14001800b00020a1c02985e4800b0014001803904f200da002c05d000600e40388047000a138403d80608017000c00680370036002a006c00100160044009801700f20ed400680050362007419d8027008e088c279803900d63474207800e802f0064005401380e6002a008c49b0025002e0058039002a0ed40058033008e007c00684470b9201741c880368017005400f800500220ed4002800d001608fc03784f300ee007c012844708ba16b42e48579002e362c690806700820b34742818d0045005e034804900a2005a005c00b02a60ed2005c077003e00540028011004a002a008c04b007a00840084025803e0f5c00a806700c6010c00280218042005a005c00b000200fa005c00d088e172400580010075002e006801f0722018c0128159059a002a012c0150009007e006802b003e00b4017826f006a15e40188025000200a2012cb19002d004e0af816503d204a403640078752001a005c081002d001e0988015000a001c0128d5100c1001e0988001034a000c12e80068013002c1104007845a00245d5804d19a2004c0038ccb07fe191c000814e809b2eac063822d06de00240648c2880270bf4009404780c201f428f80750bca017400a800500be149c01b80131bba18241338001004d005e02d8017008b000c00dc0010031) (ReplayFast.packedGroup 0 0x40b380028003000c0008a6d0b81000e00a80030016001c00480450007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24784 : (runProg 6 (evenMask 217) (s24784,get4 s24784 0) p24784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h75 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4927 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1172 71),(R Z5648 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6955,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3743⟩,⟨⟨(R u71 Z324 71),(R (R Z5061 u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1574,(R Z6020 u68 68),Z1574,Z1574⟩,⟨Z2735,(R Z7596 u28 28),Z2735,Z2735⟩,(R (R Z4067 u14 14) u93 93)⟩,⟨⟨(R Z704 u94 94),(R Z5211 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1832,Z6484,Z1832,Z1832⟩,⟨(R u121 Z3059 121),(R Z7849 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4495 u100 100)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5450 u100 100) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2212 u11 11),(R Z6807 u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3500,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4967 u14 14) u93 93) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5678 u100 100),Z1235,Z1235⟩,⟨Z2572,(R Z7007 u116 116),Z2572,Z2572⟩,Z3806⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5100 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1640,Z6168,Z1640,Z1640⟩,⟨(R u63 Z2836 63),(R Z7658 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5237,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6568 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u62 Z3190 62),Z4615⟩,⟨⟨Z1044,(R Z5519 u93 93),Z1044,Z1044⟩,⟨Z2256,(R Z6838 u68 68),Z2256,Z2256⟩,Z3545,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4987 u14 14) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,(R (R Z5748 u102 102) u117 117),Z1352,Z1352⟩,⟨Z2620,(R Z7484 u116 116),Z2620,Z2620⟩,Z3863⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u65 Z1704 65),Z6304,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2945 57),(R Z7742 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5272,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2115 121),Z6660,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3324,(R Z4715 u117 117)⟩,⟨⟨Z1098,(R Z5549 u93 93),Z1098,Z1098⟩,⟨(R Z2320 u61 61),(R (R Z6867 u68 68) u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3608,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5010 u14 14) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,Z5930,Z1461,Z1461⟩,⟨(R Z2660 u116 116),Z7531,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3885⟩,⟨⟨Z629,(R Z5155 u84 84),Z629,Z629⟩,⟨Z1787,Z6404,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7792 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u90 Z899 90),(R (R Z5427 u93 93) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2164,(R (R Z6729 u68 68) u116 116),Z2164,Z2164⟩,Z3386,(R (R Z4753 u76 76) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6892,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3672,(R (R Z4906 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4932 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R (R Z5657 u100 100) u102 102),Z1182,Z1182⟩,⟨(R (R u112 Z2503 112) u128 128),Z6974,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3775⟩,⟨⟨(R u7 Z335 7),(R Z5067 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6040,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2745 u61 61),(R Z7628 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4079 u14 14) u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z5218 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1839 u40 40),Z6500,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3079,(R Z4516 u102 102)⟩,⟨⟨Z974,Z5482,Z974,Z974⟩,⟨(R u75 Z2222 75),(R Z6814 u68 68),(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3512,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4971 u14 14) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5694 u100 100) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2585,(R (R Z7135 u28 28) u116 116),Z2585,Z2585⟩,Z3825⟩,⟨⟨Z440,(R (R Z5107 u84 84) u93 93),Z440,Z440⟩,⟨(R (R Z1656 u94 94) u128 128),Z6248,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2848 u56 56),Z7672,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z775,(R (R Z5247 u100 100) u102 102),Z775,Z775⟩,⟨(R Z1950 u40 40),Z6588,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4632⟩,⟨⟨(R Z1072 u117 117),(R (R Z5524 u93 93) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u112 Z2269 112),(R (R Z6844 u28 28) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3550,(R Z4829 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4993 u14 14) u100 100),Z160,Z160⟩,⟨Z1372,Z5777,Z1372,Z1372⟩,⟨Z2631,Z7494,Z2631,Z2631⟩,Z3873⟩,⟨⟨Z557,(R (R Z5132 u84 84) u100 100),Z557,Z557⟩,⟨Z1724,Z6320,Z1724,Z1724⟩,⟨(R u121 Z2954 121),(R Z7750 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2123 121),(R Z6696 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339,(R (R Z4736 u14 14) u76 76)⟩,⟨⟨Z1103,(R (R Z5573 u93 93) u117 117),Z1103,Z1103⟩,⟨Z2342,(R Z6878 u68 68),Z2342,Z2342⟩,Z3615,(R (R Z4857 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5019 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1471 u61 61),(R Z5968 u68 68),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2664 u116 116),(R Z7550 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R Z649 u93 93),(R Z5166 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1791,Z6424,Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R Z7806 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4416 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5434,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,(R Z6785 u68 68),Z2171,Z2171⟩,Z3439,(R (R (R Z4757 u76 76) u84 84) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z5606 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u63 Z2413 63),Z6897,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3710,(R (R (R Z4910 u14 14) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4953 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1203,(R Z5663 u100 100),Z1203,Z1203⟩,⟨(R u57 Z2518 57),Z6983,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨(R u7 Z340 7),(R (R Z5088 u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1608,(R Z6064 u28 28),Z1608,Z1608⟩,⟨(R u62 Z2781 62),Z7636,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4092 u14 14)⟩,⟨⟨(R u71 Z733 71),(R (R Z5224 u93 93) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1873,Z6524,Z1873,Z1873⟩,(R (R Z3097 u28 28) u64 64),(R Z4547 u102 102)⟩,⟨⟨Z982,(R (R Z5509 u93 93) u100 100),Z982,Z982⟩,⟨Z2236,(R (R Z6819 u28 28) u68 68),Z2236,Z2236⟩,Z3521,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4977 u14 14) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1317 90),(R (R Z5703 u100 100) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7360 u28 28) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3839⟩,⟨⟨(R u90 Z476 90),(R (R Z5113 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1672 1),Z6264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2908 120),Z7708,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4160 u84 84)⟩,⟨⟨Z787,(R Z5253 u100 100),Z787,Z787⟩,⟨(R u7 Z1995 7),Z6608,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z4675⟩,⟨⟨Z1076,(R (R Z5530 u93 93) u100 100),Z1076,Z1076⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6852 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3578,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4998 u14 14) u100 100) u117 117),Z164,Z164⟩,⟨(R u75 Z1384 75),Z5823,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2635,Z7508,Z2635,Z2635⟩,Z3877⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R (R Z5138 u84 84) u102 102),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1758,(R Z6344 u116 116),Z1758,Z1758⟩,⟨(R u121 Z2958 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4348⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2136,(R Z6713 u68 68),Z2136,Z2136⟩,Z3353,(R (R (R Z4740 u14 14) u76 76) u102 102)⟩,⟨⟨Z1118,(R (R Z5582 u93 93) u117 117),Z1118,Z1118⟩,⟨Z2348,(R (R Z6883 u68 68) u116 116),Z2348,Z2348⟩,Z3642,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5034 u14 14),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1553,(R Z5984 u68 68),Z1553,Z1553⟩,⟨Z2670,Z7571,Z2670,Z2670⟩,(R Z4012 u76 76)⟩,⟨⟨Z680,(R Z5178 u84 84),Z680,Z680⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6444 u116 116),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7815 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4451⟩,⟨⟨Z940,(R Z5439 u117 117),Z940,Z940⟩,⟨Z2180,(R Z6794 u68 68),Z2180,Z2180⟩,Z3447,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z5612,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2428 112),Z6919,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3719,(R (R Z4916 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4960 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1212 120),(R Z5670 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2547 121),Z6988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5092 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1630 u64 64),Z6100,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7644 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4113 u14 14)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5231 u93 93) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1897,(R Z6544 u28 28),Z1897,Z1897⟩,(R (R Z3120 u122 122) u128 128),Z4571⟩,⟨⟨(R Z992 u28 28),(R Z5513 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2246,(R (R Z6827 u68 68) u116 116),Z2246,Z2246⟩,Z3528,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4982 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5715 u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7459 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R Z488 u76 76),(R Z5119 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),Z6284,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2935 57),(R Z7732 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4172 u84 84)⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5262 u102 102),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u57 Z2086 57),Z6640,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4695 u117 117)⟩,⟨⟨Z1080,(R (R Z5540 u93 93) u102 102),Z1080,Z1080⟩,⟨Z2308,(R Z6859 u68 68),Z2308,Z2308⟩,Z3593,(R (R Z4840 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5004 u14 14) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨Z2656,Z7518,Z2656,Z2656⟩,Z3881⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1762 u100 100),Z6380,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2962 121),Z7772,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4384 u93 93)⟩,⟨⟨Z877,(R Z5422 u93 93),Z877,Z877⟩,⟨Z2157,(R Z6720 u68 68),Z2157,Z2157⟩,Z3378,(R (R Z4745 u14 14) u76 76)⟩,⟨⟨(R Z1127 u94 94),(R Z5590 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6888,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3656,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5049 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u63 Z1557 63),(R Z6000 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2680,Z7584,Z2680,Z2680⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨Z696,(R (R Z5188 u84 84) u117 117),Z696,Z696⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,⟨(R u121 Z3046 121),(R Z7828 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4471 u100 100) u102 102)⟩,⟨⟨Z961,(R Z5445 u100 100),Z961,Z961⟩,⟨(R Z2187 u122 122),(R Z6798 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3472,(R Z4771 u76 76)⟩,⟨⟨(R u71 Z1165 71),(R Z5628 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6925,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3737,(R (R Z4923 u14 14) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4928 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1174 71),(R (R Z5653 u100 100) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2493 112),(R Z6957 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3754⟩,⟨⟨(R u71 Z325 71),(R Z5063 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1584,(R (R Z6024 u68 68) u116 116),Z1584,Z1584⟩,⟨(R Z2740 u61 61),Z7601,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4071 u14 14)⟩,⟨⟨Z705,Z5212,Z705,Z705⟩,⟨Z1833,(R Z6488 u116 116),Z1833,Z1833⟩,⟨(R u121 Z3060 121),(R Z7851 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4496 u100 100)⟩,⟨⟨(R Z969 u67 67),(R Z5452 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2213 u11 11),(R (R Z6808 u28 28) u68 68),(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3501,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4968 u14 14) u93 93) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R (R Z5683 u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2576,(R Z7020 u116 116),Z2576,Z2576⟩,Z3808⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5102 u84 84) u93 93),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1649,Z6236,Z1649,Z1649⟩,⟨(R u63 Z2839 63),Z7663,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u71 Z751 71),Z5238,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6572,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u62 Z3191 62),Z4616⟩,⟨⟨Z1046,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1046,Z1046⟩,⟨Z2257,(R (R Z6839 u28 28) u68 68),Z2257,Z2257⟩,Z3546,(R (R Z4826 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4989 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5757 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2622,Z7490,Z2622,Z2622⟩,Z3864⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R Z5128 u84 84) u100 100),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1706,Z6308,Z1706,Z1706⟩,⟨(R u57 Z2946 57),(R Z7744 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4207 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5273 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),Z6664,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326,(R Z4716 u117 117)⟩,⟨⟨Z1100,(R Z5560 u93 93),Z1100,Z1100⟩,⟨(R Z2321 u61 61),(R Z6868 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3610,(R (R Z4847 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5012 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1464,Z5942,Z1464,Z1464⟩,⟨(R Z2661 u116 116),(R Z7537 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3886⟩,⟨⟨Z632,(R Z5159 u84 84),Z632,Z632⟩,⟨Z1788,Z6408,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7796 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u90 Z907 90),(R Z5429 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2166,(R Z6744 u68 68),Z2166,Z2166⟩,Z3388,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z5599 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6893,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3674,(R (R (R Z4907 u14 14) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4933 u14 14) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1193,(R (R Z5658 u100 100) u102 102),Z1193,Z1193⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,Z3776⟩,⟨⟨(R u7 Z336 7),(R Z5068 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6044,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2772,(R Z7630 u116 116),Z2772,Z2772⟩,(R Z4083 u14 14)⟩,⟨⟨(R u7 Z719 7),Z5220,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1842,Z6508,Z1842,Z1842⟩,(R Z3092 u64 64),(R Z4524 u102 102)⟩,⟨⟨Z976,(R Z5484 u117 117),Z976,Z976⟩,⟨(R u75 Z2224 75),(R (R Z6816 u68 68) u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3515,(R Z4803 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4973 u14 14) u93 93),Z35,Z35⟩,⟨(R u121 Z1276 121),(R Z5696 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2586,Z7137,Z2586,Z2586⟩,Z3830⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5109 u84 84) u93 93),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6252,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 Z2858 120),(R Z7676 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R Z779 u14 14),(R Z5248 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1990 7),Z6592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3197 126),(R Z4636 u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5526 u93 93) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2271,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2271,Z2271⟩,Z3572,(R Z4830 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4994 u14 14) u100 100),Z161,Z161⟩,⟨(R u75 Z1373 75),(R Z5784 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2632,(R Z7499 u116 116),Z2632,Z2632⟩,Z3874⟩,⟨⟨Z559,(R (R Z5133 u84 84) u100 100),Z559,Z559⟩,⟨Z1726,Z6324,Z1726,Z1726⟩,⟨(R u121 Z2955 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩,⟨⟨(R u65 Z849 65),(R Z5299 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2125 121),Z6700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341,(R (R (R Z4737 u14 14) u76 76) u93 93)⟩,⟨⟨Z1105,(R Z5575 u93 93),Z1105,Z1105⟩,⟨Z2344,(R (R Z6879 u68 68) u116 116),Z2344,Z2344⟩,Z3616,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5027 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u62 Z1504 62),(R Z5972 u68 68),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2665,(R Z7562 u116 116),Z2665,Z2665⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z650 u93 93),(R Z5167 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1805,Z6428,Z1805,Z1805⟩,⟨(R u57 Z3021 57),Z7812,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4423 u100 100)⟩,⟨⟨Z917,Z5435,Z917,Z917⟩,⟨Z2173,(R Z6786 u68 68),Z2173,Z2173⟩,Z3443,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u7 Z1145 7),Z5608,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u63 Z2415 63),Z6898,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3713,(R (R Z4911 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4954 u14 14) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1205 u56 56),(R Z5666 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2535 121),Z6984,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R u7 Z342 7),(R Z5089 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,Z6068,Z1614,Z1614⟩,⟨(R u62 Z2789 62),Z7637,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4103 u14 14)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5225 u93 93),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1879,(R Z6528 u116 116),Z1879,Z1879⟩,Z3107,(R Z4548 u102 102)⟩,⟨⟨Z983,(R (R Z5510 u93 93) u102 102),Z983,Z983⟩,⟨Z2242,(R Z6821 u68 68),Z2242,Z2242⟩,Z3522,(R (R (R Z4815 u76 76) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4979 u14 14) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1328 90),(R Z5711 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7393 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3840⟩,⟨⟨(R u90 Z483 90),(R (R Z5115 u84 84) u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1689 65),Z6268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7710 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u112 Z788 112),(R (R Z5254 u100 100) u117 117),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u7 Z1996 7),Z6620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3231 63),Z4676⟩,⟨⟨Z1077,(R (R Z5536 u93 93) u102 102),Z1077,Z1077⟩,⟨Z2295,(R (R Z6854 u68 68) u116 116),Z2295,Z2295⟩,Z3579,(R Z4836 u76 76)⟩⟩,⟨⟨⟨Z166,(R (R Z5000 u14 14) u100 100),Z166,Z166⟩,⟨Z1389,Z5826,Z1389,Z1389⟩,⟨Z2651,(R Z7510 u116 116),Z2651,Z2651⟩,Z3878⟩,⟨⟨(R Z572 u28 28),(R (R Z5139 u84 84) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6348,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2959 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4351⟩,⟨⟨(R u65 Z856 65),(R Z5418 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2138,(R Z6715 u68 68),Z2138,Z2138⟩,Z3357,(R (R Z4741 u14 14) u76 76)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5587 u100 100) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u62 Z2354 62),Z6885,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5043 u14 14) u117 117),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1554,(R Z5988 u68 68),Z1554,Z1554⟩,⟨Z2674,Z7577,Z2674,Z2674⟩,(R Z4020 u76 76)⟩,⟨⟨Z683,(R (R Z5179 u84 84) u117 117),Z683,Z683⟩,⟨(R (R Z1817 u67 67) u103 103),Z6448,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7817 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4455 u117 117)⟩,⟨⟨Z942,Z5441,Z942,Z942⟩,⟨(R Z2183 u122 122),(R Z6795 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3469,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨(R u71 Z1158 71),(R Z5613 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2431 112),Z6920,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3722,(R (R (R Z4917 u14 14) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4962 u14 14) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1217 120),(R Z5674 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2548 121),(R Z6990 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨(R u65 Z418 65),(R Z5094 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6108,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4115 u14 14)⟩,⟨⟨(R u71 Z745 71),(R Z5233 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6548 u28 28),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R (R Z3121 u116 116) u122 122),Z4583⟩,⟨⟨(R Z996 u28 28),(R Z5515 u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2250,(R (R Z6829 u28 28) u68 68),Z2250,Z2250⟩,Z3530,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4983 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5738 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2613,Z7461,Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u75 Z535 75),(R Z5121 u84 84),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u65 Z1698 65),(R Z6288 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2936 57),(R Z7738 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z811,(R (R Z5264 u102 102) u117 117),Z811,Z811⟩,⟨(R u57 Z2089 57),Z6644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,Z4703⟩,⟨⟨Z1082,(R Z5545 u93 93),Z1082,Z1082⟩,⟨Z2310,(R (R Z6861 u68 68) u116 116),Z2310,Z2310⟩,Z3594,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5006 u14 14) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1433 90),(R Z5858 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2657,(R Z7520 u116 116),Z2657,Z2657⟩,Z3882⟩,⟨⟨(R Z621 u14 14),(R (R Z5146 u84 84) u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6392,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7774 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4392 u93 93)⟩,⟨⟨(R Z885 u26 26),(R Z5423 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2159,(R Z6723 u68 68),Z2159,Z2159⟩,Z3382,(R (R (R Z4747 u14 14) u76 76) u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z5592 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6889,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3658,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5052 u14 14) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u63 Z1560 63),(R Z6004 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2681,(R Z7586 u116 116),Z2681,Z2681⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R Z701 u94 94),(R Z5208 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1826,Z6468,Z1826,Z1826⟩,⟨(R u121 Z3047 121),(R Z7830 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4473 u100 100)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5446 u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2188 u122 122),(R Z6799 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3488,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z5639 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6926,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3738,(R Z4924 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4929 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1175 71),(R (R Z5654 u100 100) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6965,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3756⟩,⟨⟨(R u71 Z330 71),(R Z5064 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1585,(R Z6028 u68 68),Z1585,Z1585⟩,⟨(R Z2741 u61 61),(R Z7610 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R Z4076 u14 14) u100 100)⟩,⟨⟨(R u7 Z707 7),Z5214,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,Z6492,Z1834,Z1834⟩,(R Z3069 u127 127),(R Z4507 u100 100)⟩,⟨⟨Z971,(R Z5458 u102 102),Z971,Z971⟩,⟨(R u75 Z2219 75),(R Z6809 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3505,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4969 u14 14) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5685 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2581,(R Z7032 u116 116),Z2581,Z2581⟩,Z3820⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6240,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2840 63),(R Z7665 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4139 u84 84)⟩,⟨⟨Z758,Z5242,Z758,Z758⟩,⟨Z1942,Z6576,Z1942,Z1942⟩,(R u62 Z3192 62),Z4628⟩,⟨⟨Z1047,(R (R Z5522 u93 93) u100 100),Z1047,Z1047⟩,⟨Z2258,(R (R Z6840 u28 28) u68 68),Z2258,Z2258⟩,Z3547,(R (R Z4827 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5759,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2623,(R Z7491 u28 28),Z2623,Z2623⟩,Z3866⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z5129 u84 84) u100 100),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨Z1712,(R Z6312 u28 28),Z1712,Z1712⟩,⟨(R u57 Z2947 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4212 u102 102)⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),(R Z6668 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333,(R (R (R Z4733 u14 14) u76 76) u84 84)⟩,⟨⟨Z1101,(R Z5561 u93 93),Z1101,Z1101⟩,⟨Z2325,(R Z6870 u68 68),Z2325,Z2325⟩,Z3613,(R (R Z4849 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5013 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1469 u61 61),(R Z5956 u68 68),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2662 u116 116),Z7542,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R Z646 u93 93),(R Z5160 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1789,(R Z6412 u28 28),Z1789,Z1789⟩,⟨Z3018,Z7799,Z3018,Z3018⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u90 Z908 90),(R Z5431 u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2167,(R Z6772 u68 68),Z2167,Z2167⟩,Z3413,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z5603 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2393 126),Z6894,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3677,(R (R Z4908 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4935 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1194,(R (R (R Z5659 u100 100) u102 102) u117 117),Z1194,Z1194⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R u7 Z337 7),(R (R Z5069 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6056,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2777 62),(R Z7632 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4087 u14 14)⟩,⟨⟨(R u7 Z720 7),(R Z5222 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1844 u40 40),Z6512,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R (R Z3093 u28 28) u64 64),(R Z4535 u102 102)⟩,⟨⟨Z977,Z5497,Z977,Z977⟩,⟨(R u75 Z2230 75),(R Z6817 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3517,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4974 u14 14) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),(R (R Z5698 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2596,(R Z7143 u116 116),Z2596,Z2596⟩,Z3833⟩,⟨⟨(R Z462 u14 14),(R (R Z5110 u84 84) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R Z6256 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7683 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5249 u100 100),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u7 Z1992 7),(R Z6596 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3198 126),Z4643⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5527 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u112 Z2274 112),(R Z6848 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3574,(R Z4832 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4996 u14 14) u100 100),Z162,Z162⟩,⟨(R u75 Z1375 75),Z5805,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2633,Z7500,Z2633,Z2633⟩,Z3875⟩,⟨⟨Z561,(R (R (R Z5134 u84 84) u100 100) u117 117),Z561,Z561⟩,⟨Z1729,Z6328,Z1729,Z1729⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩,⟨⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2126 121),(R Z6704 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R (R Z4738 u14 14) u76 76)⟩,⟨⟨Z1108,(R (R Z5577 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2345,(R Z6880 u68 68),Z2345,Z2345⟩,Z3619,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5030 u14 14),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u62 Z1509 62),(R Z5976 u68 68),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2668,(R Z7566 u116 116),Z2668,Z2668⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z651 u93 93),(R (R Z5168 u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6436,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z3022 57),(R Z7813 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4447⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z2175,(R (R Z6791 u68 68) u116 116),Z2175,Z2175⟩,Z3445,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z5609,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u63 Z2417 63),(R Z6899 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3715,(R (R Z4913 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4955 u14 14) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1206 u56 56),(R Z5667 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨Z387,(R (R Z5090 u84 84) u100 100),Z387,Z387⟩,⟨(R (R Z1628 u28 28) u64 64),Z6080,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2790 62),Z7639,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z5226 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1885,Z6532,Z1885,Z1885⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4560⟩,⟨⟨Z986,(R Z5511 u93 93),Z986,Z986⟩,⟨Z2244,(R Z6822 u68 68),Z2244,Z2244⟩,Z3524,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4980 u14 14) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5712 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7451 u28 28) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3854⟩,⟨⟨(R u90 Z485 90),(R (R Z5116 u84 84) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7716 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u112 Z794 112),(R Z5256 u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u7 Z1997 7),Z6628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4687⟩,⟨⟨Z1078,(R (R Z5537 u93 93) u102 102),Z1078,Z1078⟩,⟨Z2299,(R Z6856 u68 68),Z2299,Z2299⟩,Z3589,(R (R (R Z4838 u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5002 u14 14) u102 102),Z194,Z194⟩,⟨(R u90 Z1421 90),(R Z5828 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2652,Z7513,Z2652,Z2652⟩,Z3879⟩,⟨⟨Z599,(R (R Z5140 u84 84) u102 102),Z599,Z599⟩,⟨(R (R Z1760 u100 100) u102 102),Z6360,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2960 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4356 u117 117)⟩,⟨⟨Z859,(R (R Z5419 u93 93) u100 100),Z859,Z859⟩,⟨Z2141,(R Z6717 u68 68),Z2141,Z2141⟩,Z3372,(R (R Z4742 u14 14) u76 76)⟩,⟨⟨(R Z1124 u94 94),(R Z5588 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 Z2356 62),Z6886,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3649,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5045 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1555,(R (R Z5992 u28 28) u68 68),Z1555,Z1555⟩,⟨Z2675,(R Z7578 u28 28),Z2675,Z2675⟩,(R Z4028 u76 76)⟩,⟨⟨Z689,(R Z5181 u84 84),Z689,Z689⟩,⟨Z1820,Z6452,Z1820,Z1820⟩,⟨(R u57 Z3033 57),(R Z7821 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4463⟩,⟨⟨Z943,(R (R Z5443 u100 100) u102 102),Z943,Z943⟩,⟨(R Z2185 u122 122),(R (R Z6796 u28 28) u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3470,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2434 112),Z6921,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3733,(R (R Z4919 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4964 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1223 120),(R Z5675 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2556 u117 117),(R (R Z6999 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3803⟩,⟨⟨(R u65 Z421 65),(R Z5096 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,Z6124,Z1637,Z1637⟩,⟨(R u126 Z2816 126),Z7652,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4116 u14 14)⟩,⟨⟨(R u71 Z746 71),(R Z5235 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z6560 u28 28),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4584⟩,⟨⟨Z1023,(R Z5516 u93 93),Z1023,Z1023⟩,⟨Z2251,(R Z6832 u68 68),Z2251,Z2251⟩,Z3531,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4985 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5739 u102 102) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2617,(R Z7466 u116 116),Z2617,Z2617⟩,Z3861⟩,⟨⟨(R u75 Z538 75),(R (R Z5123 u84 84) u117 117),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u65 Z1700 65),Z6292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2937 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5266 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2095 57),(R Z6648 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320,Z4704⟩,⟨⟨Z1088,(R Z5546 u93 93),Z1088,Z1088⟩,⟨Z2313,(R Z6862 u68 68),Z2313,Z2313⟩,Z3595,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5007 u14 14) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5864 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2658,Z7521,Z2658,Z2658⟩,Z3883⟩,⟨⟨(R Z623 u14 14),(R Z5151 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1765,(R Z6396 u116 116),Z1765,Z1765⟩,⟨(R (R u121 Z2964 121) u122 122),Z7778,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u90 Z895 90),(R Z5425 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2161,(R Z6724 u68 68),Z2161,Z2161⟩,Z3384,(R (R Z4749 u14 14) u76 76)⟩,⟨⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5059 u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u63 Z1563 63),(R Z6008 u68 68),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2682,(R Z7590 u28 28),Z2682,Z2682⟩,(R Z4055 u14 14)⟩,⟨⟨(R Z702 u94 94),Z5209,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1827,Z6472,Z1827,Z1827⟩,⟨(R u121 Z3048 121),(R Z7832 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4475 u100 100)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5448 u100 100),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2189,(R (R Z6804 u68 68) u116 116),Z2189,Z2189⟩,Z3489,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨(R u71 Z1169 71),Z5641,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6944 u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3739,(R (R Z4925 u14 14) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4931 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1177,(R (R Z5655 u100 100) u102 102),Z1177,Z1177⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6971,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3763⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103),(R Z5065 u84 84),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6032,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2744 u61 61),(R Z7616 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4077 u14 14) u102 102)⟩,⟨⟨(R u7 Z713 7),Z5216,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,(R Z6496 u28 28),Z1838,Z1838⟩,Z3071,(R Z4508 u100 100)⟩,⟨⟨Z973,Z5467,Z973,Z973⟩,⟨Z2220,(R Z6811 u68 68),Z2220,Z2220⟩,Z3506,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4970 u14 14) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5693 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2582,(R Z7126 u116 116),Z2582,Z2582⟩,Z3823⟩,⟨⟨(R u65 Z431 65),(R (R Z5105 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6244,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u63 Z2842 63),(R Z7671 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4140 u84 84)⟩,⟨⟨Z764,Z5245,Z764,Z764⟩,⟨Z1949,Z6580,Z1949,Z1949⟩,(R u62 Z3193 62),Z4631⟩,⟨⟨Z1049,(R (R Z5523 u93 93) u100 100),Z1049,Z1049⟩,⟨Z2262,(R (R Z6841 u28 28) u68 68),Z2262,Z2262⟩,Z3548,(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4992 u14 14) u100 100),Z158,Z158⟩,⟨(R u75 Z1370 75),Z5763,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2626,Z7492,Z2626,Z2626⟩,Z3868⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5130 u84 84) u100 100),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1723,Z6316,Z1723,Z1723⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7747 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4235⟩,⟨⟨(R u65 Z845 65),Z5286,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2121 121),Z6672,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3337,(R (R Z4734 u14 14) u76 76)⟩,⟨⟨Z1102,(R (R Z5562 u93 93) u117 117),Z1102,Z1102⟩,⟨Z2334,(R (R Z6872 u68 68) u116 116),Z2334,Z2334⟩,Z3614,(R (R Z4851 u76 76) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5017 u14 14) u117 117),Z247,Z247⟩,⟨(R Z1470 u61 61),(R Z5960 u68 68),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2663 u116 116),(R Z7544 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3983 u76 76)⟩,⟨⟨Z647,(R Z5163 u84 84),Z647,Z647⟩,⟨Z1790,Z6416,Z1790,Z1790⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7801 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u90 Z910 90),Z5433,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2169,(R Z6775 u68 68),Z2169,Z2169⟩,Z3437,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5604 u102 102) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3708,(R (R (R Z4909 u14 14) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4952 u14 14) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,(R (R Z5661 u100 100) u102 102),Z1199,Z1199⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R u7 Z339 7),(R Z5071 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u62 Z2780 62),Z7634,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4091 u14 14)⟩,⟨⟨(R u7 Z725 7),(R (R Z5223 u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6520,Z1871,Z1871⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4540 u102 102) u117 117)⟩,⟨⟨Z980,(R Z5504 u117 117),Z980,Z980⟩,⟨(R u75 Z2233 75),(R Z6818 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3519,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1316 90),(R Z5700 u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2605,(R Z7168 u116 116),Z2605,Z2605⟩,Z3835⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1666 1),Z6260,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R (R Z7695 u28 28) u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4152 u84 84)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5252 u100 100),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u7 Z1993 7),Z6600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126),Z4644⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u112 Z2280 112),(R Z6849 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3575,(R Z4833 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4997 u14 14) u100 100),Z163,Z163⟩,⟨(R u75 Z1377 75),(R Z5812 u117 117),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2634,Z7503,Z2634,Z2634⟩,Z3876⟩,⟨⟨Z564,(R (R Z5136 u84 84) u100 100),Z564,Z564⟩,⟨Z1746,Z6340,Z1746,Z1746⟩,⟨(R u121 Z2957 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4320⟩,⟨⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2128 121),Z6708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R (R (R Z4739 u14 14) u76 76) u100 100)⟩,⟨⟨Z1114,(R Z5579 u93 93),Z1114,Z1114⟩,⟨Z2346,(R (R Z6881 u68 68) u116 116),Z2346,Z2346⟩,Z3620,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5032 u14 14) u117 117),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u62 Z1515 62),(R Z5980 u68 68),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2669,Z7567,Z2669,Z2669⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨Z679,(R Z5170 u84 84),Z679,Z679⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6440,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7814,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4448⟩,⟨⟨Z938,Z5438,Z938,Z938⟩,⟨Z2177,(R Z6793 u68 68),Z2177,Z2177⟩,Z3446,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2423 u48 48),Z6900,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3716,(R (R Z4915 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4956 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1207 u56 56),(R (R Z5668 u100 100) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2542 121),Z6986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R u1 Z392 1),(R (R Z5091 u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6092,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2792 62),(R Z7641 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨(R u71 Z740 71),(R Z5227 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,(R Z6536 u28 28),Z1888,Z1888⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4568⟩,⟨⟨Z989,(R Z5512 u93 93),Z989,Z989⟩,⟨Z2245,(R Z6825 u68 68),Z2245,Z2245⟩,Z3527,(R (R Z4817 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4981 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5713 u102 102) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2611 u122 122),Z7453,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3858⟩,⟨⟨(R u90 Z486 90),(R Z5117 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1694 65),Z6280,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7728 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u112 Z800 112),(R Z5258 u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4688⟩,⟨⟨Z1079,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1079,Z1079⟩,⟨Z2304,(R Z6857 u68 68),Z2304,Z2304⟩,Z3591,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5003 u14 14) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1424 90),Z5830,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2655,Z7515,Z2655,Z2655⟩,Z3880⟩,⟨⟨Z615,(R (R Z5142 u84 84) u102 102),Z615,Z615⟩,⟨(R (R Z1761 u100 100) u102 102),Z6368,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2961 121),Z7769,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨Z864,(R Z5421 u93 93),Z864,Z864⟩,⟨Z2151,(R Z6719 u68 68),Z2151,Z2151⟩,Z3376,(R (R Z4743 u14 14) u76 76)⟩,⟨⟨(R Z1126 u94 94),(R Z5589 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2365 62),Z6887,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3651,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5047 u14 14) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1556,(R Z5996 u68 68),Z1556,Z1556⟩,⟨Z2676,Z7581,Z2676,Z2676⟩,(R Z4031 u76 76)⟩,⟨⟨Z691,(R Z5185 u84 84),Z691,Z691⟩,⟨Z1821,(R Z6456 u28 28),Z1821,Z1821⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4464⟩,⟨⟨Z958,(R Z5444 u100 100),Z958,Z958⟩,⟨(R Z2186 u122 122),(R Z6797 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3471,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u71 Z1163 71),Z5626,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2440,Z6924,Z2440,Z2440⟩,Z3735,(R Z4922 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4966 u14 14) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5676 u100 100) u117 117),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2560,Z7001,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u65 Z422 65),(R (R Z5098 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1638,Z6148,Z1638,Z1638⟩,⟨Z2825,Z7654,Z2825,Z2825⟩,(R Z4123 u84 84)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5236 u102 102),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R Z6564 u28 28) u116 116),(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),Z4603⟩,⟨⟨Z1032,(R (R Z5517 u93 93) u117 117),Z1032,Z1032⟩,⟨Z2252,(R (R Z6837 u68 68) u116 116),Z2252,Z2252⟩,Z3534,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4986 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z5741 u102 102),Z1341,Z1341⟩,⟨Z2619,(R Z7472 u116 116),Z2619,Z2619⟩,Z3862⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z5125 u84 84),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u65 Z1701 65),Z6300,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5268,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2112 121),Z6652,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322,(R Z4713 u117 117)⟩,⟨⟨Z1089,(R (R Z5547 u93 93) u117 117),Z1089,Z1089⟩,⟨(R Z2316 u61 61),(R Z6865 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3596,(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5008 u14 14) u102 102) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1455,Z5890,Z1455,Z1455⟩,⟨Z2659,(R (R Z7529 u28 28) u116 116),Z2659,Z2659⟩,Z3884⟩,⟨⟨Z625,(R (R Z5153 u84 84) u117 117),Z625,Z625⟩,⟨Z1773,Z6400,Z1773,Z1773⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7780 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4400 u93 93)⟩,⟨⟨Z897,(R Z5426 u93 93),Z897,Z897⟩,⟨Z2162,(R Z6725 u68 68),Z2162,Z2162⟩,Z3385,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2384 126),(R Z6891 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3671,(R (R Z4904 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5060 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u63 Z1566 63),(R Z6016 u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2686,(R (R Z7595 u28 28) u116 116),Z2686,Z2686⟩,(R Z4063 u14 14)⟩,⟨⟨(R Z703 u94 94),(R Z5210 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1828,Z6480,Z1828,Z1828⟩,⟨(R u121 Z3058 121),(R Z7838 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4480 u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5449 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2194,(R Z6805 u68 68),Z2194,Z2194⟩,Z3498,(R Z4774 u76 76)⟩,⟨⟨(R u71 Z1171 71),Z5645,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6950,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3741,(R (R Z4926 u14 14) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24784 ok24784)
