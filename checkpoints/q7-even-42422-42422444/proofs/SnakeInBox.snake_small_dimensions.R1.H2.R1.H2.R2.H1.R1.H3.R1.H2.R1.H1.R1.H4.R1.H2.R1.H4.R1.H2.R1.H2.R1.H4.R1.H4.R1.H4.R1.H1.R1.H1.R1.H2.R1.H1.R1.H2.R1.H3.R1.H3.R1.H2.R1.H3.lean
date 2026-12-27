import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s41834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 8043555121041219354652) (lf 35736342732817) (lf 35736342732817)) (node (lf 15503794375) (lf 126458065109076) (lf 15503794375) (lf 15503794375)) (node (lf 61029942616135) (lf 1071939182069088278) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 110510650499205) (lf 3473789) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 12214255656) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162635) (lf 675614717875765256) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 999900283486847014) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 8412616112101741101100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 1071931485487693832) (lf 14027399313) (lf 14027399313)) (node (lf 140754200477912) (lf 909834883848290372) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10404098780955983101962) (lf 900814488306286616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744801) (lf 8043699256020504772672) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711885001) (lf 7674521155976508391444) (lf 16711885001) (lf 16711885001)) (lf 3375389))) (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 105563585773596) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 136354743648356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 7453232291282698944544) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 100059182202891) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 1053952271081603112) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 720650714149552136) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 101166479114282) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 13690830859) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 8486484153190006341676) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 8781316788803793485836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105593) (lf 972891875701358672) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 1026926274868150296) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 126456722931776) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253801626) (lf 747678908983590932) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 9150503880653881835548) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 5682227753418909384712) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 999900283084193824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 792708308187611144) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 891809490222497840) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 15301927012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752076954) (lf 8633941017687197483062) (lf 12752076954) (lf 12752076954)) (node (lf 990910679573102740) (lf 7969714092754625363980) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227913)) (node (node (lf 121506572181645) (lf 1053954470104891416) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 119860189937736) (lf 117111478853827) (lf 117111478853827)) (node (lf 995415378645057692) (lf 936830093333495828) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309873))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 8634103132980131954716) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 7231790284410349322248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 8781587015776552484896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 819749699509993516) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 100067101294636) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 8781532959386884407304) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 114361558171728) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 900805692213133336) (lf 10671546515) (lf 10671546515)) (node (lf 12819292335) (lf 8412697182392592056374) (lf 12819292335) (lf 12819292335)) (node (lf 16577519767) (lf 936849886958714892) (lf 16577519767) (lf 16577519767)) (lf 3178773)) (node (node (lf 6375858207) (lf 774704900767809564) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 8412697194487219961932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 882806692101259286) (lf 15772475619) (lf 15772475619)) (lf 3195205)))) (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 10625612834976808763408) (lf 8633850931400998748188) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503843527) (lf 9150611997831264501844) (lf 15503843527) (lf 15503843527)) (node (lf 65427854647335) (lf 720660609754202138) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633859947400709554314) (lf 900825483422728232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 7969687068957837836296) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 882796793409601574) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 6124985642184786214924) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 999906876395864132) (lf 893021) (lf 893021))) (node (node (lf 87421711769747) (lf 11543085080) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197630113) (lf 8633995066380284166208) (lf 141300197630113) (lf 141300197630113)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (lf 3522845))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 8634112179761805312100) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 8781397864592202580000) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 196615) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15906250925) (lf 13690830888) (lf 15906250925) (lf 15906250925)) (node (lf 121510062301325) (lf 7305658325498614562824) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 891806191687614506) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422740499) (lf 1053954470104891403) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287311014) (lf 126455380754476) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762974726248130400518164) (lf 7453160222693544607756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 918844280247222296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 891813891221798932) (lf 6241869909) (lf 6241869909)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 8634031075386093895708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 828739306377019400) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355929156955920744490) (lf 7305766425083811184672) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253963) (lf 109960223064104) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 15435874344) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 936849886690279432) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 15435874315) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 109963377180726) (lf 4362575901) (lf 4362575901)) (node (lf 14967054535) (lf 7305658327697637818380) (lf 14967054535) (lf 14967054535)) (lf 3178765)) (node (node (lf 990878240020267148) (lf 1117009263874179096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 128656283091016) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070879) (lf 6493974572352735019030) (lf 14967070879) (lf 14967070879)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 1333122667527872550) (lf 864785690750451752) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 129206375243971) (lf 7969660047360073564168) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742765) (lf 999887085186564128) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 7379562415175108132908) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 8191246156226359771144) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 7305793463174249873470) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 10469212184) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356260913) (lf 126456051843126) (lf 35738356260913) (lf 35738356260913)) (node (lf 1108004269683425430) (lf 7305793435686459179020) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227927)) (node (node (lf 14966595743) (lf 954848888546983964) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 126457528238156) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 101165136936982) (lf 15772442787) (lf 15772442787)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 8043600157037493141532) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964805) (lf 128657491050586) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 882790196339834906) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 1026926274868150312) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 6493974564656153624584) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503516619794991923246) (lf 891803992664358950) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8633995055385167888428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 7010429357724455305228) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 7969930297422576746566) (lf 2105581) (lf 2105581))) (node (node (lf 14698127515) (lf 12214255640) (lf 14698127515) (lf 14698127515)) (node (lf 1153027619828400288) (lf 8412670166292385923136) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610379350219) (lf 828750302298767380) (lf 122610379350219) (lf 122610379350219)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 1417349) (lf 8412616103305648078876) (lf 1417349) (lf 1417349)) (node (lf 48933703852041) (lf 666609718516678668) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 7305703374689027883040) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552868493) (lf 125353386082328) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1117004865827602472) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 6494019600652427411464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753462198448) (lf 882806693846089776) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10403111059) (lf 1026937269984591883) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 121510599237829) (lf 7231817308207136849932) (lf 121510599237829) (lf 121510599237829)) (lf 3285391)) (node (node (lf 88521223397517) (lf 1035937872303685656) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734143692867) (lf 8486421118188385828936) (lf 46734143692867) (lf 46734143692867)) (node (lf 6241820701) (lf 7305793440084505690132) (lf 6241820701) (lf 6241820701)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8486484144393913319452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 7674476113383164837896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962059) (lf 7674728328156437577760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 327687) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1053967664244621352) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 7231979435594699227144) (lf 7449862223) (lf 7449862223)) (node (lf 16510632146) (lf 936857586492899398) (lf 16510632146) (lf 16510632146))) (node (node (lf 954848892909928580) (lf 16644104312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592287) (lf 8043699250522946633782) (lf 4362592287) (lf 4362592287)) (node (lf 14564253847) (lf 765688909446594572) (lf 14564253847) (lf 14564253847)) (lf 3293453)) (node (node (lf 2214846487) (lf 15301640216) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 7674566193072293806102) (lf 7181475939) (lf 7181475939)) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3506553) (lf 40134925950981) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 11543085096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 6124994647185017716744) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 7969786164642314584102) (lf 1941739) (lf 1941739))) (node (node (lf 1695919) (lf 1026915279751708683) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 105564659515436) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513254010252492816) (lf 7969903241739952013320) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023607) (lf 891817186803892286) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233367) (lf 112155286634520) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047702576) (lf 9150639002936354357302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426865737) (lf 8781541968785162420236) (lf 66526426865737) (lf 66526426865737)) (lf 3424537)) (node (node (lf 12819095703) (lf 1035913683047612444) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 8634103159368411021388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418583777378) (lf 882787997316579350) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105563922071696) (lf 7379562406379015110684) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729796874311) (lf 9150612001129799385178) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 6272640670563140157472) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 85770966892568) (lf 1269899) (lf 1269899)) (node (lf 11068532865973856059404) (lf 954873077803057192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323595) (lf 7453205256490795139080) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 8191327237512327004198) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 1117002667811340360) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 8486457131592242069548) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 999907975907491910) (lf 7449862207) (lf 7449862207))) (node (node (lf 8043492070650799079562) (lf 918839882200645656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 8486484164185122619456) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 7969714097152671875092) (lf 122610245001371) (lf 122610245001371)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869618308) (lf 112160655638556) (lf 125355869618308) (lf 125355869618308)) (node (lf 114912455614661) (lf 101166210785318) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 891813892027105312) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552966797) (lf 954848888546885643) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1035944469373550632) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 828759097586614280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753327751344) (lf 7305766433879904206896) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 990910679573217476) (lf 828750301761896460) (lf 990910679573217476) (lf 990910679573217476)) (lf 3514795)) (node (node (lf 121506572230797) (lf 981896874993221656) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853149) (lf 7674737328758622568468) (lf 14832853149) (lf 14832853149)) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 126454307012636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 5903624711100845686792) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 891800694129475616) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 125351036780551) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 7453367386077380771848) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 972888582535184458) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575599) (lf 8412670160794827784246) (lf 12953575599) (lf 12953575599)) (node (lf 14161600663) (lf 855785093665898508) (lf 14161600663) (lf 14161600663)) (lf 3244303)) (node (node (lf 4228112411) (lf 1035953265466703896) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7305658333195195957270) (lf 15504023779) (lf 15504023779)) (lf 3506497))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 1116987273641295912) (lf 11745468587) (lf 11745468587)) (node (lf 8634058123378647646346) (lf 7305586267904576503816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941733) (lf 891813892429758502) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 12214255627) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 9150449846254446313516) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 936823496263729160) (lf 14027448521) (lf 14027448521)) (node (lf 1693419988264583256) (lf 7969885260326791331908) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945329673) (lf 125351036780568) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 8412616123096857378880) (lf 106115691389105) (lf 106115691389105)) (node (lf 1549287205720621080) (lf 6124994653782087483412) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3195163)) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 13490512067) (lf 119860995244116) (lf 13490512067) (lf 13490512067)) (node (lf 15369789637) (lf 7674755344256643710998) (lf 15369789637) (lf 15369789637)) (lf 3244363))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 35736342700049) (lf 94568469331996) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893165251) (lf 128657088397396) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616103) (lf 7231844337501482516506) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 79174032212100) (lf 3506557) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 1026920777309929512) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 5903651732698609958920) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 101166210678822) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 12885426187) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 8486403088396713525292) (lf 3691405331) (lf 3691405331)) (node (lf 941365585509941392) (lf 5534689831825006821388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477880) (lf 7969930296323065118788) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85232590831888008332066826) (lf 918828887084204056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 112163071557696) (lf 106115288670369) (lf 106115288670369)) (node (lf 136903762026697) (lf 7969669061156398088212) (lf 136903762026697) (lf 136903762026697)) (lf 3391773))) (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 8412580074508629049372) (lf 1859747) (lf 1859747)) (node (lf 48933703852101) (lf 128658296356966) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 7674593220167616217120) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 109960223064088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 1117002666804314152) (lf 11611234445) (lf 11611234445)) (node (lf 121510062301381) (lf 8781370829800298774536) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960177) (lf 882798992432857130) (lf 16040960177) (lf 16040960177))) (node (node (lf 1543675923) (lf 13691347020) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8634058105779951190060) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 5903633720499123699724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018049) (lf 999917871512141912) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537051025421) (lf 1035933474257109016) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 128655746220096) (lf 13624729795) (lf 13624729795)) (node (lf 990912328639266970) (lf 7453250299084138692628) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 116558702215196) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 5903588682303826657288) (lf 119310502125705) (lf 119310502125705)) (node (lf 13355938164705535475786) (lf 101165808025632) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 139275) (lf 1026906483658555403) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 1053962166686400552) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 882806691161735176) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 972874283515314224) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 15301640203) (lf 10537312403) (lf 10537312403)) (node (lf 1392794) (lf 9150449851752004452406) (lf 1392794) (lf 1392794)) (node (lf 14967054547) (lf 720652913172807692) (lf 14967054547) (lf 14967054547)) (lf 3260681)) (node (node (lf 720662262378037388) (lf 981901273039798296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1826911) (lf 972858890352525332) (lf 1826911) (lf 1826911)) (lf 3326257))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 9150611967044938924060) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 7305577260705321746440) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 8191327234213792120864) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 900814492534374444) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 8412535047308448284716) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 7453376393276635529224) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 118759604682840) (lf 974903) (lf 974903))) (node (node (lf 12282159251) (lf 918820090991050776) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 8634058111277509328950) (lf 12819292319) (lf 12819292319)) (node (lf 1108007568621060294) (lf 972878683977744396) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3195157)) (node (node (lf 10805829787) (lf 864776894657396764) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 8486484170782192386124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 106113677910173) (lf 9150359765465805717532) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 8634112170965712289876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 828753601236353050) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 109960827576452) (lf 3408255) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 954868679756480552) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 693629116385280008) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 7453376409769309945894) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940489) (lf 954873077803057163) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 8043699245025388494892) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 6272559594774731063308) (lf 14698586323) (lf 14698586323)) (node (lf 892989) (lf 1071964470836527172) (lf 892989) (lf 892989))) (node (node (lf 10671595675) (lf 1026915279751708696) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231119024) (lf 9150503900445091135552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287955625000986) (lf 7969687075554907602964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 1417379) (lf 7527172387765978988572) (lf 1417379) (lf 1417379)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 7305676353091263610912) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112709673787525) (lf 1105944) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 1026932871938015272) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 7674593206973476683784) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906513073) (lf 909820590197129258) (lf 15906513073) (lf 15906513073))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287310998) (lf 128654404042796) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311307530437) (lf 7674521151578461880332) (lf 119311307530437) (lf 119311307530437)) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 954873077803057176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 8043699260418551283784) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 101165002719252) (lf 6241869901) (lf 6241869901)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9150539909450900865052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 7231754255613330292744) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164155175485482) (lf 7969849211738563002400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 112155286634507) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 15704342568) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 972878683709308936) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 936856486981271620) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 15704342535) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 8412616117599299239990) (lf 4094009373) (lf 4094009373)) (node (lf 16577716441) (lf 747674510937079820) (lf 16577716441) (lf 16577716441)) (lf 3195149)) (node (node (lf 990879889489035404) (lf 14630469656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610177917086) (lf 828750302432985110) (lf 122610177917086) (lf 122610177917086)) (lf 3244351))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 1333122667058085896) (lf 900814488306286632) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 129207314784459) (lf 8191020976244990836744) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 828755801064947750) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 7527136367765052981292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 891787499989942280) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 882809987549134910) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 1026906483658555416) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356260897) (lf 128655075131446) (lf 35738356260897) (lf 35738356260897)) (node (lf 1108007568620961942) (lf 7453376395475658784780) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277079)) (node (node (lf 10671579287) (lf 981870486713860124) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 128656551526476) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7305793441184017317910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 105563922088092) (lf 100066027552796) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 7674737332057157451802) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 9059893259) (lf 352267) (lf 352267)) (node (lf 11068316686594672508940) (lf 1035933474257109032) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100344827939107644646129676) (lf 828750301493461000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943847) (lf 909818391173873702) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 13422362635) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 7231790286609372577804) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 936857581124190278) (lf 2105565) (lf 2105565))) (node (node (lf 10671579283) (lf 1026920777309929496) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 8486457142587358347328) (lf 1597507) (lf 1597507)) (node (lf 122610379350171) (lf 7231844334202947633172) (lf 122610379350171) (lf 122610379350171)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1876141) (lf 8486403079600620503068) (lf 1876141) (lf 1876141)) (node (lf 57729796874249) (lf 720652914045222924) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 792721502327144480) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293049477) (lf 126452897726488) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 981901273039798312) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 828755799051681800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723101360) (lf 891813893100847152) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8634112148975479734316) (lf 16711622839) (lf 16711622839)) (node (lf 121510599237781) (lf 7305604284502109274124) (lf 121510599237781) (lf 121510599237781)) (lf 3318163)) (node (node (lf 121506840682651) (lf 1053952271081603096) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 8633995070778330677320) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 7453367392674450538516) (lf 6241755165) (lf 6241755165)) (lf 3391789))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 127005875298467) (lf 8634058096983858167836) (lf 127005875298467) (lf 127005875298467)) (node (lf 972888033719779464) (lf 630578721601978376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411962027) (lf 882793494874718240) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 1105960) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1117018059967332392) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 7305766411889671651336) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 972886383511928902) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 16643981323) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 16577667223) (lf 7305703363693911605260) (lf 16577667223) (lf 16577667223)) (lf 3326221)) (node (node (lf 4228128799) (lf 15435874328) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 9150620998433449492552) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 7969714098252183502870) (lf 7181492323) (lf 7181492323)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783114616842) (lf 1026915279751708712) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8043708269824413548682) (lf 6493929528659879837704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 8781442903887011250214) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574581133446) (lf 1053936877918584843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132547092496) (lf 8412580083304722071596) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1513254010118275088) (lf 909801898499457032) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2039929) (lf 972881980096708670) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 116553870016536) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702560) (lf 7527172407557188288576) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 48933972287513) (lf 909804097522712588) (lf 48933972287513) (lf 48933972287513)) (lf 3490073)) (node (node (lf 14966579351) (lf 1053928081825529884) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 9150611993433217990732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604255219359170628) (lf 7674737329858134196246) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 8634112174264247173210) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 6494001599448057430048) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 9060024344) (lf 1400971) (lf 1400971)) (node (lf 11068532865974057410572) (lf 13422362664) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724082829) (lf 7674566185375712411656) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 972868785957175334) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 954875276826345483) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 8634031084182186917932) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 1071965570348154950) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1286173) (lf 954868679756480536) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 8634058116775067467840) (lf 13356277955) (lf 13356277955)) (node (lf 120410684874907) (lf 720657311219318804) (lf 120410684874907) (lf 120410684874907)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8412634117704157593628) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 91267317694502) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282128667113555558440) (lf 909828290536620064) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1117009263874179112) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 7231916385199915925512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 882802290967740464) (lf 958563) (lf 958563))) (node (node (lf 46731190542357) (lf 14630871130) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819194011) (lf 7527136373262611120182) (lf 12819194011) (lf 12819194011)) (node (lf 990910679573217428) (lf 7231844329804901122060) (lf 990910679573217428) (lf 990910679573217428)) (lf 3383707)) (node (node (lf 88521223348365) (lf 13690830872) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 8486457146985404858440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 891794097059708948) (lf 14832804045) (lf 14832804045)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3244399) (lf 1613957) (lf 1613957)) (node (lf 1035927981061849222) (lf 128653330300956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 6124985639985762959368) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 7674755349754201849888) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 125351036780555) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 7379517379178834346028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 7674728314962298044424) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 111063023288394) (lf 991351) (lf 991351))) (node (node (lf 10256632912558071889926) (lf 85764591550488) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953575583) (lf 8634031089679745056822) (lf 12953575583) (lf 12953575583)) (node (lf 16577716423) (lf 882806691430170636) (lf 16577716423) (lf 16577716423)) (lf 3260687)) (node (node (lf 6375596059) (lf 1053967664244621336) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 747680008495218710) (lf 15772459235) (lf 15772459235)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 900819985864507432) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 7674521149379438624776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941709) (lf 909828290939273254) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 1026920777309929483) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 14027432137) (lf 8191327221019652587528) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988130267224) (lf 8191246189211708604484) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48930482233353) (lf 128649974317080) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389089) (lf 8486403099391829803072) (lf 106115691389089) (lf 106115691389089)) (node (lf 1549304248486395928) (lf 6493929535256949604372) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3244315)) (node (node (lf 35736342749213) (lf 7379472334386467536924) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007083520195) (lf 8412697198885266473044) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676933) (lf 936831192845123606) (lf 15906676933) (lf 15906676933)) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 8412490002516081475612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007486173379) (lf 136353669906516) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900799099506311300) (lf 3539325) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 1053942375476805672) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1071957877524906022) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 918844284206678088) (lf 3288604689) (lf 3288604689)) (node (lf 1515669) (lf 8633977040986658373676) (lf 1515669) (lf 1515669)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 936856481612562500) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404368998033204142090) (lf 954857684640038936) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 141300197695665) (lf 8412634137495366893632) (lf 141300197695665) (lf 141300197695665)) (node (lf 136354006204616) (lf 675621314945531924) (lf 136354006204616) (lf 136354006204616)) (lf 3440925))) (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 8486367050803601473564) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 8191102054232423186464) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 116557292929048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 954875276826345512) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323589) (lf 828753600028393480) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936145) (lf 7453376411968333201450) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 1026932874287022156) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974708232082422267924) (lf 7231799293808627335180) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105537) (lf 1071975465952804952) (lf 2105537) (lf 2105537))) (node (node (lf 18143888187405) (lf 1053947873035026456) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 136352327729216) (lf 14161600707) (lf 14161600707)) (node (lf 999919527894007962) (lf 765693307493105684) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522857))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 8412670146501176623132) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013061) (lf 6124949611188743929864) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355938164705535475754) (lf 1071957877122252832) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253969) (lf 1035913685262712860) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 891813890416492552) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 972881985465417790) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752076954) (lf 7527172402059630149686) (lf 12752076954) (lf 12752076954)) (node (lf 14564352199) (lf 6494001588452941152268) (lf 14564352199) (lf 14564352199)) (lf 3293449)) (node (node (lf 990879889489084564) (lf 14227767320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 125357748158536) (lf 117111747289283) (lf 117111747289283)) (node (lf 1576312102422429726) (lf 999880488116797460) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3359031))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 8634112140179386712092) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 7453151213295266594824) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742821) (lf 972865487422292000) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 900814488306286603) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 8633895976193365557292) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 7674737322161552801800) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 122058139566174) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 954848888546885656) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 9150566945342316298294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999917878626533526) (lf 101164465848332) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162391)) (node (node (lf 10805829783) (lf 900805692213231644) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 8634058123372137234508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 936849887629803542) (lf 15504007331) (lf 15504007331)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 7084369465202851627036) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 909828290133966874) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 981890277923356712) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 6125039683181291503624) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 7674737338654227218470) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 981894678989979720) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 112161729380396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 6493920523659648335884) (lf 14295916739) (lf 14295916739)) (node (lf 761917) (lf 909835983359918150) (lf 761917) (lf 761917))) (node (node (lf 10537361555) (lf 1053936877918584856) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 8043735284817523802176) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12765570287955624935450) (lf 6125039689778361270292) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 15369347235) (lf 7822320292945868685340) (lf 15369347235) (lf 15369347235)) (node (lf 57729259970569) (lf 9150639028225121796196) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7674611234566125731872) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 196619) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 1035940071326973992) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 7969741112153366380552) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248690353) (lf 972870984980430890) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 136350985551916) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311307530389) (lf 675616916899020812) (lf 119311307530389) (lf 119311307530389)) (lf 3227907)) (node (node (lf 85837127663780156267462668) (lf 13422362648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 112163608428616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869853) (lf 7231979442191768993812) (lf 6241869853) (lf 6241869853)) (lf 3309867))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 119857237147676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972891882211819716) (lf 7305541231908302716936) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407546245347) (lf 855771897110446112) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647179) (lf 116553870016523) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 16643981352) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 999900281473581064) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 972885284000301124) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 15704580202) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8486403093894271664182) (lf 1564735) (lf 1564735)) (node (lf 14967054487) (lf 828755799320117260) (lf 14967054487) (lf 14967054487)) (lf 3244301)) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8486529204579442917448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 7231844335302459260950) (lf 1859683) (lf 1859683)) (lf 3277119))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 918828887084204072) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 666607518621007880) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693613) (lf 828759099599880230) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 7822284272944942678060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 8781541966586139164680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 7453376422963449479230) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346069) (lf 105557411561496) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 136351656640566) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108007568218308758) (lf 7674737324360576057356) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463)) (node (node (lf 12819095707) (lf 10469310492) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 136353133035596) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 7453367393773962166294) (lf 1876069) (lf 1876069)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 864779649745649808) (lf 8412535038512355262492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 8486529214475047567450) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 891797395594592282) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 85770966892555) (lf 614411) (lf 614411)) (node (lf 11068532865974057410602) (lf 1116998268757737512) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912724082885) (lf 7231844327605877866504) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 8781559997477323096102) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 116559775957036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 7305577262904345001996) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 8191327255104513048646) (lf 1941725) (lf 1941725))) (node (node (lf 14698143899) (lf 1053942375476805656) (lf 14698143899) (lf 14698143899)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 7305631310497920057364) (lf 121510733373595) (lf 121510733373595)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 15369347205) (lf 9150485866255372320796) (lf 15369347205) (lf 15369347205)) (node (lf 57730333745161) (lf 792710508083281932) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 855785095008075808) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112710479093893) (lf 128652189450264) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 14227767336) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 7305676339897124077576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153052362329948336) (lf 972878686393663536) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161240211) (lf 1053958868151468043) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 9150620983040286703660) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1117002666804314136) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853205) (lf 7674728321559367811092) (lf 14832853205) (lf 14832853205)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 5534689829625983565832) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 327691) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 855758702970912776) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 108864000032838) (lf 958565) (lf 958565))) (node (node (lf 30238650343447) (lf 1035953267681312868) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732417495893667069982) (lf 8486421108292781178934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967005383) (lf 7453277316283856453644) (lf 14967005383) (lf 14967005383)) (lf 3162383)) (node (node (lf 6375612447) (lf 15704342552) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 9150639012831959007304) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 720658410730946582) (lf 6913024067) (lf 6913024067)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 1035922479140667432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 828744803935240200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 855785095410728998) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 954863182198259723) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 8486367059599694495788) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 7969930263337716285448) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 7453376426261984362564) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143619751945) (lf 119852807553048) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 7822320312737077985344) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66526426865689) (lf 972854492306014220) (lf 66526426865689) (lf 66526426865689)) (lf 3522841)) (node (node (lf 14966841503) (lf 1116978477548240924) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 8634112166567665778764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382426180) (lf 8191246163922941165590) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 126459138850916) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 828753601639006240) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 2684551179) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 1026930672914726952) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849541) (lf 7969714090555602108424) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994831) (lf 1071947978162110502) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 981896874993221643) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 119858310889516) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640652350) (lf 972888577166475338) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888236565) (lf 981890277923356696) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867210) (lf 6494001592850987663380) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 25841275035683) (lf 8486421093999130017820) (lf 25841275035683) (lf 25841275035683)) (node (lf 110514274869385) (lf 5460866824533992112136) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757367775272) (lf 936849888300892192) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7526974222789667537028) (lf 10470088732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 14630469672) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 7305703361494888349704) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 7453376415266868084784) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 1026940568519524363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1556650) (lf 105565330604086) (lf 1556650) (lf 1556650)) (node (lf 972894631594852500) (lf 7305631306099873546252) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178761)) (node (node (lf 121506840682645) (lf 1026932871938015256) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 8634031099575349706824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 7674755343157132083220) (lf 14832803997) (lf 14832803997)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 136349911810076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 6493920521460625080328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 909815092638990368) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 126452897726504) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 7527091331768779194412) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7969876220142187741192) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 972891881070067792) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 774704900767711256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 14966907031) (lf 891813890684928012) (lf 14966907031) (lf 14966907031)) (lf 3293455)) (node (node (lf 4228112407) (lf 1117018059967332376) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 9150539935839179931724) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 828759098526138390) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234467) (lf 954863182198259752) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 7969669054559328321544) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 936849888703545382) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 1053942377691824182) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 972852293282758664) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775325369) (lf 891820485338775620) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573015638421438472) (lf 136347495235608) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 141300197744825) (lf 8633977051981774651456) (lf 141300197744825) (lf 141300197744825)) (node (lf 14564368585) (lf 828744804740546580) (lf 14564368585) (lf 14564368585)) (lf 3277083)) (node (node (lf 35736342749209) (lf 7527046286976412385308) (lf 35736342749209) (lf 35736342749209)) (node (lf 13893181639) (lf 8634058127770183745620) (lf 13893181639) (lf 13893181639)) (node (lf 129757741859012) (lf 972859989864153110) (lf 129757741859012) (lf 129757741859012)) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 8486276978811053899804) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503777987) (lf 8486529211176512684116) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 7969714100451206758426) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15771984035) (lf 1116992771199516712) (lf 15771984035) (lf 15771984035)) (node (lf 51132458688525) (lf 7305604282303086018568) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960551) (lf 7305793449980110340134) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 954873077803057159) (lf 5436088337) (lf 5436088337)) (node (lf 1507476) (lf 9150485875051465343020) (lf 1507476) (lf 1507476)) (node (lf 6107603027) (lf 5903624713299868942348) (lf 6107603027) (lf 6107603027)) (node (lf 140754200232120) (lf 972885278631592004) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10404368998033136959498) (lf 981879282806915096) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197695649) (lf 8486421113790339317824) (lf 141300197695649) (lf 141300197695649)) (node (lf 1794139) (lf 7231817312605183361044) (lf 1794139) (lf 1794139)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8633941003393546321948) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 136355146301546) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 747685506053357600) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 119852807421963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 981896874993221672) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 7231871349203642138632) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936113) (lf 7674737340853250474026) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812127763) (lf 1026932871938015243) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 125355869110316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726246480931749908) (lf 7305586270103599759372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075)) (node (node (lf 51129505521677) (lf 1116998268757737496) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (node (lf 1810525) (lf 792714905257377812) (lf 1810525) (lf 1810525)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8486457122796149047324) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 6493884492663606050824) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 7231979448788838760480) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 15301640232) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 909828288926007304) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 104465953521726) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 15436144742) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 7822320307239519846454) (lf 4362575917) (lf 4362575917)) (node (lf 14564352151) (lf 828753600296828940) (lf 14564352151) (lf 14564352151)) (lf 3326217)) (node (node (lf 990879889489084556) (lf 1053958868151468056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 126457259802696) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070927) (lf 1071938082557460500) (lf 14967070927) (lf 14967070927)) (lf 3408183))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 9150638988642703196188) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 7674512142180183867400) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 8781623044573571514400) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 918828887084204043) (lf 1302663) (lf 1302663)) (node (lf 26941055115281) (lf 9150404810258172526636) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125297862) (lf 7969885227341442498568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 130854232637544) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 981870486713761816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 125356540198966) (lf 1581121) (lf 1581121)) (node (lf 1108007568621060246) (lf 7453340366678639755276) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211543)) (node (node (lf 12819112095) (lf 918820090991149084) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 125358016593996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 972878684648833046) (lf 15772442819) (lf 15772442819)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 7379517370382741323804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 126458467762266) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 7305793443383040573466) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 12885426216) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 6272613635771236352008) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 7969885243834116915238) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 13422362631) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 8412634126500250615852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 828743704692031500) (lf 14295916691) (lf 14295916691)) (node (lf 1711431637323710524) (lf 8781560015069509140550) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120407060603027) (lf 981884780365135896) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231053472) (lf 116561118134336) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12765561280206010400794) (lf 6493974571253223391252) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 1876131) (lf 109961632350236) (lf 1876131) (lf 1876131)) (node (lf 57730333810761) (lf 74774643277832) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 828759099197227040) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479126669) (lf 1138712) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 1053954470104891432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 747672311913824264) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753462198480) (lf 855785096081817648) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161191059) (lf 14228217940) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 8634103141776224976940) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 117112149942421) (lf 828747003226963980) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 88521223397525) (lf 1026930672914726936) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8412634141893413404744) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 855765300040679444) (lf 6241820749) (lf 6241820749)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 8412697168098940895260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7969930299079227113608) (lf 7453115184498247565320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900137643) (lf 7305793446681575456800) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385055) (lf 119852807553035) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1035953265466703912) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 101164197412872) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 107764488405060) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 15704342539) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 9150485880549023481910) (lf 4362592311) (lf 4362592311)) (node (lf 16577667271) (lf 7453250294686092181516) (lf 16577667271) (lf 16577667271)) (lf 3260685)) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 8634103157169387765832) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 7305631311597431685142) (lf 6913040483) (lf 6913040483)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 981879282806915112) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 5903633718300100444168) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 7305703377987562766374) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 11543085067) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8043645201829859950636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525584) (lf 7674755336560062316552) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577781943) (lf 7674737351848366751806) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 109955994943512) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738221944865) (lf 8634103147273783115830) (lf 35738221944865) (lf 35738221944865)) (node (lf 1777753) (lf 891789699013197836) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 14966579355) (lf 1026906483658653724) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 7674728322658879438870) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 105563922088080) (lf 8633895967397272535068) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852103) (lf 8634103167064992415834) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 972862188887408666) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 1105931) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 918844280247222312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 7305631303900850290696) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943791) (lf 936839988938145830) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (node (lf 17181802716) (lf 972886378143219782) (lf 17181802716) (lf 17181802716))) (node (node (lf 14698111123) (lf 900825483422728216) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 7674566191972782178324) (lf 122610245066955) (lf 122610245066955)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1876101) (lf 8043699236229295472668) (lf 1876101) (lf 1876101)) (node (lf 99135754527527676485861384) (lf 101165808132128) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731139051561) (lf 882806692772347936) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552835717) (lf 954848891969896476) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1026937269984591912) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 765686710423339016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753461969072) (lf 101166881767472) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 945840594210685075) (lf 14630838362) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16711688377) (lf 9150638997438796218412) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 7969687071156861091852) (lf 121510330671253) (lf 121510330671253)) (lf 3449251)) (node (node (lf 121506572230805) (lf 954875276826345496) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 116561655005256) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853197) (lf 882786897804951572) (lf 14832853197) (lf 14832853197)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3506539) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 125354795368476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211803272) (lf 5682263782215928414216) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 129207851638955) (lf 8191246169420499304480) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 1138728) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1117021358502264872) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 7305793433487435923464) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 1071965575314260038) (lf 958549) (lf 958549))) (node (node (lf 84022336846697872777953286) (lf 1053967664244621323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575607) (lf 116560447045686) (lf 12953575607) (lf 12953575607)) (node (lf 14967005335) (lf 792710507210866700) (lf 14967005335) (lf 14967005335)) (lf 3211535)) (node (node (lf 2080595991) (lf 16643981336) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 828753600967917590) (lf 6913024035) (lf 6913024035)) (lf 3473729))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218878664867) (lf 1053936877918584872) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478226456714) (lf 7231799291609604079624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 882806693175001126) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 8633941012189639344172) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8191291192222633558024) (lf 14027448525) (lf 14027448525)) (node (lf 1693419988264583272) (lf 7674737355146901635140) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48930482233365) (lf 327704) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187618913386528) (lf 109964048269376) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526426767385) (lf 5903633724897170210836) (lf 66526426767385) (lf 66526426767385)) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 6715389547731715719196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113812943986883) (lf 9150639015030982262860) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134604257418583777348) (lf 891795196571336726) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 8043645193033766928412) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 128658162139236) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 7305658338692754096160) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 100064618266648) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1035937872303685672) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 8191075019440519381000) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411994799) (lf 7305703380186586021930) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7674638256168252833928) (lf 13691314252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 666609717644263436) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640521278) (lf 1071967769371410506) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236557) (lf 12885426200) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 125357211287616) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867162) (lf 828753600833699860) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 8633995046589074866204) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013063) (lf 5534653800828964536328) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 972878685319921696) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 10469212171) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 7969786148149640167432) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7674737344151785357360) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1556634) (lf 8412580088802280210486) (lf 1556634) (lf 1556634)) (node (lf 990909030104334484) (lf 7453205258689818394636) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211529)) (node (node (lf 121506840682637) (lf 1035940071326973976) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342723) (lf 9150539933640156676168) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832738461) (lf 909808495569223700) (lf 14832738461) (lf 14832738461)) (lf 3244337))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 8486529180390187106332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 828743704423596040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 936836690403262496) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 136348502523944) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 8043600165833586163756) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 882780300735184904) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 999913478834339920) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 864776894657298456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 119858981978166) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577716375) (lf 909828289194442764) (lf 16577716375) (lf 16577716375)) (lf 3326223)) (node (node (lf 6375596055) (lf 1053968763756265496) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 119860458373196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 792716004769005590) (lf 15369789603) (lf 15369789603)) (lf 3178821))) (node (node (node (lf 79791760605869320014209030) (lf 3441021) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 981884780365135912) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8191029983444245594120) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 972878685722574886) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 109962706092076) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 999873891047030792) (lf 14027432081) (lf 14027432081)) (node (lf 141303956054201) (lf 8781541999571487998020) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 864785690750451736) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 9150485886046581620800) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711885013) (lf 7305586274501646270484) (lf 16711885013) (lf 16711885013)) (lf 3326235)) (node (node (lf 35736342732825) (lf 7822194192156302082076) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486189767) (lf 125358553464916) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 999881587628425238) (lf 1892455) (lf 1892455)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p41834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac079509d8eb21d0403d475f8ebe035284dc5350b09426602f816f02b1425e3208460a12b0c2412b50938e82202a848c26708421cbe02f872ea11f1ccc1f9506382de418a846c75501a93fee7fd824aa117053429f50898b1227aa843c7410f7d42160b780ff04c20ad43ce508380be01042168078a0170db4178479d80be40c4419879d0492004c003900aa063017c3a2876d2061409e813824e8f9b21743e6508185160c0283fd02b0ef51cae00c80d50e561ca23d6c8330f5941f616686a0a0f721d483cc80709e11f8e43287e28fe31f443f847958f2a035283bc75701a91cc606a8731030141d62618f6781aa13c47b38754a0e70b343575071807e017c07f819d00f21d8c09e506f821e0c02836c3c31ea141ae8248204a03f087c80f506980be03dc051807920cf1d043a65065824e055a7f6c06b1fd909be049826e84d3414413487a310dd414636990508f430d1c17283768e6f1cdc3d0506380be03fc0e8820502ae4186815878e9fcb019c0258fe4a0bf20443e887528ea31eb44198750a0bb043c1538300a07b025c08782a72079416e43587d4a0b30b2412b50578dee4156387886910fa21ea3d1c8630f45414e06d80e7205d1be636985070aea16a437c4fed85923fb2828c6db0ded209643e882490d721b4435475d8eba035240ac87d1029413e3138f489fe304347f847638ec621dc39f504d89b203ca825c4e50b951cd608587349ffb01a40f88ffc8f4f21d43d3479990ca1e62824c78f0e8321943a0504180c6098482040838216020a823c36705e1411603080d52052057a821c11b042d02160258084a08300fc03b474b90ee1d2a7facff505d940fe443871e9e971b4c7ef88878e1e3d2c443503d80a602ea3d4c8770f51409e8138798a06b018c81a5021839e067c06a80a50f2b1d5443a87488e6b025c02480ba8e671fc406a87350ebd1c9e3ca879d0e4e1ccc39e87ef204140ee3ac80d48e5f03543aa87590e4e1cbc39e87eb2043408403d503990ca1faa81bc79d10661fba81ac21d049540ce1cc83f4a06301dc0028156a05f012c041502d813a134c0795025a04a0352815c8650ed140a63b4902790ca1d62812c75b1f26055a3e0c7330f81408e7af86b4a04300241f74ff1812e06ec7f8476590ea1d927f9c07701aa3fcc39e501f85aa01ac18b82568efb21743be501d88720f8a3c5d0150f15401e8038794a037075c0ab501985aa0cb280bc8750f291de643b8778a02b21d43f347fb81aa1cc63bc872b90ee1d5a005c1830ef21df439587310eae1fec06a800b08b9404e3be885d0ff540463c58206a01f036c180500d8256059a3b5c76b10ba1e6a805c15700ee40263b2900790ea1cf2802c13d0f1b1e34801c8770ec53e1e04e8f86a0031ccc3ce4fff9116214643e88509ffb0c640b34ffb8f3a0354399875c9ff311240444ff7843a09227fac0d50f763fce43a87549fe3014405d4fef80d60b547f6c21f04ad022603380889fd70ccc3814fe980d60b5410f82589fcf1b6c38e8f350de93d660278f589fcb044c0414f398db63ce27f1c3cb0e7316ec29c4227844e1b4237cc52310361be439c88709fc302bc25d473b90ce1cec4438fdf8db61c7a7eec11b04293f6e3758723066a1c127ecc7210e013f5e7c480389fab088402982389f9f14242bf8fce9fa71b8c38f4fd18a1216f47e7c14d0a751f1644487c48e6f1cdc3ea4fcd8da61be27e5c67b1f9316dc38b4fc78b7e3f1633d87169f870ccc183481790da205a411c82311121e023b9c7390ee5204e4098fc19112208a7dfc11906013ef61c78fbb85fe0be40794fb9806600d42f54fb784520b4c1444fb5859e0a227d9c5bb0cfe0f5c2584fb18cea16dc23584b0861f1b8c1a7830e9f5f007c01a83e09f5b08841a14fab867e0d0c7d4c09b04420b441444fa78aba155409b4fa580ce0454041456b874615aa7d1c09d09b60e8c23d4bdd954a2f7431a8bd89f433e8467a841919cd3e867cc8cf9083a33927cfc2ed0f2a21d43dd4f9d81b6037c2e54f9b81be03bc1084f99885e105c6754f9780da1bb4205408580ce044c04240018012001400084c1082e0fb40ac8f958fda3e4e42e876a9f23026c1a14f8f81ca03ac01c4f8d8daa17dc7c5c70f107a21b443f4f8984461b427c3c4dd08f53e1637487009f07019c08d844b01093e0635786b9059a3dfe27280f29efb1b2c36785669ef7044c7bcc1e504213dde0898f7580ce020a7b9c11300ce1124042482d90ea20b27b8c12b02a1086606c80e70429084e10c80db04253dbe34187169edb03b410a4f6b80ce04540434f6989d61f9c7b3c875100d15ae04e84db08e515962b586cd0ac93d960f482109ec7159c2b286ed1ec13d5e04e839d1ead3d8626a806d08720e6c2054f5f83d23d7626b85ca9eb7019c26a844108153d660338117088e02127abc49509a611ca7aac5130a2a3d427a9c70f06e221ec43e87d29ea308dc11780389e9f16fc38b4f4d8e1e208c7a5c88910f13d2636986f70be23d1e434883b90fa20ea7a2c2951e871c3c3db886311013d0636681eb03da0caa79fc5ab08b6163a79ec149060d3cee30b8f289e731bdc79bc71d1e6b219c799c889110d3cc609a81989e5f1b3c36686210c360b5c12b4f2d8da61b7c37c4f2b8a1a143c01c4f29844a0b3c12f4f27848a09a237ac6d30de9) (q (ReplayFast.packedGroup 6 0xe2438b517589aa102a8b9c3850e2d45c6165811906fe0c028b7c443010d45b62618836a2d701a40f880f2a2d300f4213848b22cf01e48b2d0670149458e218807922c31d1c8afc81109e145760f98166a2b719d432f51598cea3d3a897c671225d455e34a865ca2ab3ff48a9c01f1ee945462ed85fca29f0b3418050cf80d2433a355c6ad0d561c5a8a6c0f10a05452e2c38186a29316ec38b514786b603ca8a2c2cb03ea42528a1c1f51efd45062f0865ea27f15f42848fe2a27b0e541f6513b8d2a03ca89cc6910fa21e7a877c1f100d243ba89bd0c507c941ae01e819f20d544d6125801707dd44ce19286d0a2630ad430186909eff0b647bf512f8bb6197a896d003027d44ae338865ea22f4124103413da22e04f2894c48b0149449e26a8502a24b1cf482051238222070425480bca243011c09e511f87360f8288ec03707c5446e7c48238a23300241f65061840e41840ac4f9f856a180c7cf824aa22f1d943b05011906e4042802d005040d44560ac907f0305444e3a0807aa223138c1cd840aa153040421890a8a21f01347ba44ef906e13ba886c60522170e541f7510983e24032883c2d9220b138c079510389f61ae2880c4410eb543fe3cc880aa1fb3e2c2fa50fb8cfe3d3a87cc765203543d609381cf21ea1d2287bc111094e02fa87ac777030143ce08d8210a1ab1c3c3ed8372a18b0e841cf86d0a167014c15684af017d42be0ed8836a15701dc804901aa153131427650a585b20d92383c7210e0d42660258f74a12f046c28150918e8a42363e082f0a10b05bc80d50718de20ca281bd03707dd1d660358758801702540054ffb80c63fea813c063204d408607c9020a0d302548485033856a4292393c0650e4d40be08190b2a017130c2784f99856e402a7c8c095212d222616090ae910b13248194883824a41c243ec08f20d121ee04c8f9090ef074486a487580da4312436c1d1213121960e8908490c713048544861811e42aa42fc4311f3101ee02f807a80ef017c03b407d80be01f203cc05f00f101fe02f807e8be71b542f945f58daa17d20c0c091030109260318248814f023c0534271812609c20c1c0910305061e048818687e301941f843ef80ca0fba051c08f0145117e04a845e87db01941f643f580ca0fd21f9c06507e506160488184849b018c126425180c60942125c0630495093e031824e82bf01840af415980c205620adc06102b50576030815c82af01840ab445d812a1172052c08f014902a604780a88a4b1b5c29245298dae14a2293c6d70a4d148e36b852284eb024c13a4461812a118237bc6d30ded1bee36986fa8a431b5c2904273812609ca2fbc6d50bed17be36a85ee8be31b542f8485d80d240ba3e4c86d0f911dc64368770907b21b441e485990fa21ea400c87d10011ece43e87b28f0721f43c1401990ca0062425c865109520de43a908c8feb21d442c47dd90ea1fd23edc7dd0fb51ee63ee87b88f4b1f743d247898fba1e223bac7dd0ee920ae41b882a903720dc40d4805906e20123f9c8370fe51e1e41b878690ab218c42a484990c62122401c863100520fe431883e909f22244274845911221123e8c7d110c121363e8884c906b1f4441a48218fa22082408c7d110211f963e887e4906720cc42f483190ba20c23c8c85d0f211ca643b87288fc321dc3f0470f910a1c3a440c8830e1d21ee43d870e90f321e4387487f91021c3a396c87f0e1d006639680188e531ca400c506b81fe017c8354ff780c63fda80dc12700c2406a874c1cf21d1416603590589f9f16f47e74fb781363eda7dac09b1f6911ce04e84728183025c06040bf812e02fa79dc06b1e75095e035825688eb027423a4479813a11e212fc06b04bd096e035825a84b301ac12c425d80d60972144c09b0511102e036840a82cf01a40b340bd812e02f205dc0970175021e03380869e630264798419981320662878c6e71fb13dae0268f6a9ee7013c7b94f2980d63ca2877c2d9209943b60bd8206a0d741ac03b50eb83ca4036034900ca1d30244092819d0301439e2f380388f6f218c3db504182024102872c06903ca059a871c5811f0941960ec806306164192277c80709dd438681587caa1bf172c86ec5110b45436e33b82ae8f9f20cc3e750d98e260e2a3ffc7d10ffd435e27d84b08eef21d43bb50d5824605a40ab50d3806a0f9a868c09903de4252867c1e501e5433610f8238a19710042b450c985a61a823adc067009a021a06ac75b01a9020e024806701053dde0268f76a18f01347d250c5823a13540795095823a1da626b80f28117013c045475980be035402f875910ca1da484a8156a187024c82250a3a02a1cf23aac0d521461d52860c7790fd11d5e06a87f70ead425e1cc90969e731b4c79c5027a04e03527fbc2bb1fed42fe08e90baa17b1fa43fbc8770fed42ee04d82c701e511de04e8476a173017c06a875510ea1cf403d80071ff542de17e80f2a0f70464108502981aa40a40ac47eb81aa1d543ac887510ca1cf43f5807900120fb223dc09d08f51f9e83d87e6a16b01ac16480f2a167109c27550af83b2024485750b186161e72857c127215b0c2c822509fa13e11ea855c03d014d424608084c72121429e25f805f0732429a854c05f214f106c1f750a5820213343029090a13b427406a50a390ea428640384eca13f) (ReplayFast.packedGroup 6 0x444e889880a8f5f01243d74ff9809e3fe2719c4e30815389e71982611c4d4ce607780df042d4cde34e85e10c354cd606f80dd0d414cce1ce8472a6630ae407d903aa65f089c12b47fd88be1a4441987fca65b02ec7a780bea65716240c3475185661d42994c06103be1d72993c37b06794c9628983ab0da14c8e2cc856aa6430aec12846b780b20f8c1f3853508a91ace35987110d6d46760ee815ea27316dc231919ca22b075c093819d02d244523d7c10b010d0b9e0328607012a190410e82e72272092a173c2e704e21ebc3e8869085cf0b9c96dd2db0d214c7e8eb86faa63b205c3ea531b8da24c6626f8651075611d298bc85510514c560358259005e03ca989c869107617ba411c82303554c46284930f8de21b42986c5d10bdd4c2e0f3926ea6130edc90a451d8d8a14742fa530788d612e2982c5d90bf948862fe805b24414c0e3788562a6031a0c05c82aea5ff0f0c1ea8038a1a7007c86952fd8cda0d1c172829aa5f70d3c94352f980aa03028a0c09d0136450297bcca51cee105473c52f58d0e182a979ce6b1cf6190474252f1848a3a0a803c6e725d53abe803807a9bbb3774736830b1d5d4bbe3748702a5db16043824d2b813a02642dc85a09a4b4bb4695847f1a494bb624184851bdd41ae0e7906aa5d71c8c38152e98b7e12da973c6850e394b9642c92e390d21bea970c09701360bec96452df8e2a0aba96ec097013216f40a681c8a1971bb486552db90661d7296cd1c50e594b5e2e885f0a5ab1cb443591e6a5a7141c29152d1813a02642da92cca59f116c32452cd8a16168a965c03d00ed4b2633e82aea58f215432251dba3b61912443c8870e394b1604e809921b94b0e01e807920ce2182382c6e90e09487e90f8520a0ab1b4c82a4d4183423502960c2cf044a096295fd083257b40240ab52bb85924aba95cc055017d4ade55b8aa5076a2a6295ac6690d0e21644459296a5671b441148342a563024c159875ca55f087c12c52ad898e0e641fa90bd08c14aae08c838306014aa626583990c0e0fd2953c60707e54a960939028a54711d423d85b724754a8604a84c9106d4a7e1338e82a53b0b040f0903aa53703ec0828c42a53305cc0ae52978dc21c7294ac1192527079c079529182324a3e0f480f2a51b19c432c528b8c5a3c9474d86071e2d4a267a386f6a50f0d1c1b952858a26156c1d386d08d8701a436151e38a22478a492c5d10be9245602d9136920b245448283b7124924561dc83b312294a0e241847f1a25467e8cf83eca503346c0b98d02a4ff198433a84728d8701b42b243158236043468c430d861a1b0c18a527d807a120c052527b8b1211723a8c28d01461d4413752798c2e097a93bc77d0e9e029293ac2cb06c949ce84984eca4e3040c25f9028a4df026c16880f2a4db3e8c2b5926b8cea196a934cf571a2d1d8e215851f0ec601e2933c123024e34123b1c763027d4996255867d017d498e394873ea0530184814418183ae060483f8158a4c30874137525f80b600e292ec5e324b71bbc3685259899e18041f7525781e2037c12c8021010d48c626d9230a4ab1914929c34d24a309b419e524f8556493608780bea4970e340de8716a4930d5c19e52478b7e02e40e552459e661c6a921c5cf0be149064228838a47f1c8c38b523d8e421c0a91dc5110b3d48e617d83909fc7142c7f1523785a20d9291ac50b0a7148ce3388716a4630e8c205522f8cfa1c5a916c1e3208548ae90f852887d319e435c43df87be008c1f452298cf2489e3908716a44b044405f522380aa1284910c39d07c1487e40d8880a43b200c249521b8b6a142c29d51c98cca472290cc281242f06441a15215902a20ec2f786c50a41484e2d783b90925484633c8716a41f142c29f520d86f60cfa905c5b7017248260c881c8a3f716dc36d85db08d616748fd8658a40f0f5c29f520585ae1a82901c6f10ad94806378832aa3ff0f448fec5090a7947ee34285c30e350c461a78310a3f321fc42a8648a3ef1b3c2fe805b073e0f828fac5090a7547ce1408342a3e3176c32c51ef869a47b60c8833ea3d716dc235859ca3d30d3419f51e78db63f328f2c5b923c706442cf51e18e4a1c5a8efc14b0a7d47762ef85dd0071476e4278878a3b3142c2ce50b785ee42da8e0c5a92381475e82d8372a3ab0d341b951d38502196a8e8c2fb0d71415682a86f4a39f0a0419e51cd8b063f628e5c2210511472604a80932385471e4358852a38b21ac7e651c38ba219228e0c5070b1d46fe03187ef2072400481d800f049546f604a84cb106d46ee04b810d01e546e62db85a2a36f015405e51b58e961fa28d9c267073210848d8c3ef214601ea8d7c1e902361da28d6c061110a3e540af51ab856e0db41aa51a980820404133842d00f5469e2f08658a34b0adc1b6875d0f9e0d528d1c0fb090a011405351a1808210541f7919fa14601e28cec5c70a2216728cdc683097146663008690a32f164c2e5519583d6059a8c9c1dd0616055a8c8c0fd008a122c05346a38d461c5a8c7c1e506fe085a8c6c1e7042d462e225875aa1cf17a487351898c1a184c36851878bd61b428c2c0970391460e2de8716a3030e9c1d286d0a2f73fc40dd8051055645ea8bfc7f107d91cc604982bd0e61401e803824aa2fb0c2c832876b049145ee8919177042545e686283e0a2ef))) (q (ReplayFast.packedGroup 6 0x219a292ce8f120a2544033892d0ae2188c292928b99ba104c67e452580d624144a8892d0ae2019c3118cad00d231f467d8e8f081a01b4015801b075e0f849458fa10df621a443388151e66149428286c10ad21bc49e3871ea51711f4033849519e201ac0338cad19fa4e2c30289468c4724144a8892d0ae23a3c206806d00d600ac00d841b08424e0c1f283e10cfe4ec479089470946188c9455383884210547834e8f920a254403680671d1e4f4c49685712706339c77c93d9885a3c5a9e9d3cb27a54f5e47b93d58de20cba9e9cc6b27a614cc747806d00ce335c45593d712820ed448f867b27a94f5e455853300da019c33c93d5a75a478464b890103fe053445e53d380da019c9e9936b19cd4f4e747840d01d60364036936b1df2109c7888503279316ec28485389dbf103484d4e8f920a2544635840d1d1e24b42b8909b120a25440368f171dbe18b44a34e8f98d624144a88e8f00da14d41eb89410c663c5c9b5c90527914da61858eee9d1f103407580d90056006c28183e10a6a3a3c9b486f10dda4d7a747c06d00d63a3c9b58e8ca7a34f4421884331e2d4f4678884351e254f3e63184331b7531ae635806d1b7624144a893cd8c5a18cc4a38dc5a7322502635c40d01d603640358c6b083610542108dc11b6e36846e285031c4a11f424a84a31b7e4e2c4a386070c46371a9e5c8ab00ea234a9e3c30b11ed31ae482806718d6019c9e3841d18d94f26455857712a14f1e0338c69278e4df463353c7881a03ac06c850308fa019c2c285bb240e142429f849518ca019c0358c5b00da318c636938b0c0a25544ac53c58d0a01b403586010c3e256431c88dca787104c66d53c19c4a188a670cd01082633829dfc5d10cca17c24aac62d0c6625529dec6cf0d9615a29ddc02700363d3c0a85021812240829dcd1bd0e794ede2e785eea76b0b0485853b38dda4da29d8c40d01d6036420a841f1e0e3c84791850308fa12549c58f1c9dbf01b478a86ed1dbd4ebe2818e25042e128c8f053ada3c24ea26bcc05d1af207447f9538b8732131c07580e70bfe172c2c3938b07e9188e35287168c3f188c365861ea75716ec8fa53a981ce4e9e06c8216a74b36a46d5c4211b554e8e9d1842d082a3b529d1cec908423b3a9d0c4151d953816036806b1cf2099476a4d339a6638140d08d3c9a6706940ce8d32a73f1d940ab539d9bd605bc727539b80da01a46e7816b1b29481e28485bb240d4e66376934aa72f1b6c38d539588d619629c9c5990b954e4634180b909754e0e2069382a71f1c5c9c6c02b003619ec33c83e2a71742f422e53898b7a422a9c3c0eb00564de29c2c39908b94a960eb92a4a70724142c253818b6a1c5a641cc4118b230f40cf8c569883310462181a1190531060d2819d18814de633d867108e93a669b68cc4920b4d7474c89051156160448880e701b2085c9bc937526f605a49be830526ff01b40338cc50832333a9bec06d00ce31b420c8c62a363005c00391b0a6f701b403480671902106463c537980da01a4219841b26ef37dc0b78e58a6eb01b40338ca10832325a391c72325dd4dce33c85fca6e30ef43f0873ea6df19b42fb4d9180d2019c6c8536d8836109c76453658e7a4bae80a83ec866b1bac19a92eaa6bb1ba467b4e99a6e22414274806d00ce4dbc9ae937326da01ac9b28e98a6e74db4033935d19f54dc69b6890526ba01b40338cfb08363c529b7c45511914d36375833326994db648284e900da019c374845526cd46861ca91a0a6d701b40358067082e10c46545087a10e0bb29b3c8ab26d24d9a76fc0eb01ce01b40348edf0b954da603680690a1215a29b3c92d0ae624429b2c2651e454d7e47b8947048a234a482c9050d864d7607580e700da01a42e586e91dbf14442b44c7f999605c463a4905915616044828c7e9b2335f46c88c5f00d2019c72bc16918e936460348d7d00ce324a6becd9102de05d46be4d919b2205ac6e54e5184a21dac0af4df59e9e23126f2cc7b02d2319a482c0eb01ce172c2bf854b1bca48f437f8df51f9601b4035802b00360f8472b8edf1cbe39547288e2326be181448489172696241276fc06d00d205bc9ae89109caf01b40338cf919ca336c20989109beb03ac06c85031c4a3f226f2c0e70a96036410b8cf7866e48f264fc16b1bc931fe07380d91cae4d9445585811bea395c37f8067193e33dc63f8e251cd314cc38b4e579bea160407580d91dbe140c71287212291389607580d91bff19ec2814df58dd248f42c088ab00ce03ac06c802700361bfc9b48c9f19ee31fc2818fc702a1327e0368c9f02de38947348e570842232264fc06d00d237fc6fa8421122131fe034806718fe4d9c64f536981ce03649b2536782d231aa9b2c337042d4d8e1b887db11214d862dc8191038935e6036806b00d205bc0ba8d791afe18146c24d8182de05d46c0535f9ca210b472f535d9be610846fd535b89461c5a9acc7170b7a16fc1f0535780da01ac21082651d194d5664682631921386e13282671c35389603580671c4a327c1328e68a6a70a7418053518b721c5a9a7cda718ba09946ce534d80d601a4196534b80da01ac9a4c5d90c414d1e3a187ed08360fb40048078a68b195432b861aa357074c8d55343856a46fa9a0c2b51ff51c9e393824aa67f0e5420883eca67b0b0c125533b89d6) (q (ReplayFast.packedGroup 6 0x11f46628cb519d216ec2df85b7094606646998895116e352421683b11aa61d346708d6e9aa705d407f803f00da01a402e874100ee37dc00cd02b024621dc11f80189a9301b40348d691bd6383c87a8ce099d311f40ba80ff007e01b402e87170d561a94674842d04ca01dc39e873f0e9633846a98d711ad20ad424a91bd1ad533a60ba803f1ade3b046709067208132d607580d9081a389428184a7093612a40ba80ff007e01b402e87170d561a9465a82c319d210b41328ef5277201da674c2c302ea03fc036805d1e1a3b048de9124998b03ac06c840d0a063184036852500d633146a484a71d0e10b47484cc581d60364281847d02ea03fc01f81a519c21d3c3c88206996b3bfc2168f1a98c3019c036806918f214946628c61192e0744091816902b240ac3c78767081a33a46728107040e066c0d28c4d00ce01b406c801b01760a2c7028dbf19693816033806d00d231e40e8812302d205643b387a900d632a415d926099d3019c0368c9701d603642818ce91c0a010c0238c4d094e335a702c47d0e96019c036806918f2048c0358ca900ba338462684a719ae126c6df8ce3196a0e5c6764ce1834a33826dfc0d900360a8c05d4ce988fa400c3a5806700da01a463c8c9702d2048c0cd8ce9189a129c8908cd699db024c10e872899d3010c670c0f901493186036806700d231e4091840d01d6036463093a9070e338467285031c4a3d3a670d3a900ce01b40348c7906f6334c0ee806b19520e0c65e82b5061631840848ce1208a22240478c8703623132670c06700da03ac07384c3097e33a467185cb0b224e1c9d64c6181ce03641084c57870e4ea246fc485014922160b488aa8a4b103407580d900da019c29293d3110a237c70285031c4a315c631806700da33ac0358ca91b7e1a94676860300da01ac30f894698af103471280eb01b2140c035806900ce13349a18c61194e31dc66f8c5703be32549be8cbb0d5a1aa49dd8ce10afe4f129bec60504c60ad408291bf07ea004400b9340a687103407580d90a0638940358067082631b465793430d4a36fa9a1c06d00d6019c30f8ce10c0e251a969c585253716ec77ec5090a7d371e03680671b8d381644288df00da019c7348e0519ad39a66bf8cdf081e33e2702cce5084a33aa6e3c62319893706036806b0dda1882658c2b5196136a6034806718ee103c63d4d7f88324f0a658c2bb196131ae63b84131901237e6bf8c6b085a237c0368da91b76315c72c4da998d610b446f806d00d236a46fb4dbf9cd24eea6d8c30b10c9369e29985849b4b1bb42b64d7f98d610b421388df081a01b47128f1298d7237c442806d18d635e677b84331df931ae036888511be36c40358e8700d237ac2068e251dfa099444d816f18ae393a633c6792609237e2108415110a237c1828db698cb05bc6f84c57a7ba4eb246fc06d274522169e9840d01d60364015801b18d622141f0853511be106c21085031b81237e033840d0056006c1f0853501d603649be850318cd221646f83051afe1494635840d110a1084442847d099a01ac0348dc11b4236149c684a3092a129c0ef8dbf1a3e02541cc803d01ee315c1fa92a91b8e1aa46d38261056a35e49d68d9a98af03dc04a806b1b4203a402e80290fd240e43fb874b2076117c43082bb0c7e0a2c1448da4910b019c23e84cd01ce01ac02e802718ce316c9c684a3092a129c632839918da181444287e90fee11742c3858918ae06649d681ca9aff31ac033841b083231b2635c06d00ce35fc63593cf1b7131ae46f93d3081a00ac00d853518d60f826d5c06d00d21b3c365856c9aff10349c688df27a603ac06c8503094631ac03680691afe019c63193ad1b2a36a60b788aa99df1c5c642c6ff0b0931ae84d86ff19dd237e206806d00d6019c6358da9271a32146628e050e2e1c843528ed511be187c9694c859b5210349d28c6b00ce14946d58c5f00ce00ac00d83e1092a331c253847d199e0e64033806918ea077c0358ca5099a039c02e80270c0a22143f487f708ba161c2c48c8503321aac0d78cb92536098c9a14dab881a00ac00d93a507c24f4c6d58cef0e4216129d2c06727a601b429a93a518bd36a60338da927c24f7c66453e19b52106c9bf4da980ce01b46628ed108663b52635c40d27a601b4389853127c64f846358da8a7c7019c298871318d6317a9f0c40d0056006c9e9853107c2128c20d93df88423b82764d3df198a10ac76453df883e104466153dd81ce03640de8210a7b7040413082b527b320dc814873d000a01da9e9c525279b170c36153cb883a10a466b53c7a78e3be421a8efca78f10ac9ec53c1882a108420f8f06a767107c20d84211e414ec610e8ffaa06b0aec81a538383ba42c29b5c73b20a131ae015801b18d54b4e31688dca48b33ac2088cde99df14d49dd85351d1d3146677848518a13b7e2d492d29d1f00ac00d83e50cfe0f82635c3e507c219fc9dd4525a7963a3c9228947120a2544316852518d6103403580671dbe32bc66f8607081e16146808cf90a664f02922cc6b1d1e14949e5890512a21034036806b00ce187c76f85850a664f3466f840f278233e2311cccf0826330a292ce8f0a4a182620d8421083e18249d889468c1301ac3048e9a8a4b1494482895100ce4ecc4a3862d26d633f2304c90512a2182430386f5248a) (ReplayFast.packedGroup 6 0x19c2bf8e691b82229471288b30bfa22c41db862919bd22162d485070a410066659840d00ba006410c852501d603640358067110a22ac0b58ccd126615fc6428cab191a326c302895912aa0f5c2814cab8a6210349c693ac990b05ac206806d00d6187c655938d190932ae0338c570d4a326a642c16b081a24cc2988716926700ac00d83e507c23a3c642939900d6019c66689330c0a32ac6628c8c926724cc09d8df4999b019c67c8cc5194122164428524998f1c6c79a8fcc9967149444282190832106c206805d003232cc9ba80e701b2019c015801b0422315c66383e107c614c438b8681017e314a663c5bf271d32ce10c805d003232cc298840d198e315c9c74cc788364dd2659c40d08363a3c015809f1966006c1f0849d081a33ba659c40d0056006c1f084e901ce036465985bf04224dd2659c02b00360f8474784b6993f16640cc4c7583a204148144c6186f20d9244fc12320821cf43b2886c912f105478248778b124452304c1a5033a34da02ec219279a182402e4623881a03ac073806d00d200ac00d856510ee0f8490d85ca80bb1494311805c90ef01b403485652756170c482892d0ae22542311c16d11550176455806704324a2c033852502d2327400c840d01ce0364015801b0422085c1c39359081a4e3200cc525027200646c8806704321034034805d18ea105420d8de10c46327a02ec525003205ac6e38067003214940b5840d02723644311805d1991188e07580e701b24eba02ec0190a4a05ac9bf401980ce006402e937f199108fe1a6936a80bb0864033805d0032188a02ec52500ce01a400c8c75024601ac6528219081a01cc6248043047e11f424a84a3198e131c1cc805d0ece21dc0ef8ccd0d56333c9c58cb90c0a098c46e405d80d6019c65280e900ba00a43fb874b19da117c659863f05120a2c14e80a701f632e243bc01900ce14940348c750e53048c0ac423f881a03ac06c850280e703ac06c84a70a05006600c80731135006610c842108363b8403693a3081a086421080eb01b2006476d823d892a140a00cc2190842227c292806b1d06410475b80691bd2048c01f8077081a017404a84c7073208f43b391931d8e08fc721887703a20064120903a847f03ac06c837f0a06225c355423d80d237a40358e8301d2036402e872919da08fc11e8ea1204a0a740e881dd0602390c1bf8ec6913f0864210841b0a4a00fc20680eb01d20364036806b00d20174014873d0e7e1f743a593a31d0637a477081230a0611f424a84a71db63594263839908be029c676863f05160a2475043b183be056210cc06d18c2227c9d18c610a4a01a4036889f1bc605ac0358e79076200fc20680eb01b23b5421982651da24e34281847d0946129c6ae80f700ee1cfc3a580a50336478410c489f881a149463083b1198a227a674d28705d9227e44f8ce902d6349c6a4c37b2751349e674806d00d6349c7488f131d823bc415a810304c24e0a693c06d00d610cc9ab8e8d1d7e3bbc15a8101270533a6036806919d1331607580e701b2389410885030b7e4eb245bcd79084e10b4789489f87064ea244bc0e701b216fc10a43b198c2149403683b11c72225c718889f116e3964036840d01d6036421985031ca922de03688b71cb1227e0368139273600fc69e80f71a4e33143a680a3051601b40348dcf00d6387c07480d906020cc41bc889f06163922662c06d1a7a03dc0358e1f02724e6c01f8cc49a4f01b469e80691b9e048c0358e1f02724e6c01f80e901b234cc6a48e4903ba0b0418591930eda1f3c1aa836706020a2c14e8d271c55352607480d900da0de419d8e2b2102349e035806d1c3e087415d80f704de1eac662c74100ee099472c48978a4a31841d8806d027201ac70f8261112d22de219842d1caa129c7274897a736226a1d8cc6100da01a41d88897198a22dc0e88ce99be610cc6fb48b798c214940ba806d00d601a46748e8d1be63afc45b904099d33184292817501fe01b40358433040e1e3c3a08ce920823a42674c06d1d8133166628c610866225c292817501fe00fc674812303a24012674c06d00d237da662ccc5112e0ec4630852500da01ac0348ed11d1a37cc0918ce906ce0de49b4906299d304e4034806d1be6048c0ba80ff007e103407480d90056006c18092471e2610b49ab8ef700ee0f8439f851b2259331644b8c610a4a05d444c48b783a205d407f9116912f0ec4630852502ea03fc06c806d00d2006c0cd81a5033a225c6f98d6d1c26074405d828b207a01a40368df300d63a3475f8cc520820984858873d1dde1e9c19d92611d4d225e630806d00d210cc6fb8c61086601b40358e910a4a066c6308433116e069403688971add32d62db84b6912f3184292903d03a210cc0ba80ff00da331444b8ce9196a12fc7864897998a036400d80bd01ce009c0cc842700da12842cc8efb0986225c65a4ce9812602547528ebd067609848588eec998b01b415a82c105763ae419d8e9e996b036400d80bb05160744091817501fe00fc036805d106e41dc812873d0f5201dc820823f1b7e09bc74f48b7833a01b470a48958e96028a1d8c3b103a23184292806900da01ac6ec817501fe00fc20680eb01b2140c23e8df7085a09946f58077094e1cfc693874b19c10ec66308525007e103407580e701b201b401385031c4a)))) (q (q (ReplayFast.packedGroup 6 0x1b5c396883d1a814fde39086aea7eb187c3598d371fd92c3e3328b0ea7df03c406f93eea7e7174c3438642a7e304741804bf186ae0cfa597cb2f0cda19ac5884b2f965e19bc5f84b0f8cd2199c58753ef86024f4a9f6cf43053120160508881100a124a9f5d3eb148616cc5eb53eb8b5e16c451c53e980a602f29f3c34f06e54f962b892d8a7c7199c3328be6a7c3199c3328bf2a7bf3d1c37d52e3a42a4b8a9eec3ab0bd54f4e26984df0d694f4628c81970b3d4f3e2ba91c4a79b134c23a53c78c4e1bda9e2c66b00e54f0e1d184db08e94f06226804f08a94eee0cc8342a773199442c53b386c60cf29d7c6db0dc230aa9d6c33d03da06629d4c5d10cca4e967c585f0a71b036c9c64e059c0a1592567c6390c5a2b3a9d1c1ff13a14e6e04e8f2b0a7214ec1ce814500714e4e5e293918aee27429c7c0ef06c94e360cc80df006a11ea8efc5bb07b2477a9c5c019123123fe00c88fea70f0d3c9455383822e021a9bfc4fd01e5206e015881aa6fb144c01c51c38cca470a98bc6e3069e1c72743c6df0ded206e075847a8d7b206c42046bb9d0e1aec35e8649262e163a743c87923f23f047434f4d9e9a47029bdc3ab073a17f293cd27911194dd62b88bc8a6d31b3c3658562a6cf0f34982535986564d5e0f5813103314d1e43486f6a6871764373861aa67b1ba4992533b8072349e28a86d090bf349c42f48138a0e47044098520a66314540b19202a6571c4c35c53218cca2e7a989c13b0df14c1e0768216a5e31cec7e652a78ba61a1c325529d80b612ea94dc3cf09754a5642a888f0e394a2e8eb8f2ca4ff13ec1e68450a4f321ac828526583c603ca930c2fb18d548e642c886920a147ee2e891f18db63d228f1c8690de946ce16986b29213006448451958daa46528d6c2d30d61466621f861ea32f0914134421583c608528cac6650ba247e28c7c10326751ff626587fc85cf0acc173518d898e46ca8bec67523f541860ea90608e6307643984cc5820633124acc4df12b101ce3138072a2d3040c9a34e2782261d6a3a8c0fb0ea1386e70d8e26a25b023c99851298c5e4bc2892c10905e1448e031929ca1db03fc876512183de465a88bc1df235944562679198a2070b048be4f9f84c63e7a6a0c6651a81354e2748d52999b025c66650f58232463a840c56f26cd35fe2108d7ea0ff4f049e3506383b64caa802c5b7260d400e08892649f6f133c9534fb581fa44a27d0c2cb2529060609381809f3319ec8814f9181fa45a27bfc10720153d9e0828f989dff131c7c8488382ea220a43ec03d10f939a62dc8e68987f12fc61f493383de24ca77dc1ef193d33860218ce09deb16fc9c84eed8e4a48e2492c66512493b6e16b92789d8f0d3c7e94ebf83ea429275ec5b923c53ae609891949d4f07a47ee486181ee2182752c67323e13a8602891229d3f194c7db4e8f8c0e1c9a743c6c50b1d39a60c885a09c93037406f8289006e11d2715c4e51c4b0b4c07948f386760e3a340c68111e219cc47946818d0219dc4ab4e0f81220254282850b0b1e24e2703c21f04ad381698190ea9c0315f429c4dfb8c5619b49214df5859209723f5c7eb000600448cf4defa7560f8a6f5c21f04b5378e41b8de180220fb2126d1b10499376693f865a9b8f05bc9da4dbf82021c9a6d4d00900f136461bd918c9af30e0c4584727a3621c9a6b8c4e503ea172a6b5c21d264135a676d8ee70c823a826a0c3b9124918263048d411c0d25964e185ad12c9354e20d88b69a6f1bbc2ec861a9a4f349c7d04d2d86860a747d5485f9a4e33e442f8cfc9a4f4ecc9e84cef8de215741964ced87720edc54b4ccd80ce042c7bf4cc5886213c2659c76b02b932ae1108238991b142c2cf4c858da2431463dc5e5007131ae39286b4987f0e5c23f845c92b319549514955844a3ed2499c4dd272524160988ffc918b19d42f384690cb122ce33e83009163046410b48a58dda186a44cc1f106c9224e83f81868c470adc0848f668bdf015405d45258846122c07e84c11ed24cfa10cc66b0bdd01ce36e85cf26261bda02ec66b1e91006e303933c803301a429282190032006c02e841f084237f202ec06900ce04e463e84110c4631da00dc06900ce006410c840d003601746378cc511310176206842100d222946628dd4803701a400c82190a4a04e420681f90036105420d842100ba01cc44f88931bf601a4036806b1c4a1c5c3528d2d1bb6380430f81a50c0e2312449c0691126128c6f84073881a10542108069114a01cc6f848a58842106c449c0691bf501762068421083601a407580d90a0637ea00dc1f9003208642928139081a03ac06c806900ce00ac00d8893187e0694452850300ba0f8445e853103952296292801900d2019c4498c3f034a07e409c88bd113f16fc0e5489380ce00640348219112622669bd8c7a9127019c034840d00e631aa02ec0691b52105420d8dee8033086444c84150836108400c8f05081a3314292889902d6224c10c8421082a006402e81230272103407580d900d6140c94d8585120a394c74481df099a03fc44f90291d760b0c3548f0a9133149410c8019113205a420680671cd213a46628ccd0826325244cc01900ba0864292840d1132161448288a50b8636aa44cc13901ce036403380270036142429f85bd0b7616d41088899033202f462048a5881a) (q (ReplayFast.packedGroup 6 0x2c7a966c4df264a11ea27ac4f526fd441603691048ee31dc43ea48418b7a064496647f38afe43c221bc8410fe610da40cc191292d204e22d83b9110a204c40c817f10aa504c1a14b2fa18a0f8a587cb0f165d523e7e08838a8431ae48638450a7531b549d454178ace15a427085caa43b4874414531da63a14a29f2c6692841206e40d939983223eaa79bcf371f9941b607785029b830b943878f530f72315e1a692510529206e6e0881b046e523c6e08c5720da00a4015892d123e24dc4a6949908b6505c9cc8946a69b144c1fc83aca1c71c84871481b8b7e0f3433f84fb0962206c836d48f046e52447d59373031a41b26e0cdc118224d346e093e518ae2b2c5e48c030c7215c437d8869102a22141d994af17d54d366e0934d184d37069f28dc129ce08dca478c57157a2f0458e893717f218e433494910ae21bec4348867102a21447999483181e52bc5fc941f17be0ecc290850528a9539e6e0934d1825539628986d0a847134c23b4dc1a69a4f94a1194af1b814f3e22c84b09b8308dc62b8dc1176e2ad431c8585138a022403a857719f93706a5a86db291e4f3c2b891c5104e214c44694831f5605fc0c694c11b822fa29e7c6db175a3eac0bf94c1104e4f3c4d65423a7ca508ca57c72521f5508e9a68c5717da2f2c602845b07663eac0bf94a910254f9662b942329ca508c9f2894d28954f969a6942327ca52bc5e053e5a9ce1b6ca2585a90dae24044768911068e19a49f254e792a2512aa72c909289552be00c944b8cfe3eac0c68237291e52442fe83c71ea1508e9a6948f18ae507ca5a9423180a2c546018b8f0da60d1c43c884f256a3eac600818d1b81508ea5a8c57283e4d34a11944b184e2e8c5f58bc916564dd41d994aea8471b5c5e08b1d172a508c609544b98ae4d34a0f94e50dae52d4a478fab02fe0634a258bed17062c34a11c6db0ae2508aa25c45b0766530440988290ae221546e0944aa9cb1b5ca5a8b77175a2bfc1a388791f563f040bf94c0a9c73ccca414dc18bb21bb46e086d12937144c7a8458b9f82162a9a6d35d046e3eac0c5818d291e526c7a88029269a538aa4dc5132935538ea478039293203a41b2833ca9371ba4a4d86d0a9c3530ca6fc055039153761d78884a46f0d0c91b833ea9b7300c2d78beaa9b3087c31054d789ba11d2a6ac5d92995534e37694bca9a30b5c12b54cf88021152a66c2212915532e20088a4a56b4ad434385d324a952f62008620a83f507ca5e54c98d0a31aa7dec18b03663ef2a63c3b3284953161d98884a9472fb4a518c131e7e309aa61c1c50392043405f54c18a0e3cfaa5fc021006e0f82a5ecbd70b562fe2a5dc5d924b552e62e19426a96b52d433394b78cd22c32a5acbeb0cde2caaa56d4ad0c5a18bc54c54918bbe1774a4854a9a952275aa59c571296315d44d654af868e5092a56cbbb0c722ae2a55cfa30ac552a62b98bca8c4b1bb42e5855509ca1892a4dc18d0316064404c85df0bba3e3ca4d9490a94f16a460954a585ca0dc2a51cc130a0e3012a50cb570ae22d22a4fc5a91729204e2d48812a9335264a48548f813200bca334fe182363f8262bd08b07ba0f241eb85bd029a0c1c8c285fb045e1c5ca478c572921527636992d8a937172c6d5549981d20a22a4bd48d067e52560f381c4a11716f433c85fd0d9e422aa49c09901360d02a48c039031a519aa47d1850396071495c818d01b200e28c2c099230949c604a9270a91b07140e4810d042d522e16382888f1b0cf474f86d0827f04fc3c68206a9130e7423a54879f1e03842e554858bbe1b42a41c5d30d0e495494b5481a902199c3348b12a9032cdc3378bf6a8ff08341c75363a6c61c72a3ec5090afe14e2a3dc1f5067d4d9e33f9366a8f305fc2c75477875617f2a03d24906ae501aa3ac0510175391634286b094c329843368a089c8338d472287191c8151ce390869b0c3e0b243584b6596ca0d3c5ce54718dde1794368546f80a2043c05d546d982616b452e546b92aa0cf2a34c5bb016a0f6425d546786860cfc1688288a8cb19ec2dd91e0a8c718cc54454618a72517e1d79288a8bb0e74a2dc05907c5516636992d4a8af18dc4fa54558dda1b42a29c2e5158d514633286691409513e1b0833ca89b29742d98beca8974fcc612544989be1acaa23cb830b662882a22c5b313d9510e5f385b314ad51063778c84a87f16d4285943d80b6015c29f543b869e3d4aa1cc2e51ea550de1a792b49fff1a1c9f98fff252d4fde33c93f6a86b1bac36852618cfa4982a19cbf90b5a290a944c66525124c32a18c66d10b150ae2d8942a9fc316fc7f0542f90661fbaa16c5a9182150ae2d48a4ca82f1a1c37094171116501438e542980b60f92a0bc82510a24704a0b92a6a84f1a1c370871aa84b141c90f521587724852a11c34725b150861a38880a83f16a42d78bdea83b1bc4992541784da505aa0dc6e90da1506626f86aea82f05fc1a154158d0a1acaa09c26d238521164228866a3ab07e48ea504f8b9e1b7482753fd8d0a4ff2839d0730d7141f683e86b8a8231bbc196540f8dd23f62a06c7d50ee205f2a05c1191eda0c0290fc6d7243d502608786b2a80f2554194481d82fe06a23bac81d0eea05f2a02c34d0679500e2b88f2ca80313ec35753c78dba4f1a9ffc05301814ff616e86b2a7f715bc87853f98cce) (ReplayFast.packedGroup 6 0x554e16b8258a96352c45db4f378db63cda663c6db198d4f6e03193daa95352a46024eb7999e3adc1308e82831306240e155518de2349a48cc8c9122e18bc48c554f9ae2172c0f993d4a5d302e4974554d974a552e5c7857116ed3ad67628eb506da38fa3f5c0650fd555260b29202aa8f04bc3685545a72e39b41328cb8a33716fc8cd5543842e070aaa0c8d30c5e251aa9fc95111a623dc8948946aa7b53a491385b908e50c3e122830eaa7702b40e355398a32167a9cbc26304ce329293cd279272d54de1a1833d031642928a3c359228d4dd61a78f38930b26142b885751301261657e857713092ef69ba8bbd0aee271aa9ac3b71f15162e28385a90b1554ce376861caa63472c19e552b8ad245742b148e38032238aa88c1910b4553f606e80db06c9427e26f909ea7f30a2419e5399829a50929c9c6ef0c394ad61d78072990b4fe4442458b8b1621e25d5c7b90535206e1dc83b71755204e40d92b5102630842578c8529fa4e4c5f385ab273230329c9d13f272553f6a7e8c859026206c2579511273230342d58be70b4e307c593866912824ad46108fab0db63f34434886710a23ccca418c1d0a121bb48ef8c84aa23204c40d84af17fe16a46068191067e0d3495a8c210db6307c59386691f9a21a443388511e66520c38f871d183a170c34291e50d9a5442a84c5bd0a7512be25795092a1716f42b7814d23e9542625794fd9026206c95a8c2125ab2ffc2ba89d0a38b0d1c172943a895f206c40992b51842471460f8b270cd21b4c96a8347095e2e7a8e2c81310362ffc9cc8c0d256a308436d8c1f164e19a436991c5104e1cb41a38b9f1f5605fca60951917cd12be0a683070b7a1424a94853f23be08e4110833d264e0df40e584af1e9d4f3e5ab85a916bd435e3928fbb07213bf637686d118f7178c63d4d418cf60f2c86b48139a82204c2de93cf16560534565863520a221a441d8efd26dd53eea388038a79f204c2de881b029a4f3ca329528a79f3504409814d0cca174436d8f490c6a18cc7d581910b7a1b549e788691f9a15bc2a083af124a2a3c5388a9b107e0d1c1e594fd10fd4f3e409814d0b7a20ec4928efd875e3bf2409cd410db6204c60193cf13aa15d47e68869102a4e646088885077254645f553cf90262cac3368c031a821b549e7857513a94f3e5958ba3068e300c96a93992859204e6a086db279e204aa79cb150aea26229e7d48f25b32ad48e1c57512ed204e6a091c32a561b6ca858ab51026546455451c39a82470c33286db0daa54ac9e785a70b7e4b64a7994fb10260d1c58653cfaa5635048e186650db61b547e6886910762094a858fab2a1224940bf8633075e4f3c55a85a925aa0d1c53853cf971e2ddc9e794faaa5735048e186db2a55470e36d81910b720cfc1a1834d04da470aa97c6df291d54b61e2853eaa57542c55e55298a1247d429f857d2a4f016c1f19525806e08e26a0d2b51a823eac613951b029a16f42e889510a1214fc1d7805b0bea20e4799884f290630943768c84aa171994a85548f8ba21994a4752f18db64bc29efd3df0be1470e7e6886910ce214479991c31fbe11642e185a09d7b064475e85c9246d545e3329508aa0f15f48fa54a380b6446aa47c6351e914f3e33d84fb279e4702a09c36505b20b5430f4d4190364ad46a08c20a7cb10042264d41aa2e4ad461393e527323eac0bf951917da528ca478d40a7cb4ad46138b2d2a36545c36a8ba5068e504ca538c132a0e4f9443f85bf105620fc7d5892502fe0ebc1db91c11796116433d90d6aa4719ec25d5413a56a2cb45d283472a36064419f8343069a09b456682e528260dc2a90c7b30fa5547e28985e328a95476289925caa3719b43328b36aa331c947e35517a56a3012a8ad05f09d51af635e8884aa271f743a45511a5660d0c36789550c3929f631a8a7ca5af4b5c37d550f82120ae47fa550d8c4e18d4564550b8c6a542637a92d79e8e4b5aa83cc27165a2e94a838beca84b0ce418353fb87720edc5d653f98d7a249295ad35d10364fe4a8492b52a162ffa95ad3f9103653a45f39399181a16ac5938b9f068e307c33486d710f2438c4278bc5256a0ecc60e93fb284954269fc881b16ce54247e78bfeaa134fe440d8b27173e307c9cc8c0d28a65422a85c33329d554261a386690dae16a4a1d54f5869e0dc29fcd35d27f227545958ba329d22fac9cc8c1129ea3f3c60154f58daa0d1c33685ab0e5a205c42c87d30a0e0ee4a128527027205dc18392fb06662daa9fcd4e927323f3c9ae93f9163a2c344c48b15102615cc8718afea9df0ccc91e53f9a9ea507c332950929de438c9fc89bb175a0edc2b99424a9df1b54a0f866510fe20fc5eb90e329de2edaa7ad4f321c653d2a84d41f172a2f7c5fc9507868e4fe2a82c0d510621712a7ad4f5068e53ec2b98b76aa07100430f5501a8d60ca2a7fc34f16bd53f655485ab157953ee5ca8813170553e605a889ea13f027484f54f785ca2ad2a7ac99f068e2622a79cb15068e2e3aa78c57f23e953be1da8924a9db0b9414a54eb829a0c1a7f5c7210dd63faaa74c5bf295d32160c68099029a321429f54e783ce0cfa94ad2950c8952be33d92268c8b174432252b3a566519a7c5cf8b26191ee63dc8842a58f21fc2e892c6a9330914305549187ee0eb2a09c7d30f660a529bfcb97068e))) (q (ReplayFast.packedGroup 6 0x4a92ac8c04d1fad50c636a9430ab1f1b5442c558d8b561cb2ac5c04b010d562608d904ca3af475c37b5587859a4a4283ed07d0d5d1cee39d86faab0b025c04e84b8ab07026404e85a2902f41fc66e881719f956060b193bcaaff058c2b492230acd3c560b1832c99f73c8c78a842119f555f62648589270955ee18d86d0a9cb1a6445247fd87321ff2a50c6cd026d512e08580bea74f17741e485fc98e705d40b48c72a6eb185436853078dde18828a0c16b0301395ea508b6c813f08cc04f47b18b7a1ec401c4d8381ba4c1a6bec1e703852a2601c818d067d23fe0c6813691931bc4a7244af867e079c91b409f895e23fc2b788c918ce016c04f822f029a14ec8c286cd26963caa04fc8c9013e12bc6338a891afa0f1c6c1944a9213072c0e381431211360e33c91412af535f63768679045e319c02d85d907c247dc20388a50c421a6c92e825691934e9c46484af013e204c54485db26e60f1ca24887b1ea12a2600c8910919323fca5488ff095e360c04f8813295a414443987db2a9a176c6be8511258a4c3ca509375069e1a144648a889afb507c369898529660d1c91c866f17ad317e6be8c931cae317a47fc8ff274f360c257809f029a07240e581e3274e12bc04f814d2af24614abdd4491ea155e61e4850d0a7d55de349865aaaeb55743594b898cde19a45c448ff91fe204a9c5c6ed1a4d242604c803891ff24249c588feaa6f09b4a9b48ff90f6027c6c184af046e512433c85db1ea217f41e383e1073a0e7ca8888ff174955a660285af17d924264848812aac7078c10b4c7d813a31f2484d5691b0612bc04f86790bb617f411b91e710d2205438b9449121244bc752809b05a61a1434a86a51e6e12dc1a683e1067e00ac0c580f30112047c0d795629213176c2fe83af013a48841ce846b12123d42544d56f15123d42ab9c5cb126651eaa24c18d02860722486c4f7289124264848019110a2432ab4d569102555c606b80e3060155be0a1818f039154e60c79538aad71444987555d81e25572ab4c4af1b06027c33c85db2ad255b47df830101ae036427f84b708d2071cab581caaadb0b1c166865aaad704b47a855698bb619e438b86a724423a92ab2d0970d7112be25785bf0e2619e4ab2955902361ae2836c67911453ef6027808896cb036c83648a3aab24cd435844afaaca360c2df85a70e2612bc2ed8fbd11460c1c0db833f0686026c5b283e90a060364a634b658cf253f4aac48a38e2655942d384af1f7a176c2de85b9013e55a411b8089060a070c04c818b0b96531c2c2806900da00645b288a2aad3360c19c54ada95a15c4ab3cbc70c5e2a6a9bad3752941403e076900ea29f4cd48a755659b06169c25785db2aca0b2c18080d701b2531ca7e55659b06169c25785db067a026c163830101b20cfc0db9563860e531c19c556180b617f2aaec0df0601360e39286792306360a7dac0451f69360e39286790e2e360c0d981bd241a0c1a7dec6790d2a4f4c7524d83846616e42d38725013e12bcaae856f295252cc6c1912f1d4a1a54ab0887b0e4a070c19d89091f7955762d384af0b721c9404f8585046e02246c1912f1d4a1a54aae9561860a0e341c8835b1ae20bfc36190baaabb026c39281c3060e062c0c6833b06623ef400c8167114731a44514d838bb616fc33c922098fb0e7401c4c6998fa3664634816f1b05374e55a8245180107060ac800d106d027e04f87250cf24784a8c8237038206e4183833f04660de491286b898fb327463e81751ba532760b4816b1939526e1d4847291ff2cb41a388fe813f027ca4d54c791c64c3aa4dc6790bfa08cc2ed881291ff507c5f68bcb180a304c33794c691c75544a4d48c991c6232447f94a5868e5292a9bc6850cb54c0e16a8258a5cb0b64350522389c2102a87bce6519fa3b0c6fe88651d3542060f282169a6f4cd43594b658ade15925aec6d325c92cd633c9150951311c475249198b0a1592446c5852605205e2098ce68f6b145409b46d9a7a611da04fc09f07920f5c2de809704664ae406c814d0db23d423d8c1450db30634a4b409fa446027c36c82a310261a4c75246d98cf2488c02a912f102602e4056822d054e0f848fb8d3724ba54da04fd2230cf21ebc04b8233102643dc2ed8ea50d2a1a5c32f95610e26027c1838143036a161419f86d91c663d4442f89108db30f1c86292b90de253f204fd05d1026488c75285db21ee015404b8305013e0f8405790811c661ebc2c2885f012e525c0c580f312321ed204fc26d2446204c752868521ee0ebc3d7839b078e0e7c86292b92a221b6406d85cb0b0a217c981856502a6027caa68b49262e0d3c44687c915360c341228bc6813f1ed404f87b114f64c5c54447b59d862a6c5bb82e515fd1ec6445888d102a21ac8f3955c813f027c59a87b1174a18bc31c8b7a8f630d1c17282930f6a1ec443588171e66479c38e931716ba22145b24b35965a2cd43178b02aab31ae4aac86b0aac343dcab0555faabe3d4269bc6b30a0603c426a861f1a6e095aab0c6b920e641baaafc143060d420619c95510de242047a847fd8c821ff2aaecac5110a2aea59acb350c7218b453a4b35966a18c453c555b828600e287bc05521ed3c962a985470da126164c294a89de73c9477987191e45556626c8502aaaf135c28155558d421aca464c0191191) (q (ReplayFast.packedGroup 6 0x16e4484564b812e026c86d54018cf650026cec26504ce3672803c337200d59263418f4ea593108445b4d89812e026c9644d339a663622b23c09d013644aab22c19f040d590e81c83eea183430483156418cfe17f2b1fc67d244d58f633385b310b158ee51085ad172958e613e833cac6f00e40cb833e91e723cc15756358bb600d414091d3225e0d0c26f819708e558ce04d809d225d58c6183805729311ee6336829b0f7217d2833d06710c13d1e7a385f2ac5f0dec75f50418202098482082b52121207e80a881ea85f50bc1f950a3a146459ab16c73d00ed58ae851807c9ed33da48b351b7894e46dab14c1032b29589e11095a09f1719947c556258dbe475ab11c57117fd588627186aeac3f15d44e9561d8a021ae2b0dc69b2b11147e34d86b0808f011c28f56198ada159c2be8e32ac2f178432d549985020a1c11c46e58dca5262b0ac5fd00b608bc36890c50a3200e2ae2d5c51bea1ac2b09c1e320f558461d4859708f5583e13e8342a23b008488e560d8b760f5c29c560baaa200e2ac3c4e52b0d39a62358e68a8f707bca3d56098a22526a739c2bf05760acc73955e18202099caf0413f8246074409f544b8f1e081a024c049289548960299224ac0f016429c55118bc25442b02c49b00a24892b01c12d025e167ab00c5bd0a7d38062848e00a6e31a4c8d34f1f81360b4cac44f0f8582093a74ac11710b93a3e2678e8e9d2701041cb848526e23a2e07b807a9c070ed410c4d3b8dae16c442c4d319a623a4c78686071e3d34c66988e8b0c023a52698c6050c063c3a0d0cd310342067469d4d319a6206947014d899b1234526ccc023010d362e68d8d8b033e36626c4cd95033e3622704c1a503423822affc2611a9557f6133807e98ff31fc0bd816f1bcd57ee1309592abf3097412c831f044d57de01e80a2abeb049c0ac55f389ba166499955f189ba4ccaaf7c58703310bae14682b305d557b61d083e2abd357a464355eb86160572af4d5e9083e107464555e99912108470b55e7807a01e2a44c4d32911579600f95e498e700d400f86750ce60f8a62ed0bb067925464a88c7318b9579601a83e2abc705a468755e185660bc2aefc7e50ea5462e08b918aa103044c84055dd83e63d72aedc107040d576611282cf04ad575e095905302cd5756703804d01ba3dd2a46d48d03ca0712ae9d0cd2ba30cc402b8306ab9f46fc1f795cd8022005c7fd55cb882e13aaae4c39d29ad50bea178690929b19cc4a655c788d646e2ae2c2d704b9570e080908700f5570625f84ecab7f1764a6355bd8bc6101c31055bb8d9e167c2d183ab29ad1dd62dc92268a531dd429455b989ba11ca9f3c34927cd56de2dd84baab6b1bbcad9c5e10c394f4e9e986950cb156c6424888eab5f11c42ce55ad8d0a4982ad5c5150ad156a61a0838f03c65622ad3c331060d569617d95a38e4a0e3aa55cf872955568602d8c7ca58f1b5496355418cfa4782a9fc069067e04c401c54b98c0e180c76a4dbf856a36fa5fbcc2d0cd62fdaa13d1af09aa158a9ebc28504f2204a9afc10909d94d2e0da8198a13b017c84e534789824cfa3b4c11700ce07d43b4526381360b3c0795167898e0e641f650ed885612148b34e9d83aa43b26e2c1311df51d8e01f87629b570e0438b4d7b83be057a28fc3950822147c1dd4c8d8222134c24d80bd004611ca4a8c17502de35ea4a6c5db0cb5251e2da8c8c928339fc1858ec4926f040403d492d8e8601e248fc5e123a524467c98158920323b419748198b72206247bc65508e923b61a692f091a71a1466348bd87a24dca455c16b02d23282075d26300f5006646980eb12a2006487189108a0b199441d924281d737144a386dd2a824d1c40a883b1b8a251c36e954100d601a437b88671e6603ac4a08dfb11da14142e1927926d61a141a686c312023b1c9eb46c38cfa1c9417d86b08a0b19f46e289470b9e550436e86f710de2124379806b0a0a4d7ca9f83390c161c9417d8e448a0b006448886c30afa24b42b7806900da22ac07380d900d61bc49018511065a24dc37c8885027204ec1dc8331117a247c10b924681d73714aa089470dba1bdc4338f3310de1e8c428881500322444036806b00d2019c93f891f1b564dcc1d783d1125a16bc4a680eb0d863a742b78ddb0a424d7c282920281d703ac07385c30b9649e49b585110d0a3a942c8934b261e23da9a5c679069e47844804e9d9b8a550403680690d8622ac2b785210a5214140b5920326be09aa4a6c94701d603a4036806b00d2253435085d30d0e509c33386431d3a170c22d935f2406144449b4dab8bb636aca5c894c9b8b4d2c31a8dc4a69701b4035861f0d0a1a4c4a690511e7221a41a688510dda01ac036861f0d0a4d2c4a0833d04da1912acfc06b00d25676377832eab370d348e751d38cee474aaccc4e908a1565e33c83d1260955de8f08ebeaadf185caa95169898245a2892c2b92249448626b91208e5305a439455398b7255baa88c6712aed466e05c919aa86716e4a8846458cca19126a0c5bb1a8150aea159432a61b19949864ccd83ea3332802c675200948d62dc9538a34b16d491a502580c2409225ac1d3234912ce25a8715096540de303903700351ca60e88728ab2b109c0208078ab271e6c3a18077000e092a8cfc16f22d2106c7c9886d002a00148cf52a58122) (ReplayFast.packedGroup 6 0x18ec17886db0cda0d1c81f85a7112230f42208f5b0a921554a998d1b0a7617845de48918f3e213431e8fdf11221f6c3cc87bf05e24a1cb3bc79f202e213439e863d2bfa05ec97856758c06098cb35967381260244b38cd0b2cdf0cec682566d8c7e1a42b35c2b500c63fec3ae8ff504360874419828b1a161a4419d863f28cd3ade3018eaf1d6d457e0e680d122be13a4b3483151a0e073c0ea966aacd3136c036860304c60ad49378d0b206a1e7c80b87d10e7a1a4431f93c3092a344c8d491011879457e0688d1905de3454b34966d22be3442b36c1e103b259ae68e85991a0959a61d184db0ad611ec23e863f09da44c4419880ea2bf34641778d1522be34140eb81db2ccf340cb32c55d1a39457e2cc8d1d03be340c892c9051a1d3abe001800f1d5d445604a84bf217142c668192812161212e0fc81d1039e340c682889f1b891f9e8728d0e8c47347c177c4c100ca10648af87e7224a099c1318c3d1a1e34247bb901f1a0e34440e982ef24b2004431142efa2be1f9c8928267187a343c7bb8d0704c6342480f8d1103a6042415c82ef0516130403287ef207220cc81d9115012618fc4aa8d0a8fcf1f9c1338263187a343c6848f77203e341c1b68d108fcf180420c81090982212c3f383eeacc71f9c1f9484b82121064260884b101613c2425c3951a26005c00482b90212457c176828b0c0210643a08799109601ec125863b187a34242f6804f2199457e20c81090982457c3e156618a9a346c20e8d1ea1cb598468390e5026234140ec8d1106f653f46c85661839e3ae4682565f8aba597638c8d1ca967181c1ca84cf07e952c6a588cdd08363c0aa58c40f082a33d2a54d4a9296252cc2bb89c4acb70c1cb2cc05702a1595e4c596538cde26f24c1c66b130558662849618ac9b15d45ff56158a9e151436855ff8aaa156c1134dcb9c7e324c0b98dca9aef05cc0bc817b1aed57e624e9172ab1753cc596556d8ac21b42a77c16529cb1bc42b353558b7e12c26dad2831b6936f69aa8dbd090a34629aac48b08fe345a889c10322263bba9a7c16f02b94bf61ca9258a5870ffca7251638982105c27851518046102a832c05b07cd404e07b92c29f0b11fc777864110121fdc22f4eef88fe570275bc2c304ca42e270dc10322c5384e0f681369be7065419f4d6d8dce355e34995b29a8b00541f64c539bea5764a884c47868607b419e4c4598a6351462382631889351613282671a89314e6ab95ff18a51c0eaa28eb68dfb386c9aa8ca0803b00746b645439be625da00ec721003a19c437487010a861c0c26b80191c261ac41bc947b0df9384e33886e90e421c5c3548e130b263a3636886530685384e7af8d71071d35b600e84d71ada51ec2e54d6d8e42007433886e929de135c38b85930b6e35b42814df3951e07fc4f64d9d8b964b140794c5ba69e316c63682611b41316e6ce826318b536e608b958a9b171c84643c6e90afe1c0257dc66f05311dee5c380a114491c6e338956d0d2e1ac200ec721003a3e120d3c1a725f91bf6a498fba830b19ac57d401d8ce200748a8856f030a1c8435786930d0a41cc2e186e90afe150c2a68703190e35c4afc86fd0e4219c435786930d0a2edc4d68bc717821b8428385a90e36222c40a8523027653a451746fd976e1bf49fd8bc48dfb1bf43bd871a990f21ec2e486710e421ae437486af0d2a41cc00c80f31f76321ca778d6da9fa0cfa671c347069227ea643c6710b26489a00ec6710e421abc35c83af0ade061434986850b860074374904b1ae207cc2bf92bb0ef61c6c37e8bb68ef71b84371832f16991bf64458815110a2f0200ec671244e007433880190a6216dc1ef86e90bb658520c2d47b030912b60f7833e830b1c8433886af095a061435c86fd0ef6007434a9073003215fc079810f0dd2321a3bdc721095a06143bd8d7f116e3c1420a8cf8916f106c2078cde8dfb217c08a8087009e1bf420e841308323c0a37ec6fd1e0a104479046fd881e105c78344ad8a92156c3804185830a006433887210d5e1a5483986b90ef6217c67588b7095a3b542bf801d01e6043c37e8c8780b6321c2ed96152095321e1ef83e5073a32d42e5401d803a00c4b19857f07c912b60c28f130ef633ac45b86710e421abc34990730d7207cc0fa81e903de37dc70a8ed525763a4402d8103039a3bc472c816f095a41946b7902b033e512a256c0db20ba19c4ad29173095a02fa3bdc6710e423dac35c41858ce21c8435c8f6b003219c439086af0d2a41cc35c887b25221a4c42f877b19ca325c2128cd7030a489a626d22107bd0616083863f0a62362c95d8ce3195212fc6b685870b7216dc2c98c87039e016c81e83e1189a0e4c0cf8461202606126b6c5cb1ae207cc0f78cd318f22224643477b803219c439086af0d2a41cc35c887b25221a4c45b84331caa03fc38b853125763a34132877b0b9635c40e681f31dde371c6f9477b81fe161c2dc85b70b263ebc70981cf00b640f46b6803d033e06143bd874100ee05d40a88db89b1712742c895f092771424a2a49098cfe594a460c5070276148a304c6091b15009601280970062007401785a72c9a24ec48488c0ac9b025c04c92d12c9a070cb2ac8c10b6224ba49dc5ad1275594e2dd83d72b0959461e88e00ac9f248c2d5893aac9b4b440128097006200b400e802f02a2))))) (q (q (q (ReplayFast.packedGroup 6 0xc248878c3d02de341c0f181e924ce34746bd876f0fe2087c12c956f0bfe345468f84cd08420fca855cd0703ce34440f48d1d21565b3cb5d50ab9a0e079c0f1822506891d6661e816f0eb2348410f96ce8eb330f40b780ff039a59a493490ab0006001481282b922621d62855c16f01ce49a407f81cd215601dc00692bca1574afc02f80e7039a03fc93490ab1fe6341416281ed1a21039e0738d03206303b4687831d1c0d039e076903106124b3461e80e7257e05bc03a8d211a0e078c0f4821f255e499c68e956f0bfe34546bd84cd0ede1fc41f952cd81b6443a073cd1f187a073407696cd04ce34746878d0d1c0e4abc18e831706120c7c6818d1101ce341c0f192ab1a0a499c14e901b2a221d9c3bc9063030e1c6468b8587259a3482b67c0ed04b2347cab78d1504ae0c242ff81cd01b6443c61e84212d9a347426696771a060fcc7ca815cad9b07cc0fa81e91a06039c68356cb9a364a040bd81e51a0d4afe95f816f1a0607c468881f32cb959a626784d11a2a152468e52bf9a0e079c68881e92cb949a6184903181da381a3accd1f01cf30f407f8d11039a03b407380e10eb234848188d0f043e381c95d96cb063e0c242ff860f1a2a1b4421096691a3a07bc6829267210a4afc3b78f931a261fc43a1925f00f21464004886307de34642639268a11b42146825031987a03fc68881cd01da343415b836d04ce381c184908d20611d6661e80ff1a221d6468281ef2cb95b2e0768617255d59a607f81cd084213343f5919f058a0adc68c8d212c5b1aa46864759ac5a30f4b348d15099e087c3ac5669843e049cb168c3d0eb213142658d191a2e073407680e7187a381c18492bf1a26016c7b08c7d0c2255423acc127012207340768758ac5b0b1415c8d11226344c468653418612095a898c3631fd9441e02f82c30c063fec41b80072c5918ee036887b01e649bc15882d50596342c6848d0d01260874883824b02024d043cf863b0fa210cc8988d190c8259a468b56c9897a135468c8433020613c2b63c10321395b167ba8c3ca76321ecb618d112d8a4ec468556c3856e0b14b6156c585660afcb61cd0d1a42047426c90b4849b1084132860504995b06687831d1fd9433e08c90cead7f12fc1cb845ead7b597469056bb8e3234827adc4411b323d6ab5cc7191a215ade8638d0cad6b1034216840b0736344a883c87b0c0a180c68a91071a415ac669084c5021217fc15884012cbe340c03081dd2d66342416786111a164ac441986910c821c6468b8d1d24da1524b5856b383ba01841858e51207641143cc801304a13946006800f1ca1423e2ff840d08023454032908ead63486c68d90f129512ef669084cf09a2132c68a8d1d1a2e152468d95110a9210049e193ab21e21a245de8c26ad5f07440e996ad9a060c8c68856ab86f23afab54c16f2d4f059c68156a585aa00ccb5286d12aa21bb412f56a580660b54307876904bd5a8e1f984211a3d5a8608a8d0d2d36347c131969f9a125a7680f8d0ead37044c68384431a3605c44bb4911822e24443ad56998c06347a81bc013049524462068441088e34546898395099e52cc81b87ed00262442af5c0671a06074443d8f591a265a5c220844b1a3e34542b28263296634343f691452bd55a5e08b875aabd73e4caf58d10ad2b3dac68641c19016201c81581c0ad27019c08a80f2ad23074c15b8836ad1f024c15e903aa17f0ad415d8d0d217e342ab46cd0f063a342292fd0c524bd5a2e687831d1a055a262078d13009e103404456878c0a347ab42c4c51a415a0e0f388b0ad03040c03d567f9a1e0e0c458967d83c6539ab3dc10909e13dce20d8417081e30f468d8f731a2559e632a86a0acef0c74687550f89ba58429d8d5d90ed30c5c687463d81264ec2173c11705ce0d46206875a85cf0b9c0828f771a0d0b9e68f82c3099e181ca44928710b61a4431f87bf022e019c16e95cf05e207341a88d110ed218f468e903709ae0e6493782e71a2d52261318d1ea50f181c26790390f320fbc00b801aa2bf0424161826108363a3a173cd0d1a160aec1738c3d02023a3c20a8d13208f1254a4442e789a6343468582bb043a181c12587990f7e1e7c342823b013a019c08b804d1a3e0b9c68882db1ece1c640798d0703d23472173c7f10c0e133c1738d1d1096341c7c18d1b083a0fca425c10503aa59d2173c4d305ce411c68381cf109634142cc8476a08f1fc47c18fb7083a346a7efc067022e3e7e43d914285cf0acc10e860504c6092c3cf87f101260bbc26782e72cd6346468b810509ae341c7db840d0826425c713c4951a25224619d8d0b206a1e7c3e886910c7e190468b884d8b323e8a31dc0c50c06098c81a879f0fa218ec31f86411a2e457c7d14769856a098c301863b0c7e18f4125879f10221fc4268967503aa341c27883f31a3234542208e268c7b180c131887b056a018c10d800f002e001c10e8d0b05a20a24145833b05da34143df90390e82496403d8d15187a18f468e84d103b659aa31ec06d05a213840fa876924de346408984c52a1e073c683463b869a180c131887b056a44c426784c509a2132c68a8d191a3a345c03681f50c76001c10e8d0b05a246bc3b48d07187a59dc03d824f0e8a0c243e0904706c918ee1d18d1d0c061a1413182b5047630c47cf824b0f3e1e6442687bf0c7a) (q (ReplayFast.packedGroup 6 0x13144884cb381ce0ac415c8fde922307440309031085e070427843519a3e371c1a88d1909c23ddc68380e710f6244465982b1056a3f7eb498d0c9967488c2ff855d1a0607446598d11206218f495296709b8f0d4468c8555244613148c48d2099670c2c6598f0e9223098cb4a43519eee341c270855d1a06074491185ff00ce039c08b83511a423f7c688887b061603cc0ae82d30eda342c3d3d0011ad50d467bb8d071a060744af5891081cf0d4461e80e7081a406a1a8c0e70f4e3464123c4331a3d039e3d38d19048e130c68e83511a2a039c6d4c5491a35039e0738d090f4e346412384c31a3a07d468881f31a0607a468381ef24ce0d4468a84bf1a2e40c40b891930ede2044279847d0b9215aa123c7a71a3207348988d071b5230f41238d1103e207b40fa8d0324ce34746e3815922961dba6e3c3511a2a036c0b88d1b08861d6a123c7a71a3240c41238dc701ce342403181cd058249a468181f320ea3472934c0e71a121e9c68c903105825aca85cc1711a35371e3d38d192062039c6848091019634140f581ed1a065acc6884da9a262341c3d38d192062039c6848dc70122000c0068d0503d607b46818d1102de36a48c94dc7a262341c3d38d192062091c0738d09039a347c1328dc7217234741608d112daa01fc3a3914b90223dfa898c7a71a3240c412380e71a1207347bb81e303ce30f46828d1101220b0485c908d84ca347a818c103020e49a2123c5ff06a234540738d0901de03b41238c3d206210f468f8d130c06348484683511a2a1e9c68c80e71a12018c0e691312296035441b8831100e13ac23e856b0b0e17242e28d1ca2970d4468a83a301ce342416082bb1a22342c0f681f512b144c63d38d1901ce342403181cd01da345c6de839709d6202440387f7106e117c15d82b50c7e342c6868221221b0a74144503186a2345407780db1b32102a123c5ff06a234543d38d1901ce342403181cd01de091c886840b24620e6c68b809525061d52123c0e71a120b0412382431a225b54b689030a21b17fc0738d09221a346cb658d1f04ca5b5c00196cca21b0d4468a80e71a12073407780ed0876347c68982652da60104690909d211b024c04a8d0b2cf2345a1a8c7a71a32039c6848063039a0d4468181f103d607cc0f28d111a0a347468382c10122041c8468c3d083641d2846d08d2035441e207913ca11b1e9c68c83511a0607ac6828091039a039c684806303ca341c08381f11a220b040f98d1d081a41d2444c40d0892347c8868d1286a31e9c68c88891a0e041c26080e71a12018c0e680db233e30f48468d1103da34140489107226240ec81c835107e544c688387a71a32222468384c1020e039c68482b51a1a44c42069662a2631e9c68c88891a0e1304083919f1ed630f2883c0e72d0e3422846c7a71a32222468384c1020e039c68482c12d0e5aca444c7a71a3213040738d091eee078c0f38c3d1a0a344408188888f4f423468687a7218e30f2846cd1f0f4e30f47bb8d0701ce34240e68263056a0414846840d0882111c68a8d130c0a0e54ae7914b22071e7c3f883f0a11b1e9c61e901b81b61d6a3d3cd1f01ce342413287a701fe341c0f281e303ce340c6828d110616441c80d91030eda3e4c00390010e8642342ff8f0ea20f1e9c0808d0d257e1aa469047a78f4e039c6848265039a441c68a86050842573c1608d112daa44c4b68d00900fd441e0738d0904ca371c68e87a7039a5b4468b8095220e5b2cb6a8d1122461e64b6d85511a055b6e160830b0492004c82256d583ce07c4683816f1a05441eb688d17012a039c68482651b8e34743d381cd220e3484b6b8d1b2daa420c6898f612db31bb42a2860d0da15b560738d0900c6073439e96d525415b5e0738d0904ca371c68e843500fe1cf43a08765224644c468856d181ce342413287a7039a5b44206843f0872344c02096d31a425b34b6ac2b52c595b36b6580e71a12018c0e68ff3012234140f581ed2d995b4e13282c31d6d5b461d180e71a1209946e380ef24623e5c2ff96d11a260104216807b0e7a405c81a8d0b2d9e3e8c0ca92a2ad9f178432a861c8f4f039c6848265018e371c68e84c91a2e1e9c206842d2da51e9eb678d21018e371c68e84cd1a2a1e9c39e84c91a2e01fc03d96cb008210fcb69cd132da312545b24dc781ce34240e681f303ea07a46818dc71a215b3e06380d301ce34240e684d12cd234740f981f52d9b42c4688514b81a6039c6848605099a093c68e81f303ea340c1858d108f4f405c3bb876501a6039c68487a70bfe40d4125824f1a16004c8a58d03061634440f3886d1a0d452e0e680ef03d607cc6828d1d0992345c1d18655229611ea3d3c7650f4e031c0738d09039a5b3c68896cd1a3a07cc0f48d031b8f371c68356cf83ce07c40f68d071a06499c43656cd818e034c0738d09039a03bc2e184c91a2e48c41d1843f216207ac95189590c7e342c10e8274a59b1c5435c5299820a0404934cd071eee30f2898c1cd03e207b4681926702b142ae15c82f0a11b01dc03e8103085a108468c8d131ec2345280dc1e503c6340c80d8d04a063079c0f881ed1a0e423468140e7a0624b3493480e68eb31da468840e7a262348468180e7039a30f495f90ab01fe1d6468d92991f261d0c03f956f886a347a898cd0301b603b410f82572d9e) (ReplayFast.packedGroup 6 0x3d9c688401b9f4e018c0988d050122118481d90390eba40048728d150c0e3a3400d50e59f4e3fec68f8551218310d468d4ffbada6347a3ded6df00c64a647d381311a0a0244230875d0f823fec68887bd187a3ddc7b38d068f7b3e9c03181311a0a0244230903b0aba34543de92869ff74a64b3a8d1e9f4f035407880dd026234142308027005a031406881db039e076468e8d071a22450c7bb8fa105aa348461e8d0d1a1209842c88d151d1e1ef620f854d1a351646073824f8c76347a06ac1311a0a1ef468a80d503b6599206ac02d004e039c87280f301aa341c18a824f1a42433c68684c52dce03d48f48d11218234240988d0501221644b3540d58f7a34541278d2101aa1344b324591849e348486096991a1103560988d05039e4304684824f1a425a648608d0900c604c4682809108c200b401380e721ca03cc07a875d106603543be85911a2e093c6908121006a061c2c3966d08f51ef61278d212dce00b401380e721ca03cc07a90c11a1204c4682809108c2181c26787bd1a0e073c8df8ffb1d1b005c1fa47bd81ea3ddc18a8f731d1e30f22c8c24f1a42132c016802701ce439407980f52182342403181311a0a024423081210b2234547d391551a3916461278d21218234243039660849f04c4099824f1d1a4394073813123d2344412785911a2e5b9c016802701e603d4682846102420c941b283671f76343417887bd0ef2418c2af8d1c8b2319541a1424fadce00b401380e721ca03cc07a91e91a22430468481330262118401a92e50bfe462468a8d1f2cc2345cab6847b08ea4de42c8847d09fe55dc68c83090982106427690ff049d5986b73802d004e039c87280f301ea430468481311a0a118409084c72dd23474b3081cf1a0e3ddc18a8f730e4e30f2b30d6612b9d5ba6031809122a95b9e01690e521825b9668496d5adc6347a886c3191a1d4396098910d21ca0d0a8aac1db01aa1df4831510d81be47a468890c11a1204c409990312dc2346426b84d30b4a443468290311a32134c68b84d71a3a162426a8d210c3e34248188d1909aa34543038ac0a21b423461e91551a1d43968f48d11221a343c18c90e4a21b12f48608d0900c604c4682809108c2007c06a875d20761df4800883320725b5469096e709b6134c68a8d190c0e5b9400b801b29123434b36803322195b9625e80df07de218cb7256e7826234140488461097a4304684806301aa1df4b6a8d21207640e406f8121003e345c8318d1d09c2135c68a8d190c0e0e6485383ef2dcb30f42068086adab048427284df2daa3472b71c0e704c609946869693187955b623d84750b6e167a951d2a32ad95b86013802d01ce03d481880f309b23462b6fc13109a2133c68e8fa71a2947a609891e8a18359dc86046198c22186436847e7a17e348426785ff0122347c21087e70e5d5b760198258adb700cc76d86512aa14306019825688c3118415880332182095ab6ad0631a2d430623090c11a420b143ac537588365a2461e50c185621184019851504b242fe307937488c30ac4013802d0066039c68482b5057634346858461217e42dc14450bf9a120aec68582c11a220cec01a802d004e007c1618d210066194c85f8d1d0a2a4cec2af8136a17f342415d8d0b0586348432a8d170582344419d8d0501a6033c090858920c61dfc41a85c488c334241618d2109be345c2718d150732139468e82bb1a160ad468682c11a22034c090833b1a0a1624831877f0ffe118431f8d2c92b30b0c69080e709b242fa482c5c3120a3ff468281210aa2345420d89591a2e43048b349599ffa00d418c890505622564686837911314a8e26f86512545256615c82b31a42256468556c9987a10c4b648d0d1a3e40c4b6a807f04ca5b5e95d8d08adab130c8189160ad9330f421884c320624cbe68f95fd2127424cb3d512583be076c0f08d031a0a4494688507583aa41d2936c60305860994125879f10225b22017c6411a1500a601980e72d4e131481885e50bfe1a140308029005e342416482250c324cbc6858093057e1d7441986910c82345c288926c805f00a401780930442342a017c2c300c21314818821b01ce40ec3cc82510616343c68882cb18c100a6017802903be07440ee8d1d1a0e34442708fa0ad9b131426784cb1a32345468b809d10e95a3e0ee874100c240c4b478d0b0e7a40540068015106e0b0415b8d091a1a431c61e92c10bfe185c4318d14ad9707740b796952d961cf43b2934ead9740c4123c24700f15a560ee80612062000c004800502ae1dbc81592bb0fe217fc4318d150c2e3484b3fc4c5058a40ea49bc261126d59e668a96790c02347ab3ccd15072a130420683ef2cc740e44058f7eab33344c68a83950982019404e840d2062039c26e96631a4259fc683959900ce0454b4990b521760b2c6848d0b1a22181c0e996432d1d598e26e84e901ce0b34b498450abd740c4ae091631a29570620695c11efe3472ae0c40d206259ec27984c508fa348498c856b0b2e156c36852bfa06249a62748d171b7a5702898c4e301ce0b3443d9692a09b0b6480dc0e718c13f7e166904c9b3303fc0bd807886a3347c1a883a30736344c6cc8d19096636f421289a89b330d4408b8d9886a313847bb8d07244615242ae8d1b1a060d4468486171a42347c43d8cb31222371eb4b8d189223))) (q (ReplayFast.packedGroup 6 0x4302488c0d10036340c090873d0eca0562426c01b1a06009c01680e71b21091e00d8d03024200d4123840b109a346421f8441187a4a0448880d1018e05648049062922300d4123840b109a34642208c3d0872344c020843f00364a0468f840d1a060484013802d01ce244468e81df02b224b47c980f502021d0c0798d0d00fa0b241328d089223213468c824702b6006c6818027005a039c4888d0d1b23451408e8d11216a0c2c6844911806a091c205884d1a32110461e8d1f0036340c013802d01ce4a64133892d03a207746838d11062a450c31d8d20909b00d4123840b0036340c013802d1b2234742a48911187a4a0442680d103a207746838d111f423e9c6864ffb808240c488984ed1a2e11f49914fa7987a40c4206932e909b00d41238d911a3a152400d8911187a4a04818840b081a340c230812102b224b49388f931a2e1d0c426807f1d4f42346844911806a091c6c88d1d0a92346c205840d0036340c23081211eee10f43e58d071a3e344c0e8891102b234843b7913110223434ae092be9b2340c401a82470816103400d8d0300c211840ef84c3125a30f47bb87cb1a0e07047bf492d806a091c205840d0036340c23081211b2205648148f93000624b26c8c035048e102c206851502b60c2400d8d0308c24a0421d8d131a3e01046c88d0906160994688909d012604dc746c33b1a153646019825a848f056c184801b1a061184090801f006603c406f84bd09c2136c26a84e304be347468b8d191a4234240ef809520620c2c6888d0f2052091c0438d91187a09460b78d06848f340c20687cb1ff630f20adc01b1a061184090815b097a138426d84d51a3a345c68c81df012a40c4822415b803e3a341288d1902b64e0c61e415b848e34341288d19006a3a3428a840b0036340c09080e702b6152468e81df02be3e4c753816f1a1e341c18a90430a0608441c38fc69d4f4a642ff84612bf63e9a0adc2471a1a4a6401a8e8d0a2a3e5c00d8d1b0ace4a040ad8f930e86347c21a95fc848f094468c80351d1a102c013802d01ce091c08e8fdf21762ef2128c0351d1a102c2ff801b1a06118481890251a3a152468d90e5187a42e40ad9281086234343b68f931d4e40043a18d0900f2001c12850e59eee0d440b88d06a173409468e85491a36006c0ad8f93250210c43a19082a04b40c401a8e8d081617fc28a801b1a06118409081df098641147288fa78c323422746c01b081a3a347c98743204a30f47d38d091d4e343484192810876035606a8d12a1074a64afe8d1ea0c710fc21c92811a3e420c689484d803613142618d211a3a5b6c4269611026d3a9e01980e7048e0b247534fa7a04a30f47468f930e861db4800840d08c23b6c7d38d0d018e091a812ce8d0ede20442068f77088210f42218d071a32344c68d92bf2bd6343412391312d093e9e2068461211a3abe757807a9db7098449b8eaf800e0922746c01b1a063a340ef81d11a3a341c7bb815b1879093e1278d2082b7006c68181210a924a040ad4e8d8036340c090815e9ad7185c35947e784ca3abc81347cb9eee110c85c8d06848f006c681806108c2048401a8247059a0b2416582c71a4234246888d0b03ba024c746903b206234643e5843f1a3e180c6b5900108821db461e928123251f2e20585ff233a1dae3b58d6a848f006c68184610242009c01680e701e621d4b4980f50232346461e8d0702de07440ab90251f26000c3a1824684df024c00d8d0308c20484016803301ce07741378d0d0f96342416487cf216a5a4c08c8c3d1a0e05bc3f390251d4f5b34690861704b11f9e164803326811f2e3e7801b1a060c2c10e826f1a1a0774049806108c20484013802d01ce3a343d5903b04ea1a2469082cd226203cc61e875d8232341c68f816f2dc61e72137c01b1a060774049806108c204841a28d0504de345c3ae8d0906163a343e5903b06aa46ac25f84c906ce341c68c8d1d1d4e063c7af475d8eba1f3e27084e32d791d761a28d05026a18641378d17012600d4019840b0fce103426587cf1a420c2476d426f868a341409a8093006a00cc26d826f1a12186420587e7081a1d743e7c01b1a0607742308121233a1d9c3b68f930f521f3c3a183552356341c7bb8c3d1f4e09d4139800705ca01ea7d3c63f0d124814690426f8036340c0ee8461024208741858e8d0f561f2c137835505ca3fdc3cd8f9323393a36815815e8ff7138426d8d1d0b12345a1a2c17f06891f9e00d8d0303ba11843dac121006641143aec30904b50d1600d87b4826730f406ad1a91a3d006e2308121006a04c40998d05012203547d3801b1a420b3416b8d0d1a124a6403183451a2a157468e92a31a2e418c26487fa868b035400d8d2105ae34241a282d31a160874230801f01ba0b34686875d2d0e092a3aec2612d890d1606a801b1a420b5c6848063026234141698d0b043a0b3468692991f4e03c40488461024200d43cb87990f521de481d8275030e131c31f875c8037035400d8d0d02620b2c16383448ebb161c23d8d16803704cc019801b1a121d7468a861902c6096a3aec01b1a124a643ae8c3d0f7a343c0988d0502661184019831d0fce096a3dec2671a3d1d7606a80dd22a5006ea4492991f4e03540988d05012211843de8d1d09a2006c61e96991eee341c03192990eba1f0431e8d0b05a2) (q (ReplayFast.packedGroup 6 0x34546d884c71a22345c49980c4804f341c61e8d0d005e34240af83091a0e30f401380d1097a039c2e5815b0b0e499c6828893269d057e61e80271c0d056e4998d17098e345430b95ff04b100be01388651b62343c1848d111d7e0df401780c5a4ce34140688d710b0e224c436402f897a039c07989331a2e131c68a8d710aaa156c2c991890da21c5c3269334804f0b5c16c8d091b62344200dc15b1a2a0d14682801b099a131c68e89331a2d006e1a28d050036340c2308121004e00b4073826f1a3a03140178d2112221394079815f1a320c5486881171a0e343461e816f18e9057e303815f1a0d181e0ad8d150eb234247b9802d004e00bc690826f1a3a561c68686071eee30f4b438dbe8c0f00bc69087591a1209bc68e8027005a057c6838f772b0e30f41308d0c82bf03140178d21122209bc68e876b0eb234240ad8d150036340c03084610242007c0e8919f205240ec61e817120722222017c26f1a3a03143b583451a0a056c68a801b1a06007c013815f1a1a434468c802f1a0e467c7d28c3c805f03141378d1d004e0d14682815f1a1a434468c801b1a061d64684876b08c2056c68a86072d663444016929106fe3dcc26e955d1f6e345c3f78833053a00bc348415f82b634543ac8d090c0e09bc68e80c50ed6006c6818461004e00b4a4487cb03a2341c7bb91af187a457c68c40c58eb234240ad8d150036340c2308767018a1ed469086072d66344416582d11a1a342ca448623206a34643cf87f1255252cc68b8f571a25031607887591a1209bc68e815b1a2a006c6818121018a40c494c8d191a1a213416682c702be3484685876d0c0e1e9a3dac7591a12006c681846102420b641698d111a16077418590c28ecf1d64684826f1a3a0d14682801b1a06118409085991a2e02543b387b51a420b6468881dd21591ed63b383451a0a09bc68e85991a2e161c3ac8d0902b6345400d8d0308c2181cb5992ad1a2219041688d0a8ecf03c41378d1d0036340c09080c520624a6468c8d0d109a0b34163815f1a42342c3b387f718c11d666938d071eee30f43da85ff0036340c03087590592343494c8461059e342c04982d51a22077481d903902b65a8c68a4d278eb21ed41678d0b012611841648d0d2532006c681806105aa34440ee903b2056048400f886d187a423c04447b58eb20b3c685809308c20b2468692990036340c16a8d1103ba1ed2630c3451a0a056c68a85870b323bfc68b475984de34741a28d05026a006c6818461024200cc3b587591a4242fc488825f061241140ee96a51a211d66630815b1a2a006c68181210066349c61e841b2dba17fc1f987ed1f26095c184919d0eb1349e0ad8d151a3e431c1778d0c98c309bc68e876b0036340c013802d01ce34648d784d71a0e03cc0e88117187a05bc1378d1d068a34140ad8d150036340c230812120521fac04a84151a2e344c2cc8f568ed7009c01680e701ea40c407984d71a3109be019876b1a12318416a93410ed6342463082d50036340c0ef83451a0a1184090826f208a024c746426f806609ba630c76b1a1200cc6308d2725323434164826f84de17fc12c4d279a22048400d8d0318c2077c230904512225aea630c76b1a120c2400d815b0b860d1468281350066369412d476b8036340c3b5830b18c234423b5cd271a1a056c68a8ea71a42181c3b5801b1a06077c230812104de39448224c619a4e34340ad8d151d4e3484303876b01ce0c246308d0e8ed7006c6818121058e0b2c6858d1106161dac6bd4ea79a4e343400d8d0303be0d1468284610242039c16696e112224114753830b1a0e34441bf8119031a083a488c3451a0a00d404980951a16244468b4ea79a4e343416696e10036340c0ef8461024240a482295e306120c2c8268d109a4f006c68181df02b6345403084610242007c94c8d27187a3ddc6838ea720521d7c0b887f11113346c44480889d4f024c7538d0a9f4f181ca4487ca9d4f0d14682801b1a06048419d8d11061635ec6c8d0e12355349e94c801b1a06077c0ad8d1508c20984496d6870f95244626f8655032e11ea3e5d1bf2b9a0fd2137c15b1a2a006c6818121004e00b407380f5206203cc68c84d709a6347488b8d16848f1b3c09b415b922230f412385ff02b6006c6818461004e00b41378d09061634443e580c503be07440eb81551a3a341c68284e106763e846858d0d043a098412590170e7a01fc2a490c11a3d1f2e00d8d0302b609bc6848d0f061634444888c3d0f96091c2ff830908c2039c4968d2718c23432693c2471b2218343098d269b23118494c87cb048e17fc4888c3d04c218f4685801b1a06056c1858d111a4259ac048966e925b0b2c1688d0d1a164a64130863c84df056c184803320b2576412b8d0d1a160b5494c826f1a2124461238401003e02223e5c01b1a06007c4888c3d1b2234443e5892c9b23091c0ad83090036340c1858d090c2e57645de492d922230f425e82470036340c013802d01ce24b4079926f05b22ef2496d6a1022e0d4468c84c31a391f2e3e580889223091c00d8035003e009c0168033125a244494096691a42184c306933a925b12f40ad8309005a00cc073892d01ba347c13382651a1a42d4684492d84ae3a9a488c911018e034412385ff0036340c230812100fe05647c995931a12185c6908d1f2cd2) (ReplayFast.packedGroup 6 0x1fc43a39680805312f4164887b0036039c43a84051a321a2401d8f8f04a600a2344c203187a0b2443d80e710ea346421990310f69188e31196d68c9b089c12c4623849a348443d8203187a039c1618351217603cc6858345059640d468890170e7a188c68a84cf07dd188e1018c3d2d6a080c61e807f00f60104b2f8d1325020e6c21d840a86a30b0c43d8203187a039c07884bd06a20fbc68a887509c2136c68c8d1d1a2e10cc88a926d03b6078410e8d051d1a34421f7c4210e4d0d461018344849b21ec1018c3d01ce00bc1668d1901e640c421984bd09c6137c2728d151a2e347485380950fde40e43f890010e8e0d4495d824d1a110d46073887b005e34641018c3d09be345c2718d15214e1fc43a387ef200240e404a84e51a3a12f42199031059a0934684861506a25b0403c8d031a1e09466bc825086a3080c61e801b00820b9e689825b843e497a126c203187a006c07382652246093403f8d1106125aa41b2837f1a0d080e1a885ff07de080c3cb8d0c84070fbc1a885ff04b634541018d211a3e21ec03380e705ce346426c8f5901e6344c16b82d308260e546848d0b04c6440c81a42e787de0d442ff825b1a2a080c6908d1f10f6019c07384c108320b9c16b80f309be193468b880b0732590a1f7c6231a12347c08a8d0d022e346412d8d15083213041a885ff00ce006cb3d880b20720fbc44483991a26345c027821f18f9188e12d8d151a3e045c68c81151a1a037c06e887b2dc624421a8c25b1a2a347c43d83511a12188c06e80df022a045cb718d0d12223462311c25b1a2a347c1a88d090c0a080c690887b00ce039c17386891a190b9e684825b0406348468f887b00ce039c13182e701e613643118d1885cf347c131825b1a2a18141018d211eee341c16982d91a16344417390348f2f096c68a82031a42347c43d806701ce1a2601788931a32345c81884c108320e641f79039101613ac9418355809e3dd21a8c2031a420b5c957425b86aa347c1018d212262343412d80dd1eee341c02692af1a12098c344880f0f823d9c6308d1106a2340a344c3551a3e080c69091311a1a096c08b8d192532138c7bb8d070902102c206969b1efe599a240c39b0746344c68b84251ddd0d561aa8d0b04063484309887b0036019c0268221230200e21aac2031a4244c46868d1f0c2e342413185ff04b63ddc68390350f321efc7b38c611a22340c0268351ad42022212dc2031a4244c468684e31a3e21ec7bb8d0700ce039c07982b105ae0b4c16c8d091a163444131821d04b617fc12582e78f321efc7b3425b9eee341c1018d2105b234440e982d31a16024c8988d0d1a3e0b5c684826300c60ac494c825b1a323d9c3df87bb0f3220dc7fb84c30616599a101cd1f10f6019c00d82030bfe180c3008d091a2a4b04685825b1a3240c4262804d043e4abc01c80dd07260e6c1d182e71a26345c2068f8485cf021c92b915084b7045c7ad420384b634641018d1506a2342417396b686a312044a48351040634542678d1f04b634647ac8d1308260e541f787f1022e019443d8f771a0e039c9608d0b057e37acb57875f25320d54686448184061a1443d80670036187c026821f0072178c45243a5857240ea1aac4f921690d466e3825b8406345468f82ef1a1a3dac12d8d1b0406345468f82ef1a1a10648188f771a0e112468988892cf240e468e880b2b3249a212dc2031a2a347c20c9031099e458c405903907e5080e101825b1a1a0d4410184d51a32096c7bb84e11a3a136c68b8c3106aa1c5433e86790cf619c40e58b29183a2fa46118a59069617446de87b886ab1a1435787130e4a072c25b8ba114b22fa438c83490b6612047a9435187fe3daa12dc20309aa4ff2101cd1f10f6019c00d8203218e34341318d09009a087c01c83a5074e186436886f104b5080e43d80e7040634241a88d0d022a42d21a8d3fd022e4402101c2031a3a5ae42688d1f10f63ddc68380e7109634341659692840721ec6598f771a0e080c06881d3039e34444488d048407347c43d8cb31eee341c1018d0d25320d447b38c611a22340cb3a84c52cd2346468d844121c90d46031887b00ce006c3df87bb0f3246f41258d1704360e8c0268038840721ec659806701ce045485d96931a160b2c68882030616597c6814203a06a1e6c3e68355206a1e5c3d4821d1eee341c13a863f0d12190431e8d172062080c9e18d1909f60d42630cf771a0e006c7b38d111ffa343a488c2b509821064302967b101640e43cc91349127137c166969291131304207910a8c9b1304b44967a8c47345468482b5206212f43118d2109be139468b8d1d26ea1934b4395ce8c9b006c07381d503be341c6818f77187a459c3f787f120021d1c3268eae909b075468347cb83be0784b5647b5a2c201ea3d3c0e709c21e9c164876b26291e9e2a48d1b086234342ae95ff1a064a04841873d0eca096c12c830905aa05740ee8d108edb05bcb45476b9bea0464683811d1a321d9e6878309063a0c5c68196cb1a211d6613082b52532006c07387410f3201fc76d92810c9b0c240b34607a53213c2230cd0303ba42c21a2cc3d04df03fc68392991a1a40c468c80e71a1e057e1c1904282b7075495040c5885a25ba017c11d1fbd009e6838c3d004e00bcb16402790f6039c01382cd212900be035806d1a12)))) (q (q (ReplayFast.packedGroup 6 0x346411e802b1a2a0bbc6848029040630f42a88d1b08621d64405860684eb061c01584bd1a29061e1f78d19047a00ac68a806d00520bbc68482b5040630f413092990036039c13a8d0b030e344c02084270b22427439e8095001e405c68b824909b60c249378344830f09d4685809b07de346411e802b1a2a01b401482ef1a120ad41018c3d2532017c073839b030e40ec04a8d1709b649bc0798d1105a63484b5882ef1a125a644a4418784ea342c04d83ef1a3200ac68a806d0052039c3118187081649bc0798d1105a65ac20c3c799040630f402f8029253208f41778d09056a00ac68a84db1a2e025483b877904c2138468e92a10f760bc41b380f104ea342c073863b1a220d94184833b0492341400987fb030d18ee01587cf1a2909d61f78d19047a00ac68a802905de342415a8203187a098494c805f0126087431e92b1207617fc3d687410b22344c1cd8623246238cc68b8d210c8209d2311c203187a00a41778d0904c20fbc68c87410b22344c0158d15081a10ec3ac45918082109cb4043ef847a00ac68a806d00520bbc68482b5040630f4130929900be039c26a83ef1a3e21ec07982d31a16024c2c8903b0c7a1d042ff91a91ec2344a2c8c3ef0056345403684d501ce21ec07982d90b210fbe68f83ef1a2e0254690802b1a2a135411e802905de342415a8203187a098494c805f01ce180c31d8d110b2246f4813834f0f7642aa2c8cd11097b07740f0966687df348411e802b1a2a00a41778d09056a080c61e826125320fbc68884bd2462103421f8d1f08c23adc2ae81e11a3912f62ff82ef005634540148d2107de344411e8d09056a080c61e826125325acc68185510aba346c68e81e11a3e10d475b43ef8056345426a823d040630f401482ef1a1209842c8423d80563454036802905de342415a8203187a098494c80e7097a08f41f78461250234449378d0b0c46346434487271a423d84689804100ee1cf468f90170c0640d2311c6231a3a00a41778d09056a4a641018c3d04c208f41f784611a2200ac68a806d098a12fc6908d17013a450a393c0e7005634540368689097a00a41778d09056a4a641018c3d04c208f41f784611a2249bc5de46898c46347401482ef1a120ad494c8203187a098411e83ef08c234440158d1500da3e7a311c02905de342415a9299040630f4130823d07de1184688802b1a2a01b407384c309a2132468c8d211a2e0b6481643ef8056345403680e72cd234841f78d1d0986132468c8d17087e40b434d923087df00ac2a48d14847b00ac68a806d040630f401482ef1a12098400d80e702ce0c242ac85510aba346c68e84c309a2132468c8d211a2e347c43d902d086a0b4c6858ff7202e1cf449b91a90076344ca208f60805708f4068802a82ab0c2400d80e702aa5a9a11ec203187a00a494c82ef1a120ad4130968707de347a015c02b00d2188c26384cd1a2e08f468e462380520bbc68482b5040630f41309299125908f63118d1909ae080c61e80e7205a08f420684151c4e140a11ec02905de342415a8203187a098494c8e8f1a42347c16986051a1640d43cf90170fe21cf41f88009126d00ae3118d1900520bbc68482b5040630f413092991a06343c01585ff047a348468f887b08420fbc2668d1d004e1a246888d4922851a26130830b1e1e1e6c80b8f930e7a46740028936847b00a41778d09056a4a6411e402b80520bbc68482b5253200ac690823d899e3e9a015cd030c46346401482ef1a120ad41018c3d04c24a6416e80e71a3e13643028421129236fc83490331a2e3474013802b1a1640d480b873d00fe46a49408d13088a08f2015cf1f0caa00ac48b86a51f32535a311c02905de342415a8203187a098494c841b09825a1c39344058b260662177c2ef05aa0b3c19e4351a5a6555a177c06b01ce0bbc68c902d1a2e10141a88d14880b0bbc68c806b01ce1354202435185de346403580e706a2347426b840590f603ca1a8c2ef1a3201ac68f8029040630f4073887b01e6136469086010572449483442ef80d6039c43d80f3255e347c01484e905ba0bbc6b58d1485df17fc1018c3d086600a4133929901ce0bbc69084e509be1a7468e8d17214e1fbc81c87c110163dfc683821706ce57841798d0b05162552014cd0d0052347a1a2cd1106165a9a137c2c726a509463b38d06849b106cb40415fad52341a074c4310f6900a601485ff2dae00a443d80e70c0618146908d15059a4412014c203187a00a40358d0904ca23741018c3d005201ac684826500d203a4377832d00d2340c1018c3d01ce094444d40e99a1e00a40af80e92035057e1018c3d00d63424132806d1a2a01a41378d030036039c688959f058207741f793b509825aa46878d1902be341a014c87b040630f400d80e7049a00a41328d091a1e42d47f6821f063e407c25e826f24be344c1a28d1523421db46bc8d06868b344469084e12cb900a61268d2110f6080c61e80e70c4600a4684861f05860d4485d80f31a160d141658093206a34443cc90170e7a101403f965f1a064a040ee830b2cd21f9a202c203187a10d468d85492cd2448c68e40298c460934690887b01ce42d425e80291a2a101468c84d309ae4ec468b8d1d1fda080c61e809508421f2c137872e880b080c61e842110f6006c7f6821f0dde497c68988890082) (q (ReplayFast.packedGroup 6 0x5b549da4027800e03440088d03005203d406f80dd01ae080c61e8309004e34243ae80070612009c684806d0986347400d8d1501a20044681802901ea080c61e8d0d04c21e742a4928080db00446818029040630f468c8315023a341c4328d0c8057006c68a8203187a130c2628d1d1a42185c3d340278052037400d8d151a3e004c10f8011040630f412c86171a421314b348d191a364a0421a850112dd006e0088d030052080c26084cf099a346418a80179a42009c68e4013843e00a406e8203187a096400987bd1a19004e01480dd01ce0474b668d191a42130430b8d14800f001c684969d0025001e00b80111a0600a406c8203187a006c015816f1a0e0c54099873d0b22344c003879f20021fc40368093012a342cb138d1680db080c61e80290022340c0b78d07062a4a0407a93291a3a152468a841b22320932003c017005200446818203187a00ac0b78d07062a04cc39e85911a26016c003880702323434009928101ea092c12485ff02aa01b468f8d152cea120421d8e331a41001e1018c3d0b22344c01480d901ae006c10d8007007209341cd8d148267004c1018c3d0022340c0158017005203d402f90172ce620dc0aa81d71fee59c2015c017005203d40158d0d02be0d9c8488017005203d41018c3d00ee055c001813282bf00ac6868017002600446818029040630f4b39813303ae077c0e88d051a3a341c18a81570e7a1d1c80b881102be34548af8d211d7e0c247fb8e8c82bf00a40088d0303a2341c18a81df1a3a075c682801701b2035c1018c3d003615540af82251ff6344a112c05b073600e42ad8f8882bf00a40088d0303a2341c18a81df1a3a080c61e84311b51055e01480111a060744683831503be347407a8203187a01fc7b984311b523452099c02b1a1a0044681820327b630f2015c017002659cc0088d030052046468381d101ea080c61e805f27b1005e01480df01ba035cb6a40138022340c01480f5040630f468881dd0026343408c8d0702de08940158d088027005c1018c3d00260984099821f1a11004e01480f5040630f402f80111a0634440ee815f20761e6481582251a120c2c0ab80132339089600b81878052037470340d5840630f402080d482bf005c68880111a0600a406e80d90036024c04a8003001e342c68b82212b42344c09980d50e7a405c0ab8e071a11055e1858248826700a406e8203187a098412b8d0881ab00a407a8203187a006c073859100ee0c540af40179a2200a406c801b002e342406a8093012a342c68b822502665684689413381aa003400183090022340c0ee802901ea080c61e81331a1a047408c8d191a0e109c0b792bd00f104ce06a80951a2e024c685800d0612004468181dd0052080c61e8133062a341c0b78d9102ad04ce16e802901ea037c1018c3d09d2109c08f8d0f063e04cc3a287470f82204468f826705e213b4176836708fa0a2c1098e491032195ca4d86d08267080c09940d58612004468181dd005203d41018c3d00be20dc39e823d030e08ec06a8d0c847b00a407a8203187a017c68c8315023a341c25a8d0c847700a406c80d70036343c18f825a830f00a41018c3d02320942015d08d2769005e008823b27a9004601480f5040630f402f801b01ce004408e81191a32341c0159015030e005cb54817b0eda343c68d8d09063215446888d1503a60b0420d8de2830f00a4008811d1a32130426196651a29005e11e8d09040630f4846823d1a12061c184802b202e00a400881191a0e047468c80f5040630f402f8017113a3fdc3a08d0b221a34440e98f0f058259fc2ff88371a424cd425f86551a2d08f6b3b8187847a061c684423d8052004408c8d07047a34542ae8d1d03aa047468c84c30aa2346c1018c3d086200ac07a805f049e09d42008a9b1692244c120427595922da44a48241848220da127c0290022047468c823d1a2a154468d855d1a3a080c2ff96c8847b00ac80a80290022047468c8203187a106c260968707e5061e7f68010805700a40088203187a00ac684876b0dda061c68d8547044e4164015968c830f00a41018c3d002200ac684876b0dda1cf408c8d07023a346407a80d901ae006c0bd959505cd00ae39e8203187a423400bc02900220464683811d1a3203d41018c3d002e346c2a8854d1a2a347426081d500da0b0468789051a21005e218817b00fd00460088d150aa2346c1018c3d2ade004468a855d1a3a15441018c3d1a1a00ac684802901ea1d643c7880b002e402c68c4017802234542ae8d1d0aa2346c6868203187a00a407a811b1a0e05ec0ea82091a1e0d9c1b68d11063253f2008cd0d0056342415a8203187a09840c3873d202a405c00896870496005c1f84011830e1cf4686802b1a120ad41018c3d083e346cb43854d002234720c3c01b01ce059c1018c3d1a1a00ac6848261005203d406c80d700360c2437881871a3a155c2a68d1b083e01ec0208f8924be344a0c3c2b5040630f41308029099a01b40ea8d07062a3dcc1268edb001245fc3cf406d805203d4496402b8036039cb3b81668023133480a802901ea080c61e805f07e60fd420d8011062a213441b4029805634540c3802909c2449468e402984ea34440c3823d005634540368203187a00a41778d0904c2039c1a28d0303ae077c6828d1d0132450c127434587de) (ReplayFast.packedGroup 6 0x13048834f5b8d063f22203c6ed080d3d0e1518fd4912702744494f3b83ca410a788c5bb2a593c3e07b95e69d1700f47454eff8dda56f2035c06b24c53be62be91fe9def16d48ec47b983761ee2777c44b1b711eee0d787ba9db719c49b84ed1822246da75bc0672b21189628886249d5f1374ab94ea78cca4a5274cd3792a793a3e272954e9d1b16f49cd4e518202463264ec16d19392b3e3198ace9c93135484b4e278e4a41ca712c6590cbe138c7124e078872449a701c0571fad37d607c96449bdb075cafa40d5854e0352240c28d2bed01a6034809b044204ac02b803905a207c48e584812019378e0f6926e880b07bc09681b70809372e2cc8f869b8f0b4c32a91ca9b6305c48304da988264bf26d2c4f90d320ffc9fa44b5896a52c420f84170822336a25ac4b51b4a10ac2118ce49b4b3bdc2188cd6896b12d477c4d919d323b4216ac14b028a31ea12ec2d504b935f61cd901c9af719f48c14d79894645ca6b5c72505fe19e4b0e4d498b7a380221bce03076a10da693c6e726864d2416bc2d71c0d3486056811e9a3f19ec9c04d1d8b5e485268dc4010dda14242b14d198da648e268bc7db29e934562b894c49a2713640734d1187ae319a687c631048a3a4225ac4b51e213436285943f223512f639284bc9a171bb42b44d09a0e2059a683c5d325e91cee0ea81d30e7534161a580a10b663d0c14d4bb98daa1b5c5dc4d038dd258243684ced8bb6027c66cc3cd26e532ce2ec945498ff15a4095952a98c30cac19682d50c9930f639092ee9863169ca574bbd9c3a375c0b78ca49757576419e834305aa07b41b2496f8b9e08624acd4f128fa01645974937808a0eecaef80a4925b173435f92e70cb51cce032873282ab055430e49179f76568a489d0e7225524463929232913b22740e381911ae12416260919e91bb0744103489d8b7235c2351c6a70d45226e33295348493176c12790050442014c151824891230d2c1a48af08c77137431d48898dae48aa43accdb0906336240fcd251bd90ece40f83b315552196010803302a1213606e8f6c87674adc40f83b31539212e0a4814318f5207e67692b6903312ec2db847b096515e626683ed103e15e2407c4d308e5201621587ff9d3a41246cc4763824a1d8a3fdc4c924f5093612684c126c91f9e0e3805103891f3e02b805303911f36097937c8f974324972833c8f7f4974a7d47bd825a06623ddc12d03c606623dcc10d017b014405e47b58a32145c7a847a78cde19ac58f479f8cea4e52399d2fd099e1cca3cec04501f2067c93b81828f3700cc00f82388f2f0134044477d975617c23b6c3ab08f11dae2dd94ae8ed319ac3328be48ecf1994963475d8ce24dc4a88856b26891d66392867d23a11d3e34b913a84330ee410c472f8e2612ea393d2010462058c01c468983fe4c7a203c5e3080e186a31ec401269118ee1ce847a8c47587c6004607813a137494745918e220e2a2c5c6cd065512f617d838a896b52c42138ce68903179c464446183c6084222ec6711d4a57b432c425b80d6096a1facc7f1b950fc6284960c87df0d2c3378804874b0d2c33780a10b664fb21a2c18d06860a8c0e1431f820a3fd218dc34f29490c561d785f685e30a04a8842ef8b7a14ec222960085db2d9c31a8a8085cf0d1ca1842c99eb2431c35c42bb803e050ca6142b58cee0a0432f427586360df41b24259807209462f48287049f11ac8ad4249817603740888fb10511090652e85b1180908f601c8f2b078a580206cc0d91fc2046cad084b6847719d43418812844b529c60242038e261c4425884b9030f044405d415f8dae162a0abc68325d1055636583288267130c0f0883681cf0b6494940d5821e014c05f903d0b7e478482e40d3825a4d2a067c105074901b6025916e8057130c07e84830b12060c3bf877d0ffe1d3c22e8009014900a638981ca804f07b46be401b820e45b200bc2c91fda569c180401381fe467a008c675234d001e0038309004e061c68440078022340c1018c3d002e341c0b78007005203d400d8d0d05660adc0098d0b1a22345468f84212bfa0cec39e90f91a09006e00d8d11004e5a7a00dc029023a34640138d09003600446818203187a005c683816f000e034c06780f5058a5a5469080770e7a5a3c9cf40279a1e001c1608d11056a34341bc82bb1a1600a406c89591a32006c0088d03040630f400b8d0702de03d406e80e70676341468f836508660c2403f90092109006e01480df01ba035cb7280171a0e001c01480d7040630f4073969d1a220adcb618d0d1a321d9c7f64017805204646868007056e344415a969e8027001c15b8d110566342c15c8d21056a34243b48f3a800f004401480f5040630f4003801b1a2a009c0098017062a130c262802b1a3a3484684854908c2343cb178d10802701b46868203187a09840098d08802f001c101806d0052047c00b8d171a0e006c68a80111a0630f40998d0901aa1cf43b290170a0248c42ff903710d9005e0088d030406132c264801681ab341c0998d090022340c1018c3d02de01b4014811f1a1a009c003801b1a2a03d403b80d5000a344c7b085ff2bf63e4c4364133804e061a009c013000d01b6013800701a20044681802901ea037c06e80d7040630f4073811d02325b3468c8d071a42130c015816f1a3a342468796ab1a22))) (q (ReplayFast.packedGroup 6 0x72c02a924e90eb21d4628847f0916313a11ec5bd017207240c69185046208ac11e50ff83da525285cc79b03311e966fd82e510861e9487f4019803242e2715c0191c55439600c90e4a20700648814f4180323d02802c019200937e600c8df89a4b006469250ad803242b2772c0191dc9411600c90449c0700647014e258032389216ac01905a9344e00c8d129bc700646f149138032244a947c0192b7d1ed600c87b48c0f0064303472780321c9a3e6c0190f9931ee00c8c7a9dfb006477e484b8032212a3dfc0190f7d245e00c89168e9f00643a7502d803240b292fc01924bd4a1e00c95a0805f006401740e78032039a11ec01904794a0e00c9636a3bb00648ee4d9d80323672940c0192675317600c8c5ca4f70064b0d4f1f80323c7a93bc0192b1149c600c9426a4df0064ac3526d803256a2544c01915111ec600c87b098fb006463e48e38032238a934c0192abd499e00c94c6a28f00648a344f5803213d286bc01921ad499600c94409d1b0064746526380324bfa92bc019261542ee00c90baa4730064948522b803249ba7d0c0191f4142de00c90b6a37700648dd51af803246ba8a1c0192285434600c90d09f7700647dd4f8180323e027a8c0191ea13d5600c8f5481e700640794039803200e2795c0191e553cbe00c8f2ea42b211c372520f869207fc1bb5205877226a2671d0e723a52ba66718a1906962ba2900c3b9145506163368184a3d319ac3328bb2a3c716c451751d9898613aa8e8cd1d23c5466e05c919b03921164a3c51bf8cda199458251bd8dbe415a8dbc6350c4e2a7a8dac0190bb611ac8ad8287236a37e41ed8b34a36b006423585db22b60a1c0558fb107b60f1cb1b425987b209627d8c0192b8e06548f5846b0b6e19c47d884ff22061d3c142865c81570064ae3819723d611ac338833b122619748a184ff015632d28d5c2870679464e27290de97a316e400c8191232647940a48bd0a33f16dc235824f067616828cec0191bf256bc01c5193832239a43e791f32985096600c83e32b8e065c12c518d8da2439e00c90e6a2ff0f6429c516f846245ba5bac3b916e945be00c921723ca09f46fc420f83c606bc107516d86fe5a0a8b1c0190292556a8afc0190cee4254140865d188e00ba625c253272521d643a8c4aa2ab0e541dd423f8b8608fa8a9c72507d145463929210a28b3e4c8b4513b84220e3a89ad233102544c61be8716a24b19ec8f051238b66415a88bc62b276d3a9e3438ea6a22b16d490751138fb65292886c6fd034a3112885c6652905441e26083eca013161c2394de7a01237b24a0c9411bcd44163cf86cf23d5354eace833898570834a9d4bd19bf22b561438342916f0164a6f46298c5222dc615863717a522de318862b17a118a65518ad30c522b5244bc8b719f2225c78948b79aa622dc675510389ee13fc6ce5101848a329287fc62b1e4d43e62de85409dcb521499d4de98d5e1ac49f880dd01e2140c83940139dca3b542668ed51c863b846f48013199d06767298e11033a36da872c09924c9438626d9608a1872cd4a4c4d35811e025469a45978b2e1374a4d4f4181323d0480287bc87e7133c1f950c18daa1b5c604505f897e120c275905f014d42e6795853ea15b2324b0550058da237e628c85170071019e6fc95d5215a01347ba80dd255e035c10f8067060e04ac8024df9809a3dd408b8067218e575406b80dd255e37e410f90b9026a401285ec3a924b937e6aea804d1eea037495780d7043e019c6fc9005aa3a00e26fcc04d1eea037495780d700ce575485e83052aa234963679004903f349440f8df91a5142f60268f7501ba4abc06b821f00ce42f485f87cd060d37e62458df8a17b01347ba8117218e1aca85cd0bf0d6542d61a7834921a9005e1538016912b22543f450b1809a035c7ba50af898a13c2856c31d2ba942ae15a84df23a5429e0b996d102b1425614090daa0af1b4c82b48f789be23da848c197211f146409b508d9ece46d48c850879efa54ca715c09b1c55421604890aea10712fc083815b21413cd65d88bdb076e2fba785c10104ce421c8d44dbf883636fa780cf2d1e6a4c5a751cf0b1d461904780501ba0363df2834c5b30b5e28b2831c5110acd3b9e77394b91d054186285851902a13e567ca8dec80ef00fc07f817500ed416e20a905aa0bb024c159903aa0b744f4020962a9a7b03fc07b8d3ca0b33dcc85e916696630a044a645ef896e17bc2584b1396262fcc3378b30962719b43358b12985b546c598866918594136336866b16193e2e36a8f8aa017402c43450498d265002822c0390bd24c4281bc6dd0c5e1bda81ac4df08e540ce13083b298ab05c462a503186e6409e82d9050a04b1b3c80ec163026d2de680e86350c722de280ed4631521406e91193bca0331bc480c9200a02f03dc965500b902a3b7a802c13718f5400679992969bab366c4558dd49ff72e3c2d88a209fef15d45eb4fe193a219944ea4fdf97fe19946014fd7a6422e8a160d5e50a7d0af616082bd1cd53f565d18a5b03fe27527e2c5bb1f8937d60e78df49a3b19ac68e4d138236344a460c5a91181341e3708d06900b01044024fb7820e458a45bc419116d0bae07d82ea9f4f0404afe4f9f83d2085a7c3c4c526bd3e1633893d29eef098494f4f73898e4e12724c43f1c913db623f96be9ecf) (q (ReplayFast.packedGroup 6 0x2a42702c037004608e26f7c72509b21aa428090e5071d2f364aa8ac6959f14242b64a9d8b5e2ffa4aac62f18391a762be85091c02541c7b08e048b23188c31786272c9a25e2166cacf236e2b3c5e68a9c80d71c942c886b0802f255400b86ef06ae2fc403582cd1c9637bc409818b0d39392e43d86c32b4a392c93d42cd8e4a1d6430788131bdd01ae00b8bf106ae519473182cd16ca078cad2806a859b005c4aa872525462fc443d87bd0b6a0b32731c3570dde1d6419895d30651392e1af8e41866212f26f7c8652ba208e26f4c2ff0d712556ad380168a3f1c9443d8fbb0a3e03ca34ec72510f619c434e86931f761ac2035d24917e20d5c37784f90a0201ac6ab832f102605947bc8de880d701ac4aa81950eb937a627c872510f6342e7dd838e91a718cc31a92b08c3716bc554460f8ce21a4c357415586be0d74191401782aa005c43d814f028e31ec377860e802f055437780170c1f1424368401782aa005c367860f0afa14f2307c155002e1b3c43d83d324ca10042be95808bc7142c36844ad93da18d452b42d58d9e0b54177432389f214040794155802e1bbc43d832309f21a641ff934126761acc30d86cf0bc6055418b83071a5a04b4701415582aa5572191c01708020c8c377860f0c3655ac6b884ad0b95183e68588d306461bbc43d86cf0bc6183c3598de9062e07d418390b70f36380a6f4cd0b11a6183c35983230bc221eca3d833d216e2552685c01711a60954191887b0a0251ec07948d386461bbc00b887b0802187c983869b1d1e4d0c2f280f30a02234c1968d0b18f6065c182908e9a1721ec00f808124be1142469c40110f6058c2a693c118f522961b093828e4f06541b1833e8647005c377887b114a13e4961869926821acc2f285e326ea5574191831d0e4d2296200933110f654746f4825300722294349939f062e234a452c4010dde2294685831d26e937a6200933110f6187c983869b0d9e31ecaa480f30a02020402d84509a17095420086ef10f6229436785e126ea552419180f30a021acc85b9500998f053c7b74901a5225274476d37923d22f3a446c6390c662b1a0aac29d0679005e00b8685111a14246f786ef198e3cdc2e1834d26fa055430b939b0ad9055628486ef10f60cbc0b1930f0f7e08c474f833c802f37bc0aa85c311da22342038de902aa152430f8255114a1784284887b11a61efc0a3902503de372c480853f07c619ec88186b3096e043c00b49018e2a1c4c89086ae91a708c4a354155911a1424377815511a60c749ba930e91a72de444684071bd237bc8f388730fb6142443d861f2a6615442f2959d069a234c10993b506e60dd41a482dd0d66462c37e89ec91a705342de853f00b61ec20aac88d080e055412985090dde21ec4698901266215b401c83231a16084c9da8e409a1716f40a5805b0a7d2406308961491a718642b141558a121bbc30f937122fe0cb4a77816302a922366f7888d0b86234c6f7888d1202094c3778e4b080e1bcc43d85851a160c747318e67a2c60c1a480c6ef1201392e36785550c35342e9af8d0a911b37bc43d8e4b111a094c30b860f215a1bcc2c28565063a3cf4731c213276a38fa446c6850de63cdc1a6959d26922232725cdef0dde21ec2038e4b0ce2178434e8edb1aae186c62586d1215a554487082551cc6458c2df80b529f21f3c06c90e49c9737bc3798e4b26c2398e379858504264ed471f8e671cc60c5c973536184a6101c43d91630b0a0c1c18e8f7d276242b2725cdef0de654cc367858526c2421c9d88213276a399c73187191c7e0c6472553b58a8618d431c8bc4a76308c4409539f9e7a596a9cdc547217d4e567018306a7271e6cb2d5385a2c6072a9c1c36301e54dd636786110ad945fe377861f0aa20cb2480c9010c3d37be43d856f26b237bc284937d26ea3a3c2da921b2ad645fc0a38c7aa6fb142437791890ac537be9ac856f1bd3101c43d8de91bde051c63d8c4b007137be2848def0a794d86377887b29ca158c0b18c7b26c218726f4c509029e08c48bf93ab0e2a1c4c6f45379a3d2199c5d753758c2e183c68581652ad6412a9b8ccef0c3d4d86377935f8c221b420aac4090a1221eca998c7b02aa03cc8bf87150e264d2c17e85bb1bd145feb03853a82ab03740aa86b3269645fc8935359a69e4d4e5e2863515354d3e31c86330ae22ada9a5c7150e261ac2480c5c30aba24029a4c6cf0ab24c1a446d18911194d16701853ea687172474753418d320ffc30f533b8ce21a728ead1d526c141861ab935917e134163378d049edf051c01c42cd8dde5744ad390610f7e1b443cd812d0bc23dbcadd41558dde0b2c1668154a66f094c983532f828a00e2990cc7b20094c7e6fc87bea62b16c452b530b869234ea97fc5131df94bf618392f5825a0542496c34d12594bbe1308c80a56329ac95889e4a5d311c415a52e78e32392a965d147067904fe0b4813ea58f0d1c68c52bf846247cc0c68ce2a57b06448f6916f03ea48da95bc2310071478e8f18bb6a5630d2ca1852ad88e21962954c0b90b7e071a8d3d5d92a65466e2df919a8d3b1a7499b84db234d4a8e6bd85bd22694a8685c8faa979b18bc5e648239046163a94fc66d29394a6641c884f0c894a562848efca5273cac29d5291945e16cc5d6524f8a7e143c2869185846231461158038989f) (ReplayFast.packedGroup 6 0x2a9637684010afa142463f950694fb07d40f88564831308bc7a89163031129863598fed0c3d2916392851f23aa1cd6105838e85db204c1764407942616cc5a942ed85da169c18f84072b2e2f7433d84fb0796350425d873508a23e8c2859115029e02ec8c49408880f0bb418f840726ce4faa203c2ed0de6101c55286351489101e1768a61063e13ec53e856f0e1a3fec46c840694fb0c7c79e863516b1101e00b840714f9298618f82ed14c2565ca328bdda88618d45b7d4451551298639282ed0b4e1bcc5308aa50c6a4844522cb6f17ba16cc5224b6f8b6216bc51d4a618e4a19ec7e4942a85db005c1768a61063e319c1ea8679045e05543798fab025a5092530c31f05da369433c822f1ad64d3c28f48d99e5a21cc3ed8f0127fa53d2440cd1710e5187630e8ae30cca2b9230ec6690cda2dba176c2ed002e1bcc19c861c903b015c01c461da72621ec183879b095b053c94a42ed85da12b22a0d45114c10bb6176834b14e218d459342ed903a41cc18f861d28ca2c3c17686df002e1b4c42c949d111615bc3cd83052436150446c833e8a830d347f7871d0d0a1acc9a5861f0a02381c2a0481da0e61874a328b0f0e4a0e440fc86d311021e1c1838fab02722072839c31f002e41ca30ec2ed0dbe18741a58017063e41cc39286f32b161a2c7e6913b10ce472c79992f0a6a70de49fc513b81ba0d6489d534f81da0a2498a507385f221ec7f691cb26824c547dd461da69e2c3c18f872528021a647cc82ff0cc613ec839887b0c3a03ca9a7c2ed0dbe0c7c00b879b293a15bc37684012a561b3c9a4d4d91e5d4d162b786ed08024ef4310531586b60cf2176c01705d94bc6978833ca1b34d2c86c86b91a260e42978c87b069a0d6c1ac871d06465052964c3230d652a9655285b1268918f6376863c96b32d647f1d31517fd3cf65ac8a6994d22ad25acc4fb079635047f1934894fb005c53e8b58863f3cf418f9566a3d3222c4279482a37f297c2d98bee966719bc3338b32a3670d2c4f84f3d863e3cf21c0c18d151207241a181c5015a0e0499c92569efb1b4c7e691b310d137fe2de9540911b0434157453b8b7a0534abc853b0a1e3d4218fc31f15e622349a94bcfa37e2c043348bce91a71a0c8a4488d91a608cc4464d7f82220aba68fc2a723d133969648d7f19ae10946724b7982224fa2469c8d3063e2bce2ec893a91a7005c18f88d315e62d2e379939895e7234c31993910c66295c5798633002e2d9c52b8b9f27464e1a579ca0515a30d2c57948d390260c7c39286330c7229cc4698ad113de25e433486df069615dca4e85ad0b662afc68f8aaa95431b6c38e4a998cfe3f2253dc2e529e929a62d889ec92030d2c1a48a6891b30664345c0ed0c3b0d6ca9844078b62284a18fc31f18ce1bb402d85d910f608bc8629280863f4d6453d8bc514f6234c31c861d0516005c379887b11b2236c56891e710ce3ccc4808b7906723c0476383070d0a1a2c1158407063e458c1a489ee94f7005c37986330c3a24048f3886910f618d453d8a9915422de419c86651e024c2c183868513ca08ac2039162920319f43ac86c3204a136434d91d5067e569408d90e4863f3cb443987db1e0213449c394f503aa0c7a469c017150618e45a5461d9bfe1bb47be9359069a005c43d8f370d0a234c183879b1fde015c63d861c91a7479c43486db0de6005c19c91d50cf6204c469890114620d2c5804f7d869a1bcc3768017269e3cdc97886850b863fbc7d5861d1d7216147be4dff8de6005c19e95d91956472c11093b100ae037434d82c7031e0c1c9a583391bfe47829d8c6990812187a469c63323c6234a295c5f90a554e6e58a85a916390f1e1e39640a707551c0a8537d80a6015c0e5490d8cf233641e685dd12194aee28a92baa6f30f5cb2053719e5614e29b0cdf90b394d7e5f485af18014d267d1844c954b2a942d989e8a68b16bc4f3527b803e0f7493d5307858e1ac293dd3a710f617f436786cb268946ce42c963d296d3fa60a2960080d7176caa84017802e19e493d806b117a177c43d93a7198e3be2035c01710f601ac747c5db24cd063e14482c7236501ae00b82331026005c93d8e8f046601ac0c791c3260e3fa444889ed0c5e29627f4d4b528b1055643d926323ba17f2035c22f066257446b5887b0de23fa40358f751ea2498c0aa83f908a14d0e34a9332a60f4c1c30d85af0c5e2fa28e1c6230c5e470c983533b85fa1aca983cc010c5e2ad2961cc690c1225a293fc6ef0d36095430e418f99b2177c2ee86cb0d9e0f3459a84fb26ce21ec33c8f51046e08cc7f4890d01064b9c22b927f26aa458c7d192c3031e04da486c4b31032557448652e7817640f469b4fe98662569c0958fe8a58733642ee86cb0d9e058c2a88eb724fd4aee378957e945729640ff89d293f727ec3378a2aa563281c3378a3c8a5714ac368527b9d1e3cf4ab34fdd96ca3f72932d3e9055d47a676886b2a3ab1c941a683791c8a3cda035c06b065146de3048960a2ff3d442ee9266a2432064870d4190965423e2ef8cc6a04b3bb443d86c30eb2344c25e4fe9865a3fa4195406baaa64aec035501b8bba406a7b7c4ff09ee03ca79ec6390c5b18b45644e8f802e176443d9266940b0d1c1a48a049cc73ee4aa84bcda3aa47b200bc017179a005ca864e4baa1a2f325d3cba70c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3a50cc95f143201d4379833925623df4512879722011dee68d93a30466095c3bd86f306721b7c37a88730fb621a41098e430a8635949da81ff13122714334930aa76b0c6c5014d658a861bcc19c95971bd644a4515477b9a361bcc19c93a30466095c1098e430a861dec57ac3071f5608dc97a477bab2e44fc11b8deb018244a46b2877b15e9286ea238a1b0cce2d729d1cd1b26eb08cc409468986921a2268dc25726ea346c9c84f7d9fde3df29c8c6f30672084c9388e429a37204c9ba825727222d2c68d4efd8b0a3b8a75ecef518fa055a68dc2310de60ce443d822b1cce0c1c0a181390dbe1bd443488150a263bf475e93a31dbe346c60a53a39a36301a9c8cb9f26eb095c36f9516a6b321a441d93be95d7199c575534fa90628929a2cdb9082a333a4ffc349068e27fa97ecdc319fa05d473252bf86920d1c4fb527194ae4e8c5cf516f81e249c2876c0f721d9064e0168192a037176480d50af90f64afa11ec14d047934ae365937497a334ac5e846299a5645ba166c2cd0c51042608490ae890303dc2405209820e4bf2482c0ff120914ee96e853a9897179462550c18b7248227cfc11b1f3d0f1e2ee83c69a6b024469a4ff38da64302788c50d1e2131768a38c5c81b3017c7f940af815e0362075c05f01d549b6a49926c92b31ba44ac477d8cda1df21f7c5b307dd070603081c081d3040c074527181ca49c2876c04521d9238e36788e28c4b1b3c312424d883609323b1c1790ec54c1e08296908037075400d402b83b600aa941d49325054bf626095caa5e3524ca9f4fd79faa199452b93a31fad4b9e7678ed5081e3b8258dc34b16354ac6385893b0b9a17649ef82ec95b3257c1a5897e941b28341a58ad89e3322445104a2795da0d2c50e49fd93fa286c1a58aea93fb0d1c1a489fc9413282457b834b144d28261a3834914113c260ff93e699ff3c2478c841519fd3bc67788cd5082a3baa93dd0c500b20f9a4dbc3b7076a26da597c231165d493637684010a1215f4a95402581ae038410b8024a3ff21ec1838147252937f60b58dfca3874b142888efc8c773e8c31d856c9c2f46f45b348839c2e370c732888319f9466e52d85b317d544ee12b8d18a14b1004376850918fe47f2847c3af23353fa652b834b164d3bfe52b8349173d28162de8a048c37186c55a4e4b8c7a5344a6a4d1b8d0e3c02530c2a7249926f62be8d1a92d730042d88a5887f70444932431f92d616cc4de42ef93260d3c4d0425784ae3fa40aa425b8afa47f212bc31f02aa095c12d82ef0d3221ec68b801702aa0c7c12b867d04b61ae43898aa485df1d6400b86f310f608ac53083fb13e50b560f690a484b7095c0aa831f10f6392c2de82d5029a493c17784390d9a143c12d86209c97055418f84f90a0213ec33e801710f6345c932827917ba0c8a28fc22b0a3d291617b829d07ff0cf4623836484af05541198e4b063e005c12b84f90d320ffc530451f8672399a12bc1550a3e1d64432831f002e21ec118908f01ba53f411582571dfe2a2228fc15510ca19f418f801710f6140489d82fb0d86409428f869b0416095cad290ef268a291289dc31f0a0205548478864a1af1bcc19c508f802e21ec118822b20e6423ca09923707f6063401c508f802e2f72839c33f067a062c9eb80f297bb10045ee4865863e2194280815501b603743ac801706ca1bcc118833f06724bf2432c15510ca3fa61198e4a90cb0c7c0aa886509f21d6400b80ef01e20d949a08f7dabb20cf279ec199067d3cbe9f18c1e9c4f0654a3d85a09a2f42dc14e8c4683270cf419f8279032603ca12bc22b04ad21960aa82331c96055418f80170de61bb42008d1706720c1c43282311e5e0544096812b1bd315b46d2d47b246d345e200867d17ba147a685c51502c2064c09b4bdd8dda51ec623827d1e5e15b40f88ba79d720cfa5acc5011bd12b462b3843b0ad9206633c84fb079a33647cc903d0bba2062557c67910f62a762de88bd07a249ec3678fe923b92a4e4c8857516ad29de9319372940b0534a83415590260552486ca9d17cd177e9e1904708a50bb65028ad1144505560aa82ed063e177c2b7890d1c95278e5d386270c6a2a4a486c87b0cf222f49d3908f23fd177e0aa8017063e1bcc43d890d0cf222f49d385df13c627ce663942493c7243418f8155117a177c36586cf0cf24e9c43d8cc7060e4754392833d0f1a4c1c8e5490d85da392a0aacd1702a9240648089e3068e27820aac15505da1b6c48693eb1f9a29dc43488670e1621447998a070c5e520c48089f2940f2abc503834714492abe1a4834b15e924360aa82ed063e13ec4868e4a82ab2abc39282ed063e164433c921116b2170411b822f1f56065c0aa4b598e4a48446b5867909f63e642db8e270d5e2d64345909e9667065ca334aaf85da3694392831f10f6392c33c8d6b242217045ee91d51be60cf4685822109f2063a53bd459166618bc79e8f7d155e19bc53b4f3d93ce199c4f94da58e4a0bb418f867b09f63e6483e86af05fe03bc26f86850bde2d642db8f37069a42e419f490d921a350602992e69a2f0bb48e14b33a5622ccc7be8bf49a171c941088d0a97bb35ac33c872510f608dc1178155006a0c1c096812f23c217045ee86af20fa139426f85a497bb1c9427c93cd0b4a3d9486b81f507192d661e6903d0965) (q (ReplayFast.packedGroup 6 0x54250cc0dd01da0842320c6411d46105450c4a85853a533253dc03f007a001a104c0ff0411225e67288968c8333cc65b86411a01287683f924494371b3c366934894333c6c78686411d5126e64dc8a19086610946614a19999e109c76749e99b2227a49d08cc8942f19fc8a44a0d998e0c1a4fbcab108b62b124e0c9c11d9927a69b6840f1985278604b809d0965226e36a889a93b70c1c4e3c0571ee1270666584151da526e67708cc9085a3b2a422c8450ded26962d585b31499267e4f585a913d1266650e85ad171926562d685ab147126364f685ad157925ee4cf8575171d03a626180e892c74afc506495f980616c452d495d832e0d0a4a5cedf110a04e4847431f8b620c7a47ec66916b923861da8b74917b16d4b2848b5a94a2afa3bdcbff0b52303239cd2d12c9d1be6a528b268c3b16bc58643f1820601e218fc5a9143d0b9e1a18c470f7909ae1e38f5083fb09ac5b5826b13aa07f413582e70dbe095c37b88730fb63f549f38a5a85cf09ac5d141fd83fa15d41358b4b180509ae135899104d607f4549831f03fa15dc135856f04ae0b9c59e83f114262d242038b5306920f4433390a520ae1b745b442e7863e07f42bb826b0ade095c59e8b6714262d2417386650692169c7c59057075e1b748528b68863f07f41358b4b15250b9e5b38b490cca2a9470092b516d109ae0fe82570dbe09ac173831f0c3a1be443894f30cd2415c4e285b112d11be618f82e703fa552c135897f0cd2095c828886910ce21447999483134625b43bd952f13410c7e173826b03fa095c30e831f0dbe1bdc43987db0aea2c5452181ff0f422ad230ec26b10250c7e0fe857505ce09ac36f82572a962bb433486f710d2219c4288f33063e520c3bd8b92863f1b7c5c8948f15150b9e13586df03fa15bc12b86d305ce0c7c30e873910e21bdc43483f10df225a239cc61d063e0b9c13586df03fa095c4bf895f15b219a42b783f12246266230ec31f03fa15bc29d431f85ce09ac36f81fd0ade095c30e86f710d220ec284950b063e1ce41d7930d13a10c7e43886df04ae2c3c18f91bc90e30d241a3895c863f1bdc43588690da60c7c94483af234a21c4b1e85ad137121c64b3958d12c5187645a82e784d607f42bb82e70c3a1b7c12b86f710d215bc36983f1296a21c457f8bad068e204cb1e8a2e90e30f44b288d490b4e46f41a4834714050b9e37981fd27321b7c12b861d0dee21cc3ed857704d60b9c57f89e1145d0b9e12b913f161e0b9c17694431c2d0b9e36f86f710d24a241d78e010b4e0b9c8de8349140518760fe857704d61b7c2b782570da61bdc4348b77227e3f445c18f192c7a2882135c23310e209ac30e81fd04ae25a496a8665133e0d248de85b1138922d64d085d10cca1b7c12b8f4890e308cc135861d0dbe07f42b78257133e14244b4834910e23f848de48718b4e51844e846f9ac7a26ea135c1fd0aea18741358b8f0aea290c1a481ff04ae0d3cb12426b83fa15dc30e82570df208cc36f86f710e61f6c1358f09145d09ae36f826b227e4f8c8de85a72886517c700426b8e1609ac77f46f983fa15dc36f825716ee08cc5cf913f1706199c135461d8dbe095c37981fd273208cc96a866504d717447a441fd84ae1bcc19c826b03fa2a145a089950df621a443988150fb6187457282e5294a483c1a68a1729d62d6c18391ed02723b7c5b1461d84ae09ac37983390c3a095c13581fd0df621a440a88fd0de60ce418394eb02722d6c76f92bd16c507f613586f30672095c36f86f510e61f6c0fe89a512f61be44c682e5294a0d347be9531067a0cfc1638eb91bb91be612b86f3067209ac0fe86f9116a095c36f86f510d22054a7589c7060e08cc11581391cce276c76f8d1d139e27042dc81910a2e119c2d1477380ae32aa0fec26b04ae07f437986f9867218767ea82131c8507f6409823304d60a2c30e819b04ae1b7c37a88730fb6219c79986f306721be43b98c1f0cd62fac2df80b91596253c4a5834f1d8e3c04a7a938709a20b7417182e903f207f483b9301038e1d2c19d80a91ab11dce5a586f904d6187412b86df0dea219c79987731d8e41542e1862928591dce1358c028df31bcc19c826b04ae1b7c37a886910761c2c3868b4b10f60c1c09c8c03257a1dcc37c85f1182d1dce434881504d61b142918c028c3b2e8c135c26b1322095c50d86fb10e61f6c1358d1b15021874172920f1425187612b826b1432346c50d86f30672187454086fb10e21dcc43492bf0da627dc0ff963d15ba2bd447085bb07ae08dc1178019198e04e42ee817d117a01d456d461d84ae1bec43987db0c3a29ec57082e51a0e483c50a4d65806e00d42ee8a769a3728644094d078cd24b5a53dd2d71505286e1358b3c943308cc12b826b143219945b34a19a5ae2d9a4f0c1ff25f51dee1178e4a84d709ac68d93a30466095c3bd86df0dea0d2443987db13c2286453d898894331b7c37a88730fb63c224f0c6df0dea21cc3ed854327cd1dee9d1826b1a3608cc12b86df0dea21cc3ed93b504ae1b7c37a88730fb6150c97d89e084d7095c68d93a30ef608cc13549f9848a341a135c6f306723bf44fc899f0dbe1bd4547886f0f462bc4334834b16ee01d4135944716b909ae1eb8c6704d609145d049f98dbe1bd44348a8f10ce3ccc42889f90cd2286450d83d718ce) (ReplayFast.packedGroup 6 0xdf41c38e050a7a225c2a785452c2a3e241c286531c6617ac33886ae8ca7355c53d453d80860cc47f6903d060a0de41c2838305ba0cdc19e833f05f2472c75c860f0ce20b3435786531b8e14f44ad89b1135226bc4b089810b9e0d2c050877c8a7b32bc43a853c870f010c17d833706fa010c18283790f3616145b291151e790df6021838510f627741be8387046e08bc11985fb043a2874021833106f20e1443d82f905fe1abc19e8a6ba3960cfc3a78eb903de159250ed1110d5d0df61c3887b066227741178237043a0c140218379070a19e490893730d5e0df42ee8e3293bb010c4ee82fb2a4d2776021830506f20e1419889dd067a0a7416391cb1c0a183c91986710d5e38cc1be49dd80860cc47f68379067a0cfc14e82c71d72434470286a9210e45d42b24593a24e555c5d38564870f010c1bc8331023a449c19e833f058e3ae4868856486fb47f42e0833f1d72164c2b2404386fa0e1c021867b0d7228647cd84ff16e90df61be95a292fb397c20d8e5892b737540ba816f1b09228e7e2858491071ae435884ff09ee0b648778e1301e50df6021837d1a39219667c8b4b086a10a42178cda902f176c3398e248c43205c83f93cb143914f65728b44886f3eac34590b8833b443462d4155ac2a1882021c04302aa3e6c84b8a190eb210da0aac337033a1614a548043060a0cc41b381551bd614f43a8c2cd1cca33f46e18ec31d3605d4820415590f60554304c237045e08762ec814082ab0cdc0ce85852952010c182887b06620f7c3928155045608c43ac86c30cfa050426c85030c1a044440b88f30c12220c4328a3482ab4ffc3cd94a90b0a1c941c78fef1f523ff46348751043a05544be863713b906760ce8f9b212e454c451819d1f36425c1c38043060a1d64a94871520f9228e0ce8f9b212e0c143ac85091f362bcc84b83872a4e346a0cec19d15e6010c29ec72520d906760218305033a14f4392867d114514f6a94871503431c4c451419d90f61bb40ce95e5223a497a0cec3050a12010c88a853f0e2a1c4c1c7819d003e08c47d4955901b64eea0cec3050a1214fc49d85cd06621c4c1c78fef0dda3e2429e8337047214fc389838f069a1c542b795590d721ac408884e90d0a46244798f370342067462d8c450dfa06940ba8968833b2a8c0ce89f48343320c5318a3528ae068221bd1cb264d06865318437148106766998c83082a0684003819d033e361a29ec53d0da2016caf6404380860e1c7cd9097018319c435c4043866e010ca548585060a0cc43b082370466176c3398b352442030432f8faf12b6568c7fe833b18d246da4adc3e107363ebca54858510be1c945b2838f02ce0cec961476187be15dc6f582cd1d3633f476190331e0d15de2f08cc282834e2c09fd2ff0071010e09f867300860e1c7cd95648087356409f8673274e050443d8f51166a14242ed86d1046608dc06083311bd60c140218a97243647d4389838f0aee3ae454d8c5b188a1bf43b081a502ea25823b0cc41145d15dea508565067635c432d4141a46238cc7524043827e21ec33993a71ea2048459a85090bb61b44119823701820cc46ac8deb0a360c1419b8a6b0aa63ae42af921b23ea217c389880f071e010c0a08c5b188a1bf403a81a512d105060a08577083e34cc4ad41418c1247544fa40439562316c62286fd1882010c0a087610eee43a4af44ab19a0e18246448cfb211233c2535c30514d62a5e29891e094d7486c42f856516ca3d7243bcdbd1b6a36ca329ca6b197219bc54b419d9b2610546ca413f86623564182887b027e1b2c0ce8b2f249e1c4c33b934b2ab21ae43298d7e833b179c365879b2a52343438987152696556435c84d901b6059c2e59618827f0cdc1988305027e19dc39295590d72044484a413f8a121b446ac8deb0a36549ca9491fd222a58542a585530ade1c4c38a8e052a4e1e6c16683671f0a4d2caac86b908e61a1406d8111212e44ac0cc838f04da430c1a6803b1562316c6228e09027e28c45198a3513f6413a09fcc5b0dfa33fc0ce813f191633cc43b8c8095632ac4680819d171a0ed461789ef074a29ca6acc5e1127533e65a58d590856108c67c4d5999be10c47824d3d806a0f9268ec87b0cf647849a586b909b213fc8a34d1ba59a14fa185c30b1501344e91995549a0f15dc4bb4c659ca6319466f4d01978a061465c45778aee2b325a5cb4b1a0210942138cfc9a0333d42168f2099cb16f42df83de999f027c1ef4cc98e4a4d2c1c88d13071522ae4558c8099871a4c8d3951099732a5c5358aa313ca16cc1a58d18971b2e3420a9376827f105469e8df71b7634cc09f8e58833b37c466f8db71c2206748a04b6396c6329265bd5d1195649225d1cf9b212d2e4e2dd84b882e739fc0b98dd693833b244e04b91ad8e427407b8d608c0b2e4430186051dad2e4673c86011d092e3621684151cb238548358d6e96eb43949064b6b99562d6a5b1ce79083639f2558cfe715612d6e32d865d013a439a5a5cf071e0610cc66e4a7b85f24d4a4dac05907c923f6110818e8ea3478c47e421d9b863ab47328cfd1aea3a6c761821d034a29ec3a848fd936a055447e49b385460d0a47ec9b312c226044da834b11f92d0657a939295db015c7c486d11c06177411c4ae5848a2ec256eceb31d62105465c4aa5aa4a0f92545c0350046))) (q (ReplayFast.packedGroup 6 0x8bc53b499f933e16b42d88ab2988704742814a77a3ba29da5b5c79b16d531062db9124943328641c74c33966a095a617cc0507722fb25eccf6f0d652f4614082e697873b54767934525cd2ebe36a90fc971b116c35d42c18a12541c1604b759b023792407c80f0d5d2d3e0038c4302d6348a5a5c65b0cba179c239495192a2363c648816b1b912cbe1e48cc696331d3c32d4aed95da591a58bc03908e2244a584cb5b0136439c95680389353051c0a78039218a26a254bd2d1152d2c0635f866095eb061c2584aed8d9e560a572c1ff14052b6616e8e4495631a4c2f094ca8efb1df452e4aa5814230ca4b0c7a717c1205e40b896115f12a66a338a6b0f792a5e87385e292c3205c4b049a7934e1df45144a8b96fe2d3c85a8a3494f719ec27d83cb2b6d29ae0768289188d291e5ea8bb508b62f0a518c5c30d0a4412516c1911b4a2f4243bceb9246e07c60f8833e90eb472c1ff481f90ee21d40b5881e944f0f0466349b18a6a26c250ed231222219624adcdad19a205d472348ab92b622ac6364a1799aa39340ba8dae8ea31d44a2349af935e3bc24eeca2d240228c24d7c9af19a2108477449af885a104c66949ab935648144d749b1951626d24d4c14f26e11c8e64987231c6d26661a38f44930306442dc851708e2168a4b3c0f1271d2596289941a875b1b3436583ac8a3b21fc444921f107e14724b0c349141524661a7954c92132424335866d161106160c28baf0cde2c02484cb170cde2f6218fc31f1331228e3368bfe90e327fc513485f8cda594a40bc34b068e28a23bec1ff17491d8636796471e551d461a784068e47105471c46618daa4e92329c87115b1164e75c9109067d136e27184db0cc1153e4b285b10b52259a273d6472159125e234915a88f7291c1a58b188807062c1c6c35b067d00463cb8010865b46042b440138a8e0cb2008c01300220e34392922f1dda06f418343918456399a1c6c01300220e34391809e871b21ec00980110e4a381418391631f5a125c409438ba222217a1c2d3fb176d0bfe16c9532802700443918011204a0bfcae895a70026004437884e70a12051c7c48aed121208e217fc013002219ec89282ff10f61c9486c42ff80220c1c1c282fb002619ec39282ff28de0e2c8ba83c71c090e2e9188a1d09650e16008830700220bec43d86ed08f6164a17fc47b00260044392867b1f920bfc1c8838b070a100c18343858cf61c946b8902285ff0044183801108f621ec32986cb05fe1c942c283851eca0e3453e8fbb09ba153a329c01108f621ec17d8593a7263d5457686d10256161480d447ba8ca004a021cf51274e1c54abc40138026004439140138e4a004402182fb05fe004cad395d10de211ec273c58513b64e4c80d938288f71bc42849311028e3e24576823901ca19e457985db0a0641f2201d0eb1231004e23d80ef0026010c17f82fb10f6004420184db2726205c57a44038022010c23d801308060c1c2c289db070a4ef42a74403802211ec00984dd070b16144ed856480270e1402182fb10f61c94008850908f603bc7cd830700ae051c80691ff15da1b2c00984db09c2100c77b8a0d0f7a3eb2009c0130a9e139c2b285330d45153e07784e50b8e1ef49468d2c802713742b2853324220b34009447b8086004417c82ff10f603cc392847b071a078c19f447b80860bfc43d9146870b010c17f86ab00220c1c5b2900d1b4e449c1c1d5570ac9010e00887250722010c2c28f9b212e286418380570a6647fc68940438e4a00441c88f9b212e454c008872507223e6c84b872507160e440f380430cfa19c49c99527234a4a82021c7250d710046008951900220cdc04f8043070600441c28ce507be45cc0a68c4e870b00440218379070a21ec17d82ff08f6449c40990730ce2588223dc2ff05f20bec00882a9066e16141bc838510f60cc4409833d067e19c45358eb908f61aba24cc813067e125e0db9232870f370c6fe8cfc808700440218337013d010e008804307be0df639292a28087004402183370b0a0aa628493888087004402187250eb208760608812808700441988725008651fc2c940438e4a00447e8833729520cc41bd8043224e044418287610396070c38a88f31025010e1bd80111fa20cdca54833106ce0c147f787610ea2204c3768a1b068a54aa008c04306f20e1443d8337055200441be8387092e3ecc13583c70cfe2a641ed822f0b0a08741828233143a0cf468592f1291615947ce8e2b1d49125e1548043070a0cdc24b84990d0645242c2449980860aa4008838500b63f14552449780860aa4008837d0eb20044154830500b64eac5524387893e57e21bec4a51af100461548043070a21ec19b801104d60f1c50b8a99166a590428a8585207a1b2c2ec901b295612cc8ba95dd26d1004602182fb00220aa40218385066e228a008c2a900860de4198903d1fda1e6c00884b3067a0cfc75c8efb06fa1592008c04306620de45d3804305520e1c702837910f611ec8ba833d058e472c349801088f704742b2947b09ae31721c3c499092e45ca1bed231074624cc26d86ed2d9e418c23d42a986fa0e1c1548043066e17ec8b985310b090e1e1548233070d14f68ba8e330d5d0e1e021837905522cd4117948b06790aa61be8043070a0e1c1ef85310e2e0aa4a93438780860bec02183311fda) (q (ReplayFast.packedGroup 6 0x46ac54442018cda1982094c8e1025208040fe85ed2a1a27540fe85e10d261bcc3cf891e91c308040fe812911c2275633a91cf05021d444b38db50d2e4254359849b0cb92386470820103fa1bcc2f6891f9906242e19c963091c308040fe81290b6e2bb4055820103fa04a436d890b123e242c10081fd02521b6c37b88671e6623841008af0923f11ac76d86f710d220ec336891f24861bdc43987db069e5294564491f951e37ec5d0490b840207f4094846b1db62b8436d86f710d220ec5408dfb16d1238698b8a311d8d1d4614083fe84b309647d842018402095c09480110c6a189c43d85ed0e4a310447090491f8a50ac36d859114e61d4494f48e18e4a0bec3ac86c309ee13fc34b9147050249b23d1c5b7258a02aa100c20108f604a2307d31313a911ee00884fb0eb110de3ee90a08403080409485ed188210da100c011025213ec307847b025219d439291490022412482887a3069623841008b1491c341440948c4108f61c9400890490f460d2c58e47a390d220ec50189ed1bf62962055c46b056a473c36780aa8dcb2c742d68a0288f741444348129224a00442d384fb286211ec307d2610d0a566c79c447b8252310489285bb162a2c74100c6db14064c4c4c441298bda08040948635155104a623d860f03fa1b6c82888671e6604a4174c92d1e9104a630781fd08f6566c79c8685123e1c2c82888670f8a21bc3d185ed0402183c0fe847b2b363ce49b584d112422aa451c8b5317d22e0c79382450d1e589418782e9061a07ec0ff81292051183e372860f0e1617b410086db1e9217445f546e588f6183c38586db20a2278c7a4460f8dca2c042d389110c1d1b962f682010cca2fac23d89e70bda080423d9051155221bc424866305f61c945a98be90b9e391437248d1aa2a464223dc5ed040211ec313863504ae15dc556447b8bda080423d85ed161e183c4858b008c1f47ec8cd447b8bda15dc100904d209e2fa2100c66b0402189c31a847b0c1e095c46888e10d3f0a0448f869f07fd183e48088d088f7080423d825713ce543223dc011040218d4313825710f611ec3078751a36629ca23dc011040211ec12b8d592a1911ee100863516de095c335945915621642100c47b040227c40fe4201840211ec335904f03fa414443987db0ea22c045039511195650fc68047518b66511c5b78751294a280a100c47b03fa08044f8c6db00ba1bdc4f1c8671e6624b2100c66b08f64fac580904f03fa281c5588200925b19dc8e78281125911ee23d89e313e127fe6f7838c93e3004433586db20a2017443485d1107617dc1d783b9180626fe4df902493c7244433586db209e01742e689e30b6a2c6a4f1c9e313cf1a4c36149e385f64b8433e80110c46277655591ce88f711ec008866b0db6414402e88690ba220ec8cd85f71a320ebc1dc8a490d163eac85c85b51c0111ee48885a70ce21c94008866b20a234648278869107617dc1d783b908f64e046419631137f0c1412d447b90f60044307847a92171b6c4f38f49069617445884907947a26fc9898bda91c3278c1a489f091a307f4547944511a10806335904f03fa18fc8288869107617dc1dc83b511c2277448389ff121641a41008b4696370a048f98da7188e00d40cc4a49963629226eec3072c620b9a6ead243200220e256cc45904da197a38ec6630e16219c4398f330fb61c7456c83709b9f1bc443d918c947f402c37d45278772149a4f3c6db147e523c4f34dc9802e34626abc5e124b52c662d98b0091a318fc54089ed11a22354100c6d3216a0d3c7a981fb0402355c7a582b909a24b6a4dbc67101da0b4458c49ab936e26aa6e1d1472b4936feb1991b49b7b00d495d4dad84c236b224bc5e7092d0e060198380831303840c44dbb90f64af2411c5ad10451cce20987329b6f041c83a40af8b7e02ba6dac87b1a2d36ce0168d168d3b26f434e4daf958246726d6c4c11b7d1e760e7879c9b4f0ad48558472847f18a411f91ec96032c0482b460f8bc21c9476d860f1a021c6c91983230b2a0e3253ac3b90bed29ce539862714e936967f48d189b232f9c3378b2695570d341ad83591e6e0c8ca644a6d94da2aaa560c099013a168255bd1e710d2205455b86270c6a2b044428ab8956f2adc3178c07110a30524c1c9090aea217eb2b885f1305361e285925a9b0b31f49b04d818de2058c28a94169aff058c6304b8981fa417a57bc16b1b9d2bae5c48aeb15ed35e62ed86730cbe4d0c4a64d6f84a60cba6b0d24917e24b049ab83269aaf1b4c36d888687ab0f541e18a889a670a1c3d84d2389b2432268ed067202d346e37692809a270a0c9654a6d8cd619b45364aab94e619bc5554d0da0ae1644a2c4d018d26544476d95d90ad6187a67fc2651ce133ee07080992b4e025c06b954299f3431464049db89ea12ea097c15113b604bc6304cf38106431c1574cf1a18a419266ad0bf2aa5334e9188e330cb9330e79893570acd32e623280f2852b0d1c14a9521294932460ad8f22956f2adc4428abe99174a649df4c89a8ce29ac7984c838686311c85c4c819f12461a636d2dd029a493c1e983c118a129860298a6098bb30048e88be88a7714ec295908a97ef4f845fb44a98cfa037417b82d124ca0abc25486b4944f4b448d28a272435141631585d10a0a4852627c6cf0cb131161158a0c94ef) (ReplayFast.packedGroup 6 0x177639793730bba176c9e68450903f045c887480fa18a380a397cb3527851c46388872e8d7b0d1ca1c44578d7a115c12b46bd88ae1bd437784571026053496e822b1ce208c479583af2a1215bc36885cd0d791d7643d87be8deb0df40fe46bd9e8e1bea28ec097013a12da22bd511050200ea1eac0171601090e3ae86ef1a0100ee110803b031219ec27d86f5195633642ed818e83130624655805700a600ec40993d7048619c404d872507aa070c19d818b122e0c8c34a86ae87ab1c94105820d1b4d0aee27c8bda8487062415d93d71956013402d803b1f7e4ce41ea85010486115a1eac09b24ae41ca121c45104861aca15dc8130ce24f5c0c48cab00ae014c026805b0076026c01481c303160c8ca1084570d5e090e74f9614831300ec110809b10262cd41e18243244a140427c93d707aa0c8c92b8188848700ec4098b350442026c1ea8813007619e404d8221166a0f0c19d82430d2a0aec38986b914c23e848b181c285772cd415d926284871abc35987130e4a2984b4181c6807700ec409421da09a364201dc03b043a090c27f85bf0cf6088404d809f195638147a1805b00ae48cc9c284b903921a9432b81e313a9090e33d8221031e1bd46768caa8077088435e818f00761a5c16386b28077088435e818f0a3a1c4c10e809f19564df402b803b1e86549c392819b1f7e43043598dc70552090a35ec51d0e26087404f8cab26fa1c94751451d843a066c40992a3199e2cd48618e051e8600ec02b90c1048619c432a880e84871e5c2c294a9166a00447a18edb059a4b046ba8f0719fa3c7474d83b300be03dc13084851d86029479a826f201e22c43a482431f3a3244732421d8e42087433c8fc71026460c2ed8b35046e25941f043699d5a104c2168c96843b32ac0298057009a016c011801f0e4209b40088fc32bb20da410e80dd01b6037c8e58e9922b248cc6b692a30b4e102c0b3851d05ba225c0c28bb9135a207c586899916e51476919811f036612ba10ec01104de1c8410e436986d20044137872110263f1c338955886d332ac02b8fc32bb20044029804d00b6008c39082210136037427f811d0236472c0e193850ce235b48c190c10676169c8ba8ba71f3a15942b786bd132e29b41d98ac712ee22ac4a8895b06d20db4756851c932f1bf4638885f135a26bc17789ab135e18dc1b58f8c8d7b00447118c71132e1af44d04e2380222a3a248c5db19b10a6e36a866f10761ecc42c936f09220a6a6bbc5570abe3e226a2c55b0aaa3e2207dc0fb20b9327625f847f205d31be3b29015099a35141d84c69808201e4b1480ff1c4531566348d7718aa32740bb8c6e98ab35dc62a8c589d63504c3c6861e852b0b9414a4ead9c9e108464a4ea98f7612ba751d339212d39c62de924e9a7b007c69e4e69a64a11ca72fc33d05960ffa380c7130e01374606e914c98e325444558c5b0dfa099c131816918e135766cb8c9b02d637426adca2f03fe2dda624cd5d189210546ad4e4d803e44da723ce79099a3a02722c0171e71384e1838057045e384c9334e25946a2c1c70bc2e51a09385696093030679384e36785dd1aff1bc46bf8038911b22349324e118de23c526fec33b026d37c602980ba9bcb19e439284fb079a43eca108b3507fa20626d3c32317b535862e991da9a37247c8224cb980b600e2641cf6f2a452efe62e8ad715762a8c33285d1076e2eba4e4c9c900ea2efa611c5e71845317654a834913e912b60a384ac98474ba45e84bdf88b2244a5edc6710e9e1aba5c9c35716df3584377906093372ad42d48abc92e702c408f496d962a16c450146bd933625b44ce83b70d7925c64b883b912e52dae2a3913296231a1c3858dd524a6322a57ac6f1280d162e0b281e90b16480a576d32508f122de2de814b116e580255cc14b07a65802236c46d078252424d2d1df0f6118760b19044830f014c0c345f58c3a2c5228ec6d510fe20fc28e85f50b9e2eea4d1c5bb15ea2e4a4bfc9a512fd26562df891092ff26545ef496d92fe25b46fd89a2956f11944524aada93e2e3a555c6ab096d2a4e28a901c94e7026c04b82ae94b3144c01c4a4982863af251ec0ed01de1a824f8c5af171d147e1ab832888d304a44f885bf06fa07f437984692c921aac352964b118a147a234c12913e20df40fe86f302ae11a404e851e946315dc16649f182520df40fe89f10bda1bcc33a8fc70d4a0ce4183814916d527c61be81fd0cea04a42f686f529322dac34b83fe93c719d4a34891f11c1277633a8469077e4d5248fc675078a11a49aa479f8bd249aa37ac5bf016a4a7236cc5bf016a4a6a312c4690071188e4f186cf0f3d0df609485ed06fa189c31a82570e4a48cc2dc85bd0b7e34042c88ab9155a0ee455b437d82520df436c81292a32247c549866b0dbe413c7a486250c461734115823125c2050236cc12906fa1c9400881292a321b6491986710b72340436d86f510d220ec4f8904d05f64b844ee49f1a486317236cc1292a321b6ca8b86d913cf19ac5f546d98252546439280110db6545c40982fb0cfa4d4436c92e1046208ac8288869107617c42fb92430b9a0ebc611934d1a3518962b785ed02521e6c008862308021bb4a9584031efa059c312856493c711aca1949d58cea49ac32c93d719711e7e2df846b0f3e39a40c88e272325247e7fb89ba91c3)))) (q (q (ReplayFast.packedGroup 6 0x36473b811d1cda045c652805f0222351c08d8e1d09a20754896874123523a0a30dc0d91cee047473682b9022e329402f81111a8e00f4047811b1c3a03d42158d990e7a186c74084d103aa20da30dc0f5023a045c0888d470236387406c8e77194a00f42158d990e7e1d2c0bd8e6d01ba132c705819f21da120405187631cf639ac1458d9f2396015c32b864f0bfa32aa265c73f0e961cf406c8e77023a39b415c8117194a017c0888d47007a023c08d8e1d01ea132c98388371cea07446eb80a7090a39ec6e2819b0902186a053c0a7051a186e19d8e6a8997132c73d85991f39093eaa38e0281b3047473682b9022e329402f81111a8e00f4047811b1c3a03d41278e79099e036473f841f1b321cf441b81d5039e07447408e0b1bae17d609880d722ba1bc46bb925e81b3046c70e80d905eb07540e88e810a9a375a06cc24f1cf2133c08e8e6d0572045c65281111a8e00f4047811b01ea036c06b82f501b22ef412085470aa6058c7c4925e85eb045c652811d04ff3ddc736427799c2367a127c11d1cda0ae408b81111a8e023c08d8e1d01be035c21c839b1f2e093c2a485510a8a3a046eb8bbd09a231d40908f891971093e21c80df07363e5c7b0811d1cda0ae43428117194a04446a3808f0236387473f817b049e15746eb8277099639ecad9904684ef0e6c06b8c750242351465c424f822e329408d8e1d1cfe05ec08e8e6d0572017c0888d47011e03d406d8e8109a2075480895050336067c2c38cc31c15090670e8ca5177a05d48068d9e847f201c66242259b7647b4314834d0b86174a0abc24102ae0a2c409824f047e0c240ab828b0482169c1ed82770ef611a4a57822484ef090412794e919d908fe11f8241049e055c14583db279d08fe11f8241049e055c14583da847f3fac4cd8277044a414443987db10d21ecc11f8aad02ae1c2438682e518ae529213bc0171fd60892127c157047e093c30d941f04821c2413f829504da485a124c6eb06660c1c02b8511231908fe124823f0de6169c3929151121a0df400b896b10d220ec91993bf29b50926a8c8240847f08fc12485a7048208fc91f81570516204c0c883370ce658c41a1424982ae0a2c12083db2ad108fea0f867b0e4a09047a7941e82af090411f85f50cfe055c0088331060e574411584fb1491055e0ab823f0cfe08cc124822506fa1dea0abc2410322169c96282410bea19fc05c823f255230ac0e4820b0c46055c07882f521be4c0413b846722c5055e30391af02ad188e2d3923a8beb08fc2fa85a72c7e55a4311941f0482169c38492c504665744ad3890d0456050c827931f26bd188e1be895e847f0904124867f0c461c7cab4823f283d25ae82895688e3f092433f896b13e211a438f49f18cfe09042d3896d90f602e4a24823112da08ac75e496d89ee13fc452907292d708cc3118b9f18420904119877b0e1a06448f692a9069a07e481846238c4608cc61082410c4655a405c822510f625aca9c8acd0c563094377823104564c824b5c6230e3f08946dd82408c47005c311941f046611a43bd46238c461c7c4afc23312191c7e31186350c35188e12b8623048119fe120939b07b617d22e9c01726d50f6e311881284ff47bc120424f93e22e0a124c5a70e4258fc1208fc70be90906124827f1fc604a4127824084ff09fc2d393eb0cfe478213fc24927d650ac12782411b7e07f2127cc3127d509269f585a7295e090436d801720a2219c799824f0b861c7c1a688690f6609244b6867b0e121c3419e826d23c229a4a768ffa849f50ac9f585a7295e090436d824f12be4f449f585a7295e0904b2a8a69291e09ac7f1424fa8564fac2d380558cf611ac8f591050d9e145c38b912b233e1a9425b84b1050e01549414249a8564facb2a80ab04923f8c4af85d127d6169ca5782410e1226aa124d42b27d6169ca578241002e595482888671e6609244af85d312d6319c2ec822d07b637e492d42498492176c127827f22fa0f6c6fc45d3a7d6169ca578241002e414443488510e12174c34392551c8937c62de814d249d37566768d791669369e6b88eaf0cb926ce0c689b32891364613c82ae962f065c58b4d7586461d6254eca9d013d35be0cb826a9a0300ec1a14ccf8de249241ab833125820ca240cc67909f60f3440c8df121c133363a891cf05b242ba65ec03b2a211876284861d29c90e2e1c5886499531664adc4c9b872e12143fd9513014925f64be8ca90842106464d4ca99caa10cc64b4c91999a22725ead143012e22723c7c78f205637b25e9cba71025083610680f2974f492443d83311d1e58c25b9c6f10a3d2dbe1ab833116dd29b612b8f3893f732d47ce49d5802207f2447c1f52455211e423884910a2223ca4149af8d0e19946ea49ab84ae47c2366c6cd1add265e33393f28b2b27ec68c4301813a19e4458937b0b2a11e42398b3501e2037c07784df1af22f6c359829d0e4a0c022cac33f0b2a24cc33c937b013a4f447a8497d92fa3282190c12b060e0c848718338922f55ac0b348b1932e19e448b8b35116208bc21c8445250e0cfc0988564933326644d58ceb04c632a24d5c26704c23a424cccec1197a09947374997845e19e448b85db166a134c9998c4d1162251c0cb928692b7004419c4917a79a411ca3b48b189a62cd49998599067d1cbe5e9868717a9) (q (ReplayFast.packedGroup 6 0x1ee047806501b239f4261815b01ea037c06d82dd057204246db8809100e38743a588370266421408981df1cea382c65284431bae00f473d8131014e11f424581671cee0c94b048f89250d006e0348e7900ca3a040ad80d91cfa043c0868e6d1c3a006c73d809500f63a1415c8db680f739ec1cc810d1c3a043c736810b194a019406c8e7d1d02130c0ad80f50d0a09dc73b807b08fa13ac8418809056e0acc3fb8e751cd655f41b742778986010464e847f231e202c4049083272e1f8c3fb82b3077a322c7b6407b9cf602540868e1d021e39b403280d91cfa056c03d8e6b056636da03dc2a300764be200dc0d91cfa130c0ad80f509e2043470e806501b239f4261815b1016201c81c807b1bc2006a03dc10f1cda042c65280d91cfa037c15c82b31d0a39ac32a807b08ea0e4c43185ff0f9501ee0878e6d056639ac15c84cb1d0901a6740807b00d239ec1d182771a8e043c73682b905663a1473588f7099702c46e342779d02036473e84c304ee1d4c408824e84ef3a0403d80691cf60e8c06b8277194a04540898e6d1c3a0ae41598e851cd623dc32a847d1f4633842db8d9f2c06088440e427780d239ec06c8e7d0986132c736811904ed132e1d1815b05720acc1278e851cd6202c47b874108fa3a2c16f886084ef036473e84c302b603d48b08276890f067c70542779c3a00f4037815b04ed01a606c8e7d0986056c265880b10121d043fb874b00d239b40878119022a351c70e8ca5007a09de7878d99090d01a60ad80d91cfa0adc15c82b31cea3a1473580691a8e120c11084fd1cee016c03b8ca5022613bc13b8e1c89fb30fc2c4836e89df037c06b839b087a00e42058f970c1a551a03bcf771d1501a673582dd02b6042c0868ca51c3a3a0c3818fa700ee2ef46cf82a300d1132e0ad80d91cfa03d427584831a8e043cb3d8e6c80f7036473e8e81098601ec6a3810b021a093c6528e1d01b239f40ad80f5000605ec243cbbd04ff154473f400380be202c40387410036000c03c424f82b6036473e80f509e101ee06c8e7d1d02130c0ad80f5011e01ec6eb806103be093a040c5870b8901ee06c8e7d1d02130c0ad80f501be037406b80811c3a044c8678ca51cda00f413f909300f509fe13f8ca48887329401e805f1cda023c06c8e7d0986056c07a8483171213ac14688071cd642140998e0b067639d2040ce8103aa023c06c8e7d0986056c07a8081049f20dca8288070b0e13ac23e8483049d02060ad80d901ae017c652890f088610f40408e7f115205dc9f283f90ac215646cf8f891afe575a0adc0d91cfa056c73f842f1d050bae6cf82e18bbe39ea0adc40d01b239f406f815b1d0610cc2128ca51cee04540858113073615247368d471c3a102c2a885451d0207546eb806105c20ae48c48e8485c3036473e84c3011e03d4277950508fa120c2c3824f8ad639ea114c7191ce9056e20680d91cfa2d8c73c840f1f7a39da06cc11d0222045c7368d47194a08a406c8f77202d036611480d91d0a045c652811b1c3a04446a380f501ae056c17082eb1cfe19fc6cf84cb090e3d841cd86130c1a151412744cb8c363292243ce7705eb10b474142eb886a3a0a170c1d503a20bd47408dd71cfe107c102415b8e7e1d2c06c8e85022e32940888d47007a046c70e811d1cda03d40ad81d503a6073c0e88e811cea382c6eb889d1b8a029c73d84850bea39da102c55d1cf1056e3a187910e7e1d2c39e87770452045c652811b1c3a04446a3811d1cda03d40ad8d9f034a0814240836d1cd639d419d90e91c15056e0ad822901b23a1408b8ca50222351c08d8e1d023a39b407a848705d6132c23e84fd05c1177e0cd819f1c1604b464f44fd8e7e1d2c3a08ca500be114c2ef8f570caa39ac82e84811c8e067c2cc8e0a8997404c244c28b051a371c73542eb822e0474175870315350bae1d187450f821cfc3a580d91d0a045c652811b1c3a04446a3811d1cda13f438188f71cd61204175819b06ce150a243c73f0e96045c65281111a8e04747368e7b214639e417084390e0639dc8d18e9305160a342f687731cd50b8608b8ca5023a39b47bb8a9a82b7046c70e82f509960b8473d815b0c510b8608d8e1d01b23a1417a84cb087e5b64918415b8236387417a80f5023a39b40888d47022e3294114867f099610fc3a187910e7e1d2c39e805f02b60adc1598e751cd60b84102819f06df0cec70542e1823a39b46cf856f0452045c652811b1c3a04446a3836f05c60b8468e91a3090e122473b88890a6a2eda33fc7430f22069410344cb9cf21cf43b2822901b23a1408b8ca500be04446a3811d1cda132c2638e471cf615346eb8ded0c4724cc70544cb8e7a40543a080fb1cd60fb489e9167072639dc73d849511ed08a608b8ca500be04446a3803d011e046c70e811d1cda036c06b817b177a05d41208e7f1b3e04ac2a8854d1cf2391c74081d50c46132c39e8741202a4c1c07d913d07da39d47358e7707262dac11480590071188e08b8ca5023638740bd8e7f177a154430dce7908423a0a265c0f51eee01ea06cc117194a04446a3803d023603d406c861b1cfe188c740867f25ee132c03c871f8a9a2ef2265c67f1cf2133c3118e81023a39b415c8117194a017c0888d47011e046c70e80f50e7a132c41b81cf1c1519fe30d8e7f0c4618a62a48e808c47) (ReplayFast.packedGroup 6 0x2ef409580ff00be090437885471e4a03d46a3809700a2477404b8e791f123d0c88d82a724be39ac7368e7725ee034482e40f582563c942a386f11c163a0407f803d033e382c43d8f891c06497c1d58e77193639ea06cc06f03f205ec73f871f1c8e3a040ea81751b3e2ef409580ff00be006c04c81eb1d72342407a8d47011e03640cd93570676161c4528e6b2a0a171415f88311d0a203487784df1cfa2d8c73d848309d503d604c81b501a6229489c80bc81b3151c75c812b00de00f437880991cf23e2402b917f24be446c73b92f70516225489e40d1a07244f2053c48b00f754547da4069a2961e4a027c5490aba05ca025c549023239e200dc0d91cfa006c0348d4700f639dc02584c5098212fc7428e791cf615542ad84a12635012e0348d47009639fc0278ca5021a38740bd80d91cfa386c03d8e7700d2351c0868e1d009e329400d80d91cfa035c002803f1b3e029c73c89050266375a053c0691a8e043470e810f009e32940258e7f0036056c07a855d1bae1c0c0e890a68103017c983823e80f7012c73f804f194a01a46a3810d1c3a05ec06c810f1cda006c0ad808118d21d0c3a387911022093c068820906ce0db473a8cef29f901a60278ca5009639fc00d80d91cfa01a473b807b02e61494102407b80d239dc05380d701be006c06e807b1c3a48e4736804f194a012c73f815b01b239f478790130e7a1d1c145828d0fba204473590a923963a1431f86551eda39ea034c0a701ae037c00d80dd00f6387491c8e6d009e32940258e7f02b6036473e81a31e1e404c3a3828b051a204473590a923963a1432a8069097e39ea0d1c0d70036013c652804b1cfe05cc0bc8d9f026704ac2af81158aae203a053c0d701be006c06e807b1c3a48e4736804f194a023c02f85c302b6036473e80f5187211f4241848d091e122c73d8e77073a5724af88ca90c7e382c0538e85098a0ae408a8f0f0e7a1fd441b869103b21b8481f828f034621f208ac04f194a012c73f80d702e605e46cf8059022a04ac87340a788fa006c06c8e7d090639ec2458e772b9218fc06b80df01ba01ec70e92391cda013c652815b014e39ac159828d04e602a43d5411581b604ac48b407b809e329401e804b1cfe006c0ad80d91cfa36640bd873f0e861d1c3a58791102237d4705807b1cee045423e848304e104560ad80d91cfa03d406d8ce1014a13ac6cf84bf05c101ee0278ca5009639fc01e815b1b321d1c408873f0e96036473e801b01b6122c7da8c9d19c20baa027c01b02b6036473e80f501b6042c0898d471c3a013c73b848b00f6066c0d2819f1b3e382c2ef87bd1cf6161c25f8437187d01ee0858d4701b239f40278e770916056c07a8fb50ea62044279404f809e39e408a801b01b20e6c21e92230aaa4624359404f8216351c0898e1d009639fc00d80d91cfa035c03d8e77009e04cc23e84831cf60e742cb95c92be232a42c38e0b033e073c0e981830242049c8c6855f1bad074e3bf88111f6d04ce06c8e7d0982044c70e804b1cfe006c0ad92091016202481c87f70e9644640858d47022638746708d9f01ea036c052821b0336067c2c387bd1c1501ee0898e1d0216351c06c8e7d091648244059039268d012e00d807b1cf204cc6a382df064a39dc06c81150d66019406c8e7d0982122c0e98e75009635c20e9c1131c3a0454736808f02b6036473e80f5056e074c3aa404b81b239f42458395098201940ad85870096382c2cc90591cf5012e02280d91cfa122c0898e1d022a39b40ad80f5033e40843ce8937056e0484092851b1cea367c648804b02a10c967fc82df8266351c06c8e7d00f639e4260801b01be037406b8ca505be387491c8e6d00d2035c06f801b01ba01ec73c813305be387491c8e6d194a351c0ad80a908fa006c0998d4701b239f42418e7b091639dc1ce8ca91c1657242cb80d701be037403d8e7905be387491c8e6d098201942a5854d0da2375c32881d7225a3a1216fcca501b2046473e42779c1609c6af98e7a843703d406d8ce1014a3dcc175413381b239f400d807b1cf2042c652810d1c3a04662a680fb920a375a040c10b194a39e40878e6d01b239f4260815b1d06424c8d4407b8a92006a034c15b01b239f407a927300ed006e06c8e7d1d02130c0ad80691cf2006c6a380811c3a044c08c8ca51cda00f403d8e7b0906110c5c482df231d01ee0898ca5023239b403d80d91cfa130c0ad80f501f613ac404874b0912218207dc1191cda044c652808f00ca036473e84c302b603d406f80db08fa122c05393191cee39ac1ce9333056611d431f80fb0f521eb483b932903b6375c7058131122d03ee14682b300ca09c410d9287015203ec0ed81df1c1604c46eb40a98e8201da040c08f00ca036473e815b1b6e01ec06c8e7d0986020465281151cda0adc1598e751cd6093c40487f70e9602a473d839909061fec1b740a981b239f407a80dd0caa029c8e5828b0676121c05440a788fa122c47b839d1ced02060ea80d91cfa130c0ad80f501be029c405882f09d611f4241848b1cf639dc0409332814f00f403781f902b6036473e80db01ae40e43a08f0f1b322ef40ba82411cfe367c09586f10a8e441c1c98e0280f73a1403d8e6d02323874032815b01b239f40538f7f10161a3c0ad8109a0720fca053ce1d011e036473e815b1b6d))) (q (ReplayFast.packedGroup 6 0x36ac81690dd1cf63d7c740869d193639dc25285fb24f5011e0058d47005e329407b805f011e00ac73e806f1c3a006c02382111eca07340f38e750092103421f84451cf2391c73b839507da40e481d82c5056e3a143548e6c809301bc70e8085008f011c0378e1d005639f40178ca51d06012421684211cee39e472485510b7e19ec6eb816b1b3e14d403bd2270b090126023819b00de38740158e7d0016351c0178ca5007a03dc024807b1c9211f42df80a50e9a1d0403b80a38d5639b203dce851d0621ec017802b1cfa01bc70e861f0c0a2a7c381916d1cea1c647408f9f05f246ba024c00b1a8e00bc652803d01ee00ac73e806f1c3a1aa426c8e6d212e01dc23e9164808f002c6a3802f194a00f40158e7d00de387400d840d087e111443d84fb09f2011c35480e71cda1c0c73a82b72b860a2c14681891cd5011e0158e7d09f639dc73c8e83081a066c0058d47005e329401e80f700de38747428605099e36a43f487ef0fe21d2c4198747014a028c03b8485051639b473d91710076177473a82bd1c0a1a4431f93cc805f00ac73e918b00de38740178fe51b3d00be73f802b1cfa3d6473b806f1c3a04e40b68dd703ca3dec84090f9005e1c4c2df80471cf602742698fbb1991011e73f800b1a8e12147fb870517d900be09c806f1c3a39fc0b68dd71ef6420400581c916e63ae2005c02b1cfa01bc70e807b0376367c017847d016a126c2538e7b1cee0e5c0058ca50f5e3e0c20684411cfe39e4263804725d61f7a005c02b1cfa00bc24d8e7b095611f40378e1d00f606c470581bb1b3e04940df819b02d605e46eb8e7f1e7603d42a68dab22ee3a0473a8e6d0992162415b8101001500be0378e1d00f606ec6cf81bf005639f400d8049194a05e401f8e7f1c9239e4017850309a613643558e7b1d0a3a0c73686011ca100be0378e1d00f606ec6cf8049194a05ac6eb81791cfe00ac73e8f3b0a9a3a040f2809701b200bc1bf82291d0903660158e7d00de387403d81bb1b3e012465281791cfe392473c84451cee0e54741840d02d6375c2a68e470362382c07a81e5007e024409280971cda1c0c08080eb213a46c415892770c0901260378e1d00f606c40dd8d9f037e00ac73e87af0092112c73f816d1bae4094a46407b80de387400d82110106329402f802b1cfa3b4473b806f1c3a07340f181e903ce07947058e811cea375c048816b1b3e45ec3dc8e6d08fa126c08082b71cf60e5c26487570ff500ae015808300de387400d807b042207946eb81e7042600ac652816b1b3e12f47f8407b80f639e42608065005613a40378e1d0036066c0dd81b1037e367c705812501b232945b1810302d605e401f8dd71cfe079410b80f501d239dc1ca854d1d0203f473a83ed01221fa481c8779207659fc0c182b11d0a16248dd84df1cf503f601f90f50e06093207ac1db0a9a3a02074cca5012203a46d591771cea39b415b87032d8d03a600d90b281b3020c015407b8056020c03d40858022084a03dc02b00de387403d8d9f0376006c7bc802b00de387403d8d9f1fe20a2c0dd8ca50206017c00d8dd71eca3a0426181df0422078c0f38e0b1cea024481e8e6d0e060adc7fa407b994a05ac0bc827f1bad00ae0378e1d2cfa00aa027c01b06a900ae06c8dd7009e01ec73b8d4700de3874074802b1cfe05cc0b68ca51b3e0214741840d087a03d473a82cb06fe0d9207ace7910f6034403080fd011e077407a8e8124de3a1430281092cfd03d673c80fd01ea224c73d84831ed103d638c8e84805701ec73b804f01b2375c0378e1d00363fe4652816b1b3e45b4015820f067d00ae027806f1c3a0e2406c8dd7003601ec73b8ff9194a05ac6cf916d1cea07740308d4701fa08440cd81af2496382c09380f51d02130c01587311cf639ac32782a1102503d607e808f0036152473c84c10e6239ac1638e2b0c0e3a1473d82c50f2a49f2074c06f1c3a45b419340d981b2013c0378e1d1d720cfc0f28167005a0dfc4b38fa081b3013c0378e1d22da38440378e1d03ca3422054c39f07424c3a027c01b00f639dc1aa8ca5009e10cc741404f809e066c6a3801b00f639dc1aa8ca51cda02a473d809d073a01dc39f874b0902036473540a9809e066c6a3801b00f639dc1aa8ca5007a120c25f80a881b30884733404f9d06006c03d8e7706aa32947368d4701fa01bc70e9545009e10cc03b89e50e8a1d1c3e088111eca3a0426184ed0142084c1b382f2809f1034736807b1cee351c04784e900de387400d8ca52a8a00f40278f650876391c10881cd03ce2e4415b8e74809f32942748e7f08aa03a40278e80815303f4a8a80a480f7006c03d840d084e1d6c652407b9a8e01bc70e80a900f645b4a49407b80de3874068848b01fa01ec14588d080f701bc70e80d1091603f406c819b00f503660378e1d281641ecb09838c815303646528e6d1a8e02a4245874d0ff2202c4308f8705160a347428e6b0442371c16982891cf618fcb5f40d9809a0362068c4c509863a149378e8080df006c0378ca501a2375c0b490991b3d036600d8f7481a33a0c0378ca501b203448c58e7c81b301bc652801b1cfe05dc42e8d9e81a315447fc854d1cf239dc74084132cc63d9a037c1f900de05ec5de8e7f0aa201bc0fc8bbd01b207c406c806f03f205ec73f871f1c8e3a040ea81751b3e) (q (ReplayFast.packedGroup 6 0xfc465240159fca001602f8e77009639fc73e806d081a002c00d8e1d000a10f442e8e791bae13040e88009100e3eda004d0150eca0fb400a8158800b39f470e80031d02017c73b8059009639fc036840d194a0014004807f1a8d0026083801b012e51d405e847d094239ec04a84bf09d6202c40487410fee3664004845f207a0a8c9798e6d2286020473a4005994a39f470e80031d02017c73b806d081a002c0cd80611a8e06d470581cf2bb600143c78dd680c3041c005803d1e1e1cfc3a1874b0f22029493e8df508fa09da002c19b194a000c7408e7d001606d470581cf2bb61e442ae91691cf1000e0258e7f1cfa01b400d8003033600146eb885d194a01a40308e1c80d3006c01580051bae04ac00185c300be39dc02c800b035e06f487581e51c1648ec45780a922fe41c410b89cb07ce36ac2c4849f1cf5018620680691d390016001819b1cfa130c0258e7f00da103400581df018a32940308765014e056470e80050ffd031602581530b86017c73b80c500d9000e73e84c30096170c02f8e7700b201b401580031c3a3dc46eb80a700c23294062c43d0ac901862068060814f077c0058765105a37b42e28e0b0b0e1eea030c103098641e2001ce7d0986012c2e1805f1cee0164036840d0056002c08381d50006375c03088ad25ea1594705843d01aa37b203fc02b00164bd42438968800739f4036840d003621746528f7f03aa041c005880b101a000c3a087911e1e01fc1048d4705c640f4736405f809639fc73e806d081a002c00d805f1d02130c0628e1d014e375c42e8ca52c5220143a3819b102203d481740a783aa041c261800b01b217142c380a71c16049c6f68db10ede066c40880f509d5029e005812d014e03d40cc84eb03da202c0e08e7520560d4c0ae40a7833606d40538d4681b3041c0058831106a20343c984eb01ce2372062c01b01b2017c740804b1cfe39f40628dd709860ebc036840d0056002c0ed8ded01d21dbc73c8821106a15ec2e285870b1239ec7d18e8327ca2cd42c840c58036079442e80c480bf017c70e8fe50036017c70e81e91cfa031665280c50421017e1d7804b00da006c02f8dd710ba1574227405f81d6017c65240eb9cfa041c036840d001658a43a187470f22204446e819b01ea13ca073c19b01e9012e73e801b01ce012c03740e99f2a3d9a025c0e91cee3874083806d081a002cb148747102203ac07a804b23b23a0207ac01b08fa122c05e8d4681d7002c0748e772c521d0c3c88e1d020e066c7c88d47036a382c0e7820681d33874083806d0016112421d8ca51cf203a40cd80eb1bae153474081d5040e1e448b440eb80da10ec73c8449120a3292074c06d087639e42248ca500b238740158151025603ea06acca50016006c8158f9320761d0c1588f0f00fe351c381947505560352073ce7d00da1034015800b0036039c73b8059089210ec6528e7901d23d940a88f711d0204846eb9145076103a643d8e7d194a040c005819b0376351c01e8f0f0e7e1d2c052927d08fa39ec1ce92690d6d039e0738fe51949039e00d80c5042608440f1838c818b002c0cd81bb0189036670581af08c101b661e806c818b3e446a3406d80da00ac2c240a3842a12ba036ce7f00561c1ca5440498016129c24a8d47009239ea027c78b22cd00ae005802b1cfa01b473f804f135a006c21184311cee329402c8086810b37b46eb404f80da1c1c015913f010a0f44741800b009e533c4e889d30c4e275a027c06d005644fc02780859cfa002c73b91a5089a15ac73d847f137501b62be806c80df4264652406d805639f429a8e7700da002c4d6406d8036103c2138e7900da329202fc01b213100ae005801b0056017c73b806f1cf60e5c04291272aae028c77792f71359028e7408e790a36002c73f84110af1021602f806f1cf6103473b83970a36002c7008ea11a8e011424283bb0fbe1f9480a874722ce3c3c03dce7908823292037c02b0036134c281806f0afa39fa037c02b0036134c281805f0a3615bc8d284732936508c2b58037006a008c1c985391d1a3a846a38e790ade1034269800b1d06114c03c8fe51c3a15e47408efb03e6382c6eb819f0301017e015801b0a6a14bc703805f081a3a0c0378f57208e134c03c85c9128e07ac7b140798c7e21ec73c801b01e61d3c1588e850c0a133ca17406f80be3a0c2238ca5081a00ac00d8e071cf214dc73d800b22ce1fc43a38fa70145017e015801b1c0e14d402c8b651ba2140c81684d908ba3a0c383861f0c0a095c6124049883e00ba023cded1c1500be8518f0e80573f142dd847d005638740178e7f27923d6425383cb092a32946a38e7b007a011c73c8f6121e23b6c3558e830e0610d412b8aa2808f107c1cc84c726ca3662017c51b1dde14d46528e7705ea03fc020800b00f21cf439f87650fc245541dd8e79002a15444368dd6805744fc2dd800b0056125473d802f0a5e167474087bb1c1616244e5402f8e4a3e7a015cdb9194a002c73b86ab1d061c0c062400b803601bc70e802b1cfa00bc65280471cfe05cc0bc81e51b3e43ac378800b042e3f6ca54850922de519484b400b80de38740178ca5008e05cc73f81791b3e43ac838806f1c3a00bc65280471cfe05e46cf801b02e6079410881af1c1606f40cd821721d61bc40058d47007a03dc0158e7d06ba) (ReplayFast.packedGroup 6 0x2c540258c03180a08cc5ff8fdf0ba226aa025cc0500962e3c0308041162a19dc00b892f02ae0a048e7834d20a2346472288730d0a1f6c598865d06e22ffc16e866b212a2f5c0588ab680c3010458a8349148642bc8e7804f8d0a0d34722404b80822c54023c3571c8101060258b8f156a01045ff8047180a0df436d948f174e300a023c04117fe2ad40258b8f200e0cdc0088c01247a18ac3758f7d008e2d5a020c04b171e1c9433c804f066a2d5c8038dd32b8a0102027c04b171e013c008805f866200aa027c04f180a1b6c0258b8f0516055c008936717ae15dc337825720ae0d2c4098a42809f2ad46028b570db6012c5c7828b02ae30046e9862f206e21bc42489f9180600447be85db1ad633649b98bd7257209a43378d4b051e415a025c04b16ae0d1c1b3804f180a07f436f8ab505ca017c336866f17fe2f5c2ed8cd9176e18e444086f680bf2ad4172804f180a1b4c0258b57068e055ca1d404f809e19e455a872100962d5c1b3828b0dc6012434293f70d620146807955d023a42ec72f404f956a0b940258b57068e055c5ff86d50cda50ea025cfeb009e012c601866d17fe176c3378bd719b2301400b8347013e414452188730fb653dc1bb81ff1389013e6028017068e055c68c404b868e055c31f86691fd644ec6024049868e0b941a79362808f2ad436586e71ba601244518046809333645eb866f156a374c023cc3b02ae01048e28b8e80830cdc000402f860e3d440969466805700ac31e887b1c2500ae43d802b0bb2087c9338e4a805737ac95780e31c25006e07180e52c661a82005c00b009a42c453b40159f3a1592005c00b002a35ac1aa40158016112421e85f90bf60f3428a804d1eea0b2406d80df0e265544a7e8301002a15941908562802b172c0cb90de8017019c31e804d1eea431c08b8b351a6d002607081ef048e00e2000c001060d001609e872880073dac1f440018016006c036840d0002000c73b80050012066c00a847d0936351c022802b194a110442e8e791bae00bc052874d0e9240ac6378ded0c463a02017c06d0002002c20680090336005423e80050936351c0018e77008a00ac65284411cf23bbc73f801b10ba375c06380f9267e38743f681af1f26011a015cf0f01ee459200ac001000a00546a38009000639dc036802b0016010470e81af037a00bc7f28e0b081a002c65284531e1e15ac39e923b0aba1d94042402f8d563bbc2ee8703005d01067418001000a00546a380090336000c73b806d081a002c0208e79072a012473f8eef194a3c3c43e873d0516405492c8e850d5239b4146803b1cd501260018e7700da0004002800900360054020819b001615bc229885d1bae159449981811c1501060fc819b087e11042b58e7f194a16e44028e812646071a00ac009000200140018e7700da01447509605037606d4801828b1c3a1c5c3558e0b039e3a0c3528e6d01223a1408282b91e161ccc03d4009800a000400d8009093602f2004c01b00de351c00a8008805f25c44bc4015825a382c036840d00163c3c39e876502560212004c02b2cb100160158005025659640018e770036001442e8ca5008239ec036840d0016066c0048d471e1e03dc2429164801300140048e7f0a9a3a0473d800100da10fc73c84c71d06006c42e8ca5000639dc0058ea1037606d470e8e0b0b4203fc2c491a112ea18143548702801300246a3802b000a005400d800510ba000c2b7806d08a600246a38ca51cee066c0dd8e1d100a1574740401580a23dc2004c01b0056001442e8003194a39dc73d800b21da066c4e340059bae39ec0048e7f00ae0012004c0031cee0004036840d00163bbc21f8ca51cf2131c017916720b6351c3f687031f26002481e40059bae39ec0018e77000201b4206800b000a110473c91670fd21fb43a58f931bda382c00a819b035e06d470e8d47008a03e446f4015801601b42068001088239e48b387ed1f2637b4705802b25e900166eb8e7b000639dc036840d0056002c6528041000a005439e87651bda4bd47054015994a002c03e8f0f0e0640f46a34005800639dc020806d081a002c0cd90ed1a8e06ec0da8e1d1c16379c6cc4003800201b4206802b0016016422284470872329473c80031bae001473d802f22ce351c3f68ed11f2600260da8046800b329473c8e7f00923a0c823839d09a60f9c4588a7d00f1000e000887b00b200ac00d812b0006411c24a839d09a6439c1f388b1136e45aa001c06d000210e473c8447194a10340058e7b000600240da80048013002c7688005805e351a001c02b025601640a8801b005601b4000887b0006387470581cf087239e473d84c7088e329407f84451cfe1034005819b000a3a0426b81f301e60ac43f54005809e3a72001c05903ca3dc487581af17e2085a000c0031d02017c73b804b1cfa01b4005801b000a00246eb8001098a130425f8e851cf239ec21e809d0c0e3a0c06887030e0e1a5c12b8acc801304ac87588af0de20452000c00500063a0402f8e771cfa01b4206801b001239e400081dd03ae39d4705812d035e1eec10a84051df6161c6d58e7b216641642418d468013000c74081e900be39dc02c8e7d00da002c00d839b087a1384652887b020603cc15892a51c1604b40d782151a2600e2000c04b1cfe39f4036840d00160004004873d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x16f4285884123ca06440f2839d29ae47cca7041e5a4160f6a0f1d28f1c25077e2848f891351029eb1980a680931b8c02441dd90f64b2a0edc50d08d907660f3858a83af2e9c57a41d58b5e149a0e9c0e3136d073e2f29336839b1ce40ab41c9805a0e020e0c02d110506f604d8d32837710345e141af85b212a20d2d58513b5068e289832c833f2b046c2419d846e29da090c3290656087c09092f0831301b4aac4187860a060ea788713190d060642a94e282f7005c8284177ac7e1c8466691cf0ea21a5c2544013a19a004c88d4175853a1ac469186b882e70974000416d85ba42520b3c8a5239d01f640a882500f9057633392ce82b718ac6fd924113f1054633c8a9c827b0e9456c83ee82670bdc6c841278ce200ec9a88dd4824b22ac18c8a168243547470a40a18696028208cc7210ce21a4c6b68c530d61045672c8e53082a3282087c147029e29da084c5d1175d041e4d98c6c82070f4461940fb87a22cd207bcba706f903a628591f681b3451c45281fc81ab1a1c4fc95b1262d031e0b48c78817705d457b40a3a7e21aba050c5b30cde1cb2043cbb5160e28d45bf80a105ca30d4712406786b60e3a02ac0d500aa019c7e583db0b6e4b1406380e9040611ac23380f900723d4439280bb2a46021c27f80a2817702ec06e8874810f1c840ab872503fa205c5d5952309f613fc35286ad010e088c07b9533059a036461040f7860a1c0c5df8ad281d3031c06a805500ce3f2c1ed85b7258a1c94390802101d203ec7d88a6b00a6548c64184fb0d5a213402b805302ae07f440b8bab009a308406c8bbf0c6e067451a40d9959a4ea40ce8a66818f035402a80671f960f6c2db92c50e4e036401080e91f62519c07d80c708b2166407b40fb803e09aa07bc7250e42014ca918c8309f61a94a2782cf05a21614a54826d1de63fcc0ab8257059a205c61695330b9a47e461340e98042035402a806707b616dc96287b5018e11ac2cd9466818f008c33d80c70961036602a80671f960f6c101846b01d2019c7e585b7258a0f6c02a820308d603e4233803901aa03ec5a08223239655ec19e40d580aa019c7e583db0b6e4b14392867b0a1644547d880f901b20354a1f87270f7e268c23184670f96331c07d8f6f190641bc35940d980ce16dc96280550a163ec407b40d59f9616dc96280550a163ec4390872503fa019c1ed943f047221d47c480dd0176309c53d80d50dda0b3206ac1fd18422e940fe943f19562b349df833d165a210c1a6911280ab019c7e585b7258a1c9402a850b07ae0f141ec83cb04b203e406a8c7b0f7e2eac655887505fe0cf206ac5b71f964b1402a83d9078a019c28583d70796096407c80390e4a035477b8463208e1f2c35980d901fb088c98840d99956397a06ac05507960f5c7e58721059a16dc96283d9078a019c285825901f200e439280d528f6036435286ad1eb23dbc141944f067207f45d587031ad22b5a07dc283289d036603383db0b6e19ec2f7859d266a036207cc033166503de6b78faa81eb181477340eb9232395a074c59b1f55015602d806700aa00dc1e3823880ab019c7e5872500aa14442db92c501aa46e40cb803904a216dc7e592c50cf6019c39280550a2203548dc8197238644e41ed87cb01b217bc27d80e784d60f9206cc67b09fe50244fd40d58a22172423584671b964acc378923680ab01542db93d11f961c9428891390b3a411c06a92870a2200848e187cb0d66397c111930e81ab01542db85110b3a411c03388fc80ab16dc02a40d1844202da063c67b09f650a40c384b8816f0a24a4591ac80cf3d6c3d1872501b2019c2db92c501aa02c471380d101ce3674a2781fd016e031c85b8197295e161c6288233067a2eac8e192852286309405c847d0d66347c69884fb059a1ebc0748641184d03a639790591e35039e03385b7258a035415380d109ca13dc35940d980ce16dc96280d501a2389c0588279053e38ac5ec40c7a372583c6fc406780ce119c0688599013a031a033c0d908d60344a87846708c6166404e85b70066007c941947b068648ac85b8279016213fc6418f5b0e4a48dc073956b0de2058c549811f0bf2320418280672821039e392821281b303442338599013a482c7d6916281a316dc56080d10b6e167428b8ac101aa02dc9e88c5081ab16dc713867b196a2aac6c88f6e81a316dc9e884672309031e1a1827d256d031620086ed249a15f4ad540a981de037c07880e511663e02053c5db056a08b411a963508e200e2052c27906b20d02042c2450001020602d83e30b064192001cf59000501feaae900f217501f6283894a80f71b74422860a80f346042b1406fa1ce26da036c26f1cbd010603c8b57008201b2034cdeb000101060349007008101869828d2700b6447a020c041162a19f4034806f21e21c845ab8b8f138a01843e9888b262e1a1435786b1023a0b749078a431f8e2eac30f9199224d01864288041162a19f4034806f00c22ffc36a8721171e055c1788c031fbe174442c834914863f1c3ba8bd717f2116c324864304da1a1472f86b080f33fac034406f96ae01b66f58dd300822c54119823100da438c034406d956a30045ff862b138a2edc0448075195d01a655a806117fe3014025837d16ae2e3c1a781290dea010458a86351e721a148574061808208cc58a404b8082) (q (ReplayFast.packedGroup 6 0x45c391822b0746331a022c0451c7900f605e8d390392060c00a8009051638ec01e8e3d090607b4022c0451c72105c8468e3f136238da022ce3d008a38dc2128e42808b0e6ca2d403d83920054004828b007a38e4893811d29fa045c7178e3519260adc02b8d7d1c6e3c2c721403d9c7602f469c81c903060054004828b07d6077c022803d1c6e324c74a8535044d077e5b28dd106ca38d46dc81de844f045c1c141df87d6324c0ef85371c6e1c8c24281ed978a04a45da41df8d5638bc72182b70842099cae140bd830600240e480bd29fa0a8c19e41c9801250920c1c14d002a00440c141a396ea35720c1c0090b7a53c49cc41478672084c72180c584ba04a4938401590f6002411580150782331c18380c503460ce2062c7590afa00545028ed1001208ac5138f57028e541c183818310f603148af81c8818b0314aee89bc83930ce4389871502ea0bec96f41478afa08ac5138a05002a0f4c1e0814700f100562be913f00121424700825b234a1c5438981df14e626fc0e48339188a0fe463f83ad002a113c75090952845005688795d70029077e12d8d490afa469414e82e683930c1497641a38dd2473207fd60f007101e643d8235007100261268233001201e437885091f1215f467c90cb02c6497c968805b07823e3c4de81650b9501e62be86f10a12096c8d280571f1203fc64083f900f2068c7ce95dd221e113a07fc57d0a12432c4de925d02c605947c785ca817703fc0828cc080130024119824d0de2142467c8205001208cc0ef824d00224c442e680bb04260b3413b8e428177004428486f1049a08cc00481df19f2084c9888c81074e3e249ee85cd0f2e0c1478891fd222a15bc1668277022a39745e288ed27be291a004c231001208fc05d83051c2102ee98886f10a12497411388d3047e00240b1832f0d0616ec708913103921e5c01685cd0466077c126853f1a4a09cc0cb81ed0426058c016868308fa17fc378863b289e09dc7b784b7207a02c445284090d3209ec13f8283017639847168e5b1caa0b0c3fe42839946326464b8c8f19621ff205dc0bb12a238c420d89ac84ff38647108e1f1c5239cc3fe40bb9b5a098405d897684f736346ca8d8f18b236b46cb41c98b7605140e4423f844e1a0c2dd92950a3a1aac53942278a1249743788233049a0f8c113853f028e19f411f427784ba49c47eb89aa844f142492e824d0de21c541138147047f380c04c8d2d14e5089e2de87130e2a142400482270eba00b413992df2762345a113ca6116f21ae2004c509262200242dd85b5044e1c4c38a90bf060e0c746958f9d2aae1aba113c057028e1d72004c509001214fc43d84ac80131bc42848f89046650f4008823f217e0934988822724ba0f8c34180090a6a12b42b4856325a2577428e40098a1250f412a8307063a34ac00491032676367211fc6f10a123e24119943d26220934113925d01ca037c0778f8f095a085c998853f0582491c11f42738de2058c549833b065d089e8c082270c3217aa0efc27329e215fc378887b03bd09ce2bf86f10e0109c604e862484df196c81a865e84b3007c02d943f2c020662126c6770de21424118930f0bd2176c2f3826f04b209340b18a93001224cc13894990cb909c60cb904a84df142498785e70bd221ec66342598a124c3c2f385db1ab208c433b8259005a4cc430e857d04d7526466942598a1208c46e7424da31a2a5ca43423f849a2a4c0f785c709ae139426e8d810452007c01680330de208fc2bf82471c9908fe1148d81049a2a4c2c28531047e09ac85c423f803e08a401a823f04660f8a11fc6831a3e12da114c24d152614540b18035005a1bc456881ef04d608fc2be843b21a6096407884dd09ca09bc341830704e20cec18b865d0c3e08a2138c33d053a4b2212cc01f04b209ac3788515223509660b1802d049a2a4c378851515a207bc138825901e509c611f826b0afa434c22286f102c60934549851515a209bc34180b1126627ea137c26b0a2a1bc400f911a84b30d840c9423f82c614541268a930de22b440f7823f2436360211fc1630a2a432c1268a9304d6398c00f8033005a1bc4ad58439047e09bc12c8ad121a6446c10981ef216e19d40f7897301e6229413d832f055e3354250865c84df10f422495aa84d7007c0168033048d0966ad3824d849a058c37882590a2a432c1828c6084bb1df44eb4259849a111428a8163025a0c1480c8e11255e42fc6ab8d2d0d650946182824e849b00d412681471369093e28a86191c21093628a81630de2093480c8e1119661932126c515049a52ec6de424d8666426a123c5f921590906b1c8812839f073c0a042018b9e18ac100423f87fa56ac52c8568846b08849d68fac8433451c19f41d584321b140ea422d8a223cc2114c033003e3ee4940421f9e5e4f8c4f3421b8ba219944d5420f8426083c54d4215ac622a12108c7371e4d08261048988841f150c4be420995ca2bc2040c05b218a33dc1048fd9239a11140408233045e17e491487150d721704ab890048413016c0c383e0840f19e433e90b882d7373464a816b1b25081696e8df0834f0d1c33687b3034e563a101c18d21ce19d419e82d50cb5049e3928127102504667f5811883f319ac41d8a7483e7005c37b41d786fa0cc40eb41f1907617da0f5c57125c504561b4811483cb) (ReplayFast.packedGroup 6 0x235400383490122023c04982e5022e029c14b870903561e1c3ec87a0822f045c00340a78f6e1f5c3d04085814e254c0428091012a001c48189390b5a048402081430f0a1e043e48fc10b1a163c70785c30d821b24374857f0012159c47c81530621050e0538007127216b404289030692024404781170355048649c808512060d240488095011e141c411811783fe22b2003c007117d03fe4b38b4a814f021448180ff000e023405580a71242250c33588bf069216cc36a8091012a023c43f870f10061e2424981ad075e0ee409c9115008103fe069894f12a6001c04a80932c7e169c45f8349232a08cc4a140d3810a240a014c5b90322485c11889b304fa37e407f941d2865001e4a9808502da023c04980070dd63f0c199814902420d8c014834301a63532014c6eb06663f0c0a481210122025419d81eb1c19001e3748006804f0cf41ff896703c9001e113802702da240c08b8813000e00a46c1803b07fd00a60c68877011a00a40a1805321ce05a419e915b29fa02fa0b4c2871e86497c59a4143812a023c0498d291a7e353c0b4833b11420d3c6b34029811a050c44f81cb005239a438a93ee828706349928f5100a63d0c470820312ce39a2003c227004e063408b8813011a023c003805321ce092499281430071092604a80930076368a113c027031a062c0b681171026023404a808f0126052406986e9231a089c6a782870f99089e0a4818d21ce4c948b1814391c20a1c4b382031a05009e08b8813011a0cfc1a1923729fa0a1c01381430292458c8738964804f43fc01387150e26014c996416d822e204c046816d145907ae375808d0122023c7e18143066634bc9928f511e85045ea748249044e07ac08b827b004e09fc23b8e69212a1bac93a427f9f86259a13dc1eb0492473c99e84788493045c047822703d602540498d4f1a6a0cec1408d6704924ce40e58d3f0b4e024404a80931206248449c894f06d6199c35d4249822e023c04a8d350126353c19d8d6703160234b1f90b70366355469f836d1205089e08b822704f634d2113c1eb022e089c124876d08f20ea4a1a8967067e09ee0db963e8493137c8574227811e024c23b8281060a35320f5c5b92c7d045e08b80b90e4219f46bd8775046624840f586670cd647cc4ab41eb9286055c0488095011e24e402091c1077248720b6cfc30286092208bc1b92c7d02164a98335066e401c6f5894911f2021446a402d805a00d4622879a80bb01747f58c2480bb017408b81eb069a05b20f5c05d03d6045c7228685102600ec4a6416d80760cf208bc17b00ba045c0b68ac905ca2ca20b6c8730fb6333c02e8a07022e28ac1bb405d802e21ec0b6822b046209ec36d86f7044e21a441d93bf00ba077c5fa405d802e09ec36d822700ba1734ab5422784f6089c0b682310456005c43d8009215a173402e890717c509ee113816d046208ac1198117002e1bcc43d93af14be46fc5f783491a32199c0048c29180e276414091f3162e4c4c60a416d844e08cc36d816d13b2297c0048c072626015460a416d82f621cc3ed88671e661b6c3418117002e21ec13d8281125a473c9d9944f069a3914342865d1e92119438580f306e202c40b6427b844e1b6c1388a6513be0024605931300aa306a138c01726b205ea113c227047f16fc4b642278466307400b817b10d200241138be8846b1b6c496805c840b0c5410241eb9652031460e41df85022c5c8f94117999e2e82039c5ed0de60df423481eb007a077c33580c5025207ac08b8aff076a01cc22b8b2883d7045c234815700824fec0f58b53175a500c319857110d220ec40a85210d8a17ca0f5c4690082045c9fd81570dea031433593c503d608d457f41eb8c6607aa11ac2f1178d077e0948469018a077c586422783f2010208bc6f51562045c0f6c12903bf1bd41be8ccc822f11a409480c5161a2ca48268073075e0ee46a48040818b045c0ef8129002e1b6c062866d262217347a441df818a0a2c2f686f310f6077c40941e585b237620efca0529d60aa419c9527078a0f643cd904483934f5c7b741a783ca445208bc37d051617b465b40c5851617b408b86f1018a0cc4ae9851e818b045c0d3834712f6045c0d38347151e072408b81a7002e1bec434883b068e03141458dfb1442204c5588ba08393045c00b81570cda1bcc0e492c72a99072608b80170df6069c1a38b7710d2055c33693090081069e00b81a6822f1bd42bb8116834f055c3368d18822f0df408b86db02ae19b42f68d0c822f19b41a3904f174102d62df867526aa12ec05a8270818b066c0948017069619b458080c5002247c40ab85a70252005c35f86f710d220ec2fb83af1c0103161a5866d0252005c580904f20a2055c336886910e620ec3ed85f10b9a031408b963b1b0e2e8208bc1a70f4103160ab898d1b0e2b2205ec0bd025219ac00b80c5022e0d2c58c4117818a02f4094801713da28841a382e502f60a6c43440c5817a280c094866b0b6622441ea40bd964e19bc23e944305da1b4c38788590fb621a405e8d0528a62e7a05eca2313de0c6c0bd8a14813b046c87990e5071a084a022c359143100f601e8183042500f60048339007a060c00480c4807b072405e8183002a002461b803d008a2f1494881ed025219ac5454045802a517404e8d3903060a2c02284d30a06))) (q (ReplayFast.packedGroup 6 0x102ca388509251e0f92029c87b0de208cc115925f001234f2018c87b24bd008e02980370062008c1d390ac80a701fc07f80d7062e21ec19986f100a6036c06f840b0a8a462465995b50b0a0aa400484ad222a42e4959405381ae004443d88a509c601fc07f805306661614004957481af1bc403f85510a8a0cbc08d840b01e2193203fc0530f2e2192029c4d522ea035c08e807f0236014c12a959d0ab252ec8c482db0a0609e407693d7067e015485c411b8aa25854308959c80a7035c26a805310f603ca029c0ff22ea035c00884d5023a03840b2959d04a6184430b8619127605042aa830500a6050c0fb811b0425050e199969721ca31544eb801729523bca03fc87b0022035c0a193f100fe513a0a1c11d22ea050c98795510ab21b3495b4143a2ea1354308959d02ca42da08ec4d501ae21ec452411b82921f3c0e185bf212d045e0a085d90471035e08e811b0222036c8ba811701ae00cc00f851502c652ec128823904e62a4c84882af068a081a06bc11701ae45d407f81430f7e15142ac8333060a054a0a1c11701fe08c4182802101b603748ba83330de2050c0a996150a8a178495982590b09054e08e811b2d2e0c248fe8c5513ae005ca5490f682870c642ac833d261e1784144411781ae45d407f82530c2255440a0956b062e08c406d833d067e00ec0cc40ff81fe045c8ba887b049e094c308803912764e7a08bc6f122ea21ec12794110ab24e5207fc797137103dea7e806c81a7045c90840cda77e306c5918dfb1585032e4e581ff172901a619b900700d1032630a825e8187030c13082671d35030e67f8ec2816f0a9465540af831a2a4a053c87b021e3be204ac5bf0042007c3e7937d015e062c10b409383223402048c3470401023e1a58200811b18ac88b81f123d220e2042c3591ae9003e42389f8801b272455d4007800e0234434817b011e231c047808d111621a40428007014e0d9c37986df0dee0d3c98b8685001a17fc3018091129a3ca4000c339000100360468869014e001c79687d30f8e021431f80c3001e003406680c901961a4442d87d120561e643e1824b061a05640b88ce906e90246003808d10d24f1c46d408f800e029c046886911f21b7c37b86390c6a021481b89490bc2222c3e9863f262e0c6c342868123a6196c47288f12bb218f2046c08f010a029c1b3808d199a0242046c08d02850246003808f0466029c1b3808d010a1a7c0948168811b0234047c7b3014e023c04988ef068e0a4c17288d4811b0244115808d060e02141268094811b0214046814d1846331a04ac0a706ce435c0034091816e034c0488095046624c204ac0070de6024405b891b009611a2048c0b701a620940488095238203dc0a980ff127a02140538007011a08ac11888cf0c6a473c140834d23e6125c01c818d114e22ec2ba868882a70254048882523822474042808d024308ac11881de81ff021404680aa81ef08cc069c8250122025407f91c101a60254048882523821ecc053808f01260d1c14982e501ed03fe3d980a7011e024c474834705260b9446640f79196015446740d391ce015447540b790ce3ccc05b80f70f66034c47740f7812a024441280f723820214003808d046608c4acd893d15421a14671828112b903de3d9893101a608cc47440d3814e023c049834715f502de23e88671e6620043d980a7000e023c049866b024202dc09488f5262e1a1406988e9068e0a62069c085014e0d9c33b8281239e486407f40b7800e005c40081210cd621cc3ed8085014e023405b80d31a3216cc45c898103222f341a1828722c5034e04280a7068e0d244749219117102de00380170cd6219c799886b010a029c369892b2b1a0d1c11a88e8810b02dc00380a706ce07f4042894e816f253c00380a706ce07f405b885310d605ea05bc007014e0d9c0fe80b712921bbc3698091012a024c06980f7124e05ec33388690c9220942e686c51e7e24f42f18931261616bc4618859068e089447840f7800e029c1b381fd0dde095c04a808f0126176493f80f715da3aac6b982a3239503de00380a706ce07f404687b52975034e00380a706ce07f405b8949011a024404a809301ee173435f86c503e621a441281531a22034c0ab86850b1e496c32386690f6a08cc47541538122025402a893d23824c4449840f7816e252404a80930c961a144a180d38cf6001c053836703fa02342ec8c672ac2312c12340b7812a024c95340a7800e029c05b80d304ae03dc0a98e8711f5034e48180a7000e034c05b80a7000e054c2bb8169929240dc46d40b7816e240a0a9c0a7028705ec00340f7814e240c00380d382f60df2053c903000e21a441d881510a202dc0698c411286472407b800706fa569c09c95d1002e24a433581d5014e490c49a82391292142ca384121812a023c335921281a71c94069924917e2574419895a7195608547a182a50f7623ca069c00706fa250a05bc007046e08bc11980110de6023404780930e4a19e48f081271ad6067499680d3022e095c05b8d50822f176c07d8cd90b81034e01a8725011a065c07c9283071a34d41ac902d17b501169248a85008a472a053c007002e02340488095011e574419895a70456490c2f889490b9a1bbc36880a71c1a357c0da8f40814f1bbcaa390bd007102160bd91c72391001e069808511de) (q (ReplayFast.packedGroup 6 0x6c54d80bf178a030c0488afe818700445bb40bf8b4e02cc91380648167019438a801b295e19c45e280bf1fd62a6c05980c3018e2d145d9815b1761030e54d80651fd602fc00d8bc50daa004433180b301862dec8e28b4c818702cc54d80651fd6006c5e280110186024459c40b3953601947f580bf0cfa19c43318adb16062c14059800e818f19f438a8065295e006c2d785b3018e033c061895915f9030e54d806500362f1433880110f4a030c5be40cf817e01945dd8fcf1465031e0328feb168e3f3c50740c3953601947f580bf00362f140088b3902b62dea05fc0650cfa19c400888131fd62eac37390f10cfa19c438a94af1fd64ec4a8f847502aa1b3c2f292b314d6081c2ce85491d6102ce38a80650c5648a45e2407d815a02cc8e788a523e642ac0c690e680ef004400981fc80cb004c5e589d500ee2f2c009806480f70cfc19e89e30316072203bcbcb000308cc00980110aee0002032c0731789010e0ab8c0d00fa010201fc15710b1003601d8dd480070b94108831a8003000c389801b013e004c33c86d303fa1b6c2ed8b351bd60ebc006803f00863f344348873102a1f6c00094a5069e284c1a78e1716a64de402a8041110a53fa000c01300022b841228b28808708dc117801310f615bc02180eb130a52b481394a480874e9c6639292807f006c54d8d070036027c480800d002607f459a8237045e176c33c887b017e1a144a6865926f64a1c01f8c4d06020a146638761113237f201fc679002607f42ed8659166a125446c8a80801b2a3c0098ba1167a006c0098deb067244a2001c0c300ee19e400685db0e3601fc3428b350006004cae28a8f00262cf436d8b350bb619e450e8ba10c5e40dc894824524f23ce4433830500f609a47488caf1b4207841a987c50d8e17542eb8065099a00fc08083130246010a061c0770cf200342ed871b00fe1a1400980bf018601241a78f390c5e18e458140c380262da400d809f002640dc43987db15c2284c172920f132102fe54d8a81069e18b479c40778cf200342ed871b00fe1a1459a8a1d0026571400d8c2500ee006c0098acd00362cb4040c01b00922db203bcb35075e176c00186790036027c0098a2915f22dfc54a8b430c62343c1228c3b195e04f420d87171716128c74b400d8036004c0fe8ba5001a146c0ab86d70036027c00981fd102e309403b8ad7150e50dc53c4077803601dc5738b37160e18c406a407780360b9403b887f10f250ec42a8f3329062dc203bc01b0cd2309a006c679002607f400d809f00261e5c109895b04ba324c43d8307001a08bc9d38cc680374d7400d4061a28e37ca00dcfeb003501464bb80771535006e00d8233201e49d4390867900a22cd4068833c80a3006c1198051003608cc8079275010255c43908061046e0cfc1178499165e4bd2040d0f10bb258546934061803608ccab8900f0e424fdc93a914f0bb608dc05f822f060e018406186e90101030e1e386e9250102fe3908301093a4842030c03b225e204a00dd40f0cf21c8438b86790e421ac47f586b90b0215fc374801b00c2128c982401b89b2006c05f84a31f5e52fc92f40bf966a1f2a054c6b907f60aba051c4d7015102669e8819e812f0a7401d40878dfe33f203fc0a30d6101de0d188ab12fa10cc20c80c718c5014e2ff834f048a05cc7624007800e033a021c0070e5500c60039328804b001c3af402398be275a009c013004a008c7f58797135a00441098d5b0062014c7218ca11cca0c140bc8d9a806300242c2402580463fac00980250086005c03b80311789010e0098feb179500960118feb002626b454d801127fe00945bf8a35010e07fca05807e804b004c0118feb002e00449ff8ae90f2e26b41098d5b252200946508d430b2a0c144558d9b02f238247328b5d013204c42c28043030901fe5bf8a35176a2c1c5528e1680ef00441098797135a009418292070b0a52a497e40239fd61e5c01180131fd6014e00b8bca8063031457f4025935a084c6ad8e428047004c4d68a9b002200940118fd1295100962c286f10a120024154853b2945008e67e8ee3060a33ec1c392fd063a360c99c90cf0185004e018802300261e5c310401380260ccc01880230b0a002498885850f2e0c1496988970a1214fc38a80110552084c6e893f1022a01fc57985db0341004e018802300221e5c4f480130e4607648214013860e015c01880230f2e27040128c49012e014c0f1801280a71e5c018802313d2270418380251892014c11980b901ad014e02b8ea102224fa405f814d055a01da012c307004a053401880230f2e27047f5858480271bc4009402580a600c40118797138215bc4f480110a86035c119820927e22b7414782e505223fac4d39459004a078a06bc0110a860c1c018802324e218dc0dd4053860e00c40118797138227a406b80e300ae00446e880e704ba16140f1800900a5039e33d86eb0ed651cc09740d7860e00c40118797138227a40a68dd129d2161203fc25d00a70824062927080631bc401885f90da200c443d88e28063245402d80310a12446a018c0091229008e0118053006217a403f828709b500c602986f100625544639801f073617842ed826a80a71bc402980d7006229aca3380f9026a063436885f92171035e43d839b01fa00cc01080e7297d01fe010887b0736) (ReplayFast.packedGroup 6 0x9c460940e78202013e0278069102601a4083804f182605ec43480cd0da6055c0068b1d018a4dfc42c80e70026033460980690ce203145cb887b02f621cc3ed84fb0db22774470834d1169041e0278c13020e031458e410780d221ec0a88c0c809f01a402785bd020e004a027c04f047e01a2027c233182601a408c8c170236013c8574119982605ec43480170232090c5f281f917f904666098017046604640bd88671e6621a441d811d00ba2f944b78bfc8233304c08c86851e720d3408d91cf0ed1046e8e78c16823301a408c90af182d046603490af0ed1033608c811b18260df42ff817b10d220ec00b85ed00d2413c02380cd132a039a08dcc1302320df40238c1302320df42f680112ba208e4111811b0dde574486694bc8237304c08c80c5164104660088069181a04646768119181a01a411996331aca176c339803b04dd04666068233102601a2088c2fb2a820a0484a81b906850406034863f102502be63d884b015d032ea8c823f1999020e1db803e80d304448718083007e004c008806914aa2b145ce895b13ae01d40ff879719263aa418340699b160044009803f0202046c0348a4f16c22e5c4e68bfb03fe01d42b9813b02fa1dc49f34069819601a46c589c3023604642a7803f0022267444d89cf0026263c1a780bf02ee261a065cd8b0236004401f8075025e287c18f8041076e15cc09d80cb0a5104be09781ff149904be01f8d8b023601d408c80110f2e084c650411b8022004c01f810113d62afc5468ab3133e29fc4bb81ff076e15cc09d931d27cd04660088013007e04040348637149e2d845cb89cd17f60d3c0ff8573027601d4a0683728223020c60941018106006c60940a18cf213ec66c9367079a0f1c2ed8d410e22448203bc00100ed020e36d887b010617b4094801702f6004c5b788671e6602840808677239e0a04496834d06c60d847228cf30d0a3d2432e821301da13d423280f305fa25ca080c083020203143724101810604a40bd886900d250c458e40a19822020c138812881073034041807700d208cc1178a991f5604040508b2302324d9c27d8b21031e1a1c19e834d14d90406119807700d2028489d86690cde2f949b383cd09f635042598711271a2062050c157240e25fa041c08300260044000800716c1020e60680d310f6176c33982330da64dcc0ce8cd9075e35e4121826d010627ac537813d154d020e36980830c5e2c845288b991c2e2f8a041c97f0da601a48288d1910e621ac3ed806b01060284500866f146d028658e86d301420c6c5c0408394222b7c1d28b5080d301a4097834b0692044455f8b97163e2dbc08091cf050237745e891f306f20dec7f790db26ae020c63889cc820304440348abf0e16305c0978349172e2dbc5b081011832095c0078c1500220d2c58f887b1efa19f439293410d861d645ac869b013a0364ad24111822204040978349173a0d2c592811b010b0a04042411b822204040978349173a0d2c592801110f619f4392808504f21b0c3ac8b5902ea1a6404e8dc2822304bc1a48069025204446ee8b9302362e6a088c12902f6219c7998017025e0d241a5870b06622bbc08e8111173504be0808069149e2954094812f16de287a097c3471402040452a8069149e04a40bd88671e6627ac31a870b023a0444529411d8db60ba2080ca4d26ba0402034c12f046628040348a53068e047450f412f846601a41a5834916462bbc08ec01101a71c940694069846604bc0a0811d00d2006c52a406986960d245928a6f15de0cd4034824515bd05060a0834b06922c948038aee8283280452a8347200e287a097c63f10f61c2c36d823304ae08dc11786f710d2219c4288f332906045c08ecb210696294208dc17b10d220ec31f8257277e046c527834916de2e5a08dc70b02f6219c799886910a218fc119822f29063224a5d805c823318fc12b8d190cce2c2c1198be0822318fc10d410186922e5207fc6670cca1c2438587d30faa1e0c435817b17e6275c5318a7b03fe06a409d8c0881fb0cc4009872523c212f40d7834d06be391419195ac81db0874118887b0cc6087c8e7828123e60d342e98e450b861a1432e8ce3032e15ac99840eb817a27f2073c9610f4e19b458540e38de600f428486f10063446ca51805704b6004a003c30903fa19c4018800702522e1405e91cf0502018ea7e80f724c900c602a830903fa1bcc19c8ddc800f0c240fe8007061204a460e83090aed00963e88833004a00c4031830c800f0c2409480e302521b7c37b88730fb6219c3e2834f1e721a349b5893f14ae0d249f3837103fe07ec003902b158e0914187830d06060ec2071c62f158d035e98989d0810b0cf4623887b010a0042067c0a70025030eaec9616816707d46f19236812303bc06f82ba80cb4b5406294f2807f004c0088b7700ca28bc5a480c301220d241b3803f0fa626b46ad93e680cb2d241a780c30122019405980cf01ae2a6c35e8aff046643c408c87750ade2f245e0806529d22f147e78041070a321206bc1571f9e0192067c0650dae3f3c020403f80ca006c3f98bb9007d031e6da86fc818702440618065003604645e740c3812201941198bc50cca04645e4409181222f1a05fc6d50cda1af2048c0131692024434380651536006c2828bc481232f2403280910022004c0bb409180ca)))) (q (q (ReplayFast.packedGroup 6 0x1c0fe872505f63e643ac86c316b202a427c82d301b227fc0794047804e295c12b80750126510c10f8d190692011c5cf40938db6009c02a913f009e035c0204079a5c203f2021c81304ae009c82888690126015411e80790085024e12b802720a221a44288825102a251460f88130cfa2f9c04991e11bfe16e4020804f1a2a530422d803f02fe265c5f880a5183a2f746ba4093843e095c013905110ce3ccc4348851128a307c0fe9483183a01d411880ae80f70bf46904079804e15bc7e892d480e7003440940658142009202ec075004e01945478ac711ae08cc11b822f14e20d1c0398acb0cd201742d3801982ae043c1e8801880e7009c56385db01f633640ab8aa90cde0172032c72500ea009c3798ac7046637945388aa9242219bc2d3805d0696049c4f6405d8db6415ca2c810325b1009e032807b00ba142c287850d004e08c403c406580ca01cc0bd807b004e21a441d80170cd6081202ec07300ca19ac00b817b10d220ec2f892430b9a496c02e4065812601ec0328027019637fc5c140cb825201940138093008e2e0a049c36700ca01ec2f686f3007a009a03dc02703da032c032807b002e05ec434883b019a024c5c1801702f621a441d809300ca28e40bd8869069234ec03285ed01d9033600b817b10d220ec0208093277e01945f580270462010400b817b10d220ec049882500ca248c90c804f239e015c8f940cb8de6012a062c46522ad0196032827108d101962348027047e01942348075227e01540278a5b0de6012c36d860e80f7011c013406580ea13ec03289e1004e11a403d8465018a08ac27d823109ce194435940c585fa059a03dc02700ea13ec0328ef50d0612c4259903d0e263e62032c075004e11a443d83bf079e032c1148c50804f075c062806502ae009c50185b301ce2c32013c073018a03ac03281570e1205ec43580270da601ec02780e7019901ee0d3814502961bc454b40658de6019407f866b00e603145868a031312015402786db2626039c025406581fe19ac075807302f621cc3ed80170bda0314013887b0202013c5868af100ca0d341b1836106e23ce47b793fc80cb21ec0bd8869102a1bcc19f833d00f606340c593d7050e01940258f6f29ba02d2080c3db209903fe0398017004e3462075c07302f621a406280270da603ac9dc8b2a81d7204c0ab80e700e605ec434883b002e4efc8cd40e99212260c460885e81cf44fc03a40cdab1a2c3202bc17f031a0cec5ef91c0804f009c0bd8869102a20ec00b80e70e1a1c2c02b88710ca615d42f886c50a4604ec06640579026009c3858075209e2ac402e40278bda1bcc37a8129067228b418396311c0a015c11c8223004d039e2f68075227e281407540938cd629d2006c093001903360628a02819301545fb8121162500a60148dba818708cc34182af1cbe004c89f8ff305ba0d0c0bf833d069a309c0618ba914c630241a485b106e203fc7a940c384661a0c1578e5f00260cf4165887b188e13d416e834d06861744061884301921f6c514827706e9032633282330d060abc72f8013227e3fcc19e82cb10f6311c11588391e66213c8858c250dde03240d2822924bd032641f85a710fe0d245d240c38d0624941d784bb0e2212cc2db938d213e1aba04cc4b5089e00fa03bcaaf00eb004c012406ba27e004a034c28503b9014e2db804e809328fc027402580ee01cc003c053002207f43798a31004a001c50a804903fe264a012c0110de64e64012405380221bcc0128b3f2732001a024c00720a221cc3ed86db142a2cfc1a48a8303fa475c3d0959b15c500960128011007e588c8f388671e6607f4024899313424c5c00383470d0a42bc4c54025802200fcb1186f323ce21cc3ed88670f8a3ccc19c81fd0c7e01244c982ef13423f4c79b928b06e225dc51884d105721cec08280250b0a014c348404996ce00fcb1191e710e61f6c0248069069e1be45634069802200fcb1186f306722a443cb80750b0a332a024c011000e33340fe402b869e0124a9b82948003013c0348b35000219cc2ed802b0cb60884b1992630bb619ccab08713166a1c9404c819728f601ac91b402b8186000438985db0ce6558459a802b0e4a0b5475f8fad0131030e59a8001078636fc2ed86732ac20c0489782212505000611786731b7e03a4066803f00361c4c2ed9561166a58cc01c8c7d1b5e2c241e4912f0b461a1435286a70d2e07bc392809f0e9e0cec15a878d27fe23242a580c90abe0e2c089800101862b344c280812a9903366df8b352c6600cc01a8a0d1f5d01a602780690ce658cc6df80cd274e3d440198a0c819b176c33992211db5030e76c89411d6a3b746b18483167501a6015863d0ce60b5c061404f809e01a45ca404f8022438c027406980d2303400d804e80d3013c7f5806916bd02fe1408677067a0ffc4b382d9169501a655e80e7019a304405f830900d20d9c66640e7981e013c87880bf0cfa0d3c18485ed06ce01a42bf963f0b7e438c01f8ce50c6e0104027872110363baca7e8188819b18ac06a40bf817e169c0278721226a01a205fc34f163a02fc55e404f819a039c0348c13009e07f4080828b001a3032080c1011826033402781fd199a01a2080c0e71826033402781fd00d2003458f40e7982601cc027c0e70466013c60640af880202bc0e7404f809e) (q (ReplayFast.packedGroup 6 0x407c05e82af0162030c06288a5067103164b380132af64d047dc40c3813619f405e82af0162311c02a8067015a21ec3a7865d191a1aca05ec055188e0d0c03380ad033219f41538db3018a030a056d301047e397a04dc09b05022a1204dc0bd00ce026c01f828106760b44042867d00260d941198b65000e02b415180f8815b006405480ac817b019c04d803f0502006419d8085255201540558233000e02b62e88665012601bc03083490c6e198204dc281010a0cec07592a9046603440038067013600a400c834d015a03644d7862b017a3ffa056c085067603ac05682d1013603c407640ad8cfa02b428080f9a656071a078c0ef0d324b22076c09b114a2f7491540eb80ce0a0400c82d1013609b41a680ed0466001c0758501064613e445280f117ba0362078c6e11d4d03ae35980a904da03aa076c23300aa02ac27d80670032001c35980eb8d0a1d9c074c093069201ba04ec6990d5d02160339683010a019c04e81e70cfa03a41b284af036204ca074c1e70cfa004c10b8501021a0abc182833b2656525a04ec06704250216033821300ce360c0f38067042e4ce40869095003208ac6c4834d00ce53f41198013060e08c41c880070de21f341fc951f0c9a03649728605135d019e0088067010a0062033c2fb0e4a3e6436180670c7e0bec392867d0d720bec392867d09f24b94ad2809d2192223204ec7170e6a06fc78f92de80cf4b8417d87250cfa03a43ac86c316b213e434d80f300ce1cd410590ef17aa100437685650ada1b3c7f7815480cf1c9433e8b590d861a6c970875909f203cc17d809d00cd03a6392867d16b21b0c34d92e10eb213e4079835f1bde2fc2003c0071841032600380c88187001c0614081800e0202011c0070045039e00389d681c7001c12e40d9800e309206bc007177d034e0038c5c81a3001c5fb40cd800e30ba065c007102d031e0038c2c817b001c4fb40b5800e2c4a057c007290102ae003946c8153001ca264093800e2e9203ec007171501e60038bec80ef001c4fa4075800e2902037c00714b901a60038a0a80cb001c5a14061800e2b3202fc007165901760038af88097001c5b64049800e2b9a023c0071451010e0038a78804f001c54a4025800e292a00cc007184d005e91a804e801b142c02740078de6005c00380190466003200cc025003201d400b8007004e010c43d8671145a1e6c01d833d07fe259ca7e82d903a601bc5a585e900b613ec05a4043800e19c400b951910f624442dc879b1c0a00ec98a826f067a0d0c36786cb06b206cc0dc8eb70646047c3a78c6a804f009400b8007004e244401d833d06860de40db8306804f009400b803b0032397a012c019002e001c0888ccc8033001c3388075002e001c0bd8869104a009401d817b10d220940038075002e0d0c19e817f031a06441a6804f1c8a1a1432d865d00322d6a012c87b24320a0403e91f3009e4ecc84a817f031a42dc34a90ab19c6197400cc6cf157211648e08040802f00640038671002e01e40218047002e08ac11980070ce2006403a802500ba009c8e782811636377470a83191b4e1b3c109927119e6480c1fe80c68087005c1158231000e21ec0ef4017808e006400b804900960874021404b8032012c00340498092001c3388019066247842da9393009758cc7474049800e19c4023801900ea0124ae880d31c0a32ac11c85e904dd01260238019000e21ec747804f02f621a440a8017004e010c05e80e301d228ea01ac035033a3812023c075227e00640bd88730fb6005c02e80270de6011c05092d500962c9c02492710f422e7a023c019000e009c03a913f04661bcc36d89450096274452b93130156013a015c0f100d1006600c8047000e176cb19807501a61c946b580910e3601840794019808e08cc0128019140e001c2ed867300ea01743699373014203ec0ab83af1652017c6e0802b0cde2d52015c025000e0174015866f17d1017e512813d170d006602f82dd00ba009400380471bd608bc11b85db2c6601d437993730786006202fc0470466017402f89630c5e1b6c03a80a1080e415c5a9866f15c1017e3179196808f0174013805f0c5e4e440238075002a011c00392e1024219dc8f0847b0b81017e01280271839011e012805d004e2554013905110d2205403a8047227e295c0208055009e274496a88c0808f009c012805d12aa087401394431b49010e01382ed015100960038ab100e9006619c8039060e1c0c0969053246d001e02180070466001c00c8077000e006401288bd000e006401283d1045e2a6412d4019800e08cc40980190086001c33c802500ca47842e0887b008d010e00c800700be01d200cc0070cf207f4003822f046e08cc0bd88671e6621a442880190e26169c02180d10126372440980ae812707f40bd8aeb0db6501438e4043846601d42df80a08033001c11980750086028402181fd000e08bc11b823300ea05ec4338f3310d2214400c80930e1602be504887b2906045c5034093846607f4a5a8dc8808f03e40ce4019839a0062021d375000f01d40038043012644fc5878047004e095c054d4431a31011e0038043008d024e00380430126055c01382571b4902967be8eb72a06114434d83228127001c0218541161e024c03a4049ab4e310409c8048808f009c7f440078086009c33e8945008e) (ReplayFast.packedGroup 6 0x67200ac0090002124407c40099b16005401180b30011009e08480188013362c0118015001200444ad94eb028d008e33c8027240e00546c580090a124e9c01191fd18ce4dcc59a853f006e1b2c38980e501be03bc29e955900622b3c75c8d2c80630d447c04023802a362c04f8027240e002407380390062008c03f9697174622aa011c0e707ba027c01191531f7a256c83d8c5e8047022401140318062154c295403980620f7400a8d8b0012142407080390aa605848ee86d08073036c045809f007100c600a8d8b001200c201bc71320fa374462186a1269500c604f8011067200c2013c0151b1600242848027013e00dc29a8305002200c610980e31c8638fc048810f006100de33c93a7013e14e463380110672084c07180371c6e390c8ba8103006100e60088022806f0ce410980e31c6e38e401f811b00623bbc64940318672084c0718e3c804f009c0048015002221da013cd8b002a14cc2de830500221e5c10980b0804300cc7d68221188e57ba00ac0a70042002400a879b249900866c58015000e15f406c8fd1004e005c315802116220062010cd8b0afa3f4400a802710f6032c3cd913f0ce22444056803123fa0f041e98021020d00c6338887b0afa44fc004814f0b26439c01c83f9011a1594a3d80f4802f005c021402b80aa2eba013cd8b0afa3f4402a800701b2173c89f8015016a02043304017869601da004c0cf0de200242848030801b026c0398017001a00ac05c80070cda1b5404983471b820182010c5e90071005e04d8021004e036400b8238804f026c65e8812804300ac11d8094802f08ec0268041002e00ac04d887b102602e4003866d0daa0084019803715aa0a1c48988e102fe116402b80bf104e0d1c41e8dfb004d01360158fc70476026c43d88130a12477c02686a5017a247c68d8033134901368ef88c5134a06f43cf400d82ae026c4098053039a0032015d51901362f4c064895b102619c400b802b10f6100c1918725122219c43cd803500760c1419e9327068603ac0dc86b50d2a1d3c804811f009a244a064c09b102624441839631036e0d0a05fc5a91e9900e601c828716b6197c26f9008801b030c00688b70b7a030c05f8ad5265e530a05ed469123e1ec40de820315a902e604d805e802f030c43d801681630fd4073401781621c5c04d8813017a005c06b80b901da139462740bda7ae0d0a00bc0b10136204c05f8ad50192071c0e287e7151200e41a18017017a04ac44781f501da039c08586572a8e152c13a83f4819302c406480b903d2437a064c09b1026032405880bf15aa03cc3e78a89007253f41a180bd0cae4c3a079d4e701e50326105820c817f02fc06480ec8137026c06180f0813703c40bf809b00f2048401e8018824308cc00380290ba20484414885524a20572090d4c103060102078c029067d02e606180b101e1026eb2480b90b7e1c84014809b10f6473c12089b304620cfc75e818b1edd03ae1bc830680ff02443f9807e8047039c109833907ea14d4011409190f603ac1e983c109f21404048822b007200a40c9409180fe024407583d3020e179486694d2820f0f4c11c40eb812202ce003810500c10246579807f9b16036403f83d1000e0206315806080ff362c032c0d9020e0182029c5ab00f1013e00d804901020192000c5db01564c3cb1986790bfa00041e683c3033a031419f834300a653f44b380f7016603ac02788f72695014e39280a901220862000c01b013e19e42ed9633046608bc00880610242000438980530e3601fc342805f008f006c33c85db0bfa0ebc0408047008201f436b813c8003006c33c80110e2e0ce40004121a74e27ca01fc40f007d047620c803e8237105401f4119883600fa08ac427007d01c6038803e8227108401f4111885600fa087c42f007d043620e803e820f18c401f41058c6e00fa081c425007d0406209803e81ff10b401f40fd882200fa07dc429007d03e62c385c081eb161c2e5404f8b3e013a078c5a1009d03b62d1804e81d7169402740d788de013a068c195009d0326238804e818b065c02740c38322013a05fc517009d02f628c804e816316e402740ad8b6a013a055c511009d027627c809c8123039404840a98e4a2d62015c0dd0055026e33e8132811b179c0ed408580aa035a03dc67b0381018e2d58b8c80ab02ac02a80a8807b00a48e7402d822a00fa014c0290466026c033803d00aa44fc009823d188e0d0c0cc8339005900f6014823300ce00f2014c0ad01360d34033887b00c20d0c11982310456001c0318029031a00e403d80bf00320214a8f80d8810b18ac4d7407b813608ac43d82310686018c0c680390466001c0308085069a19f40738cf30a261d7403d80d9055e18ac0da808c80f7026c009822b10f608c41a18063031a00e462383610646021433e8cf300f622941fb875d01b24c0c05881b7060a1a8c07a40b1813608cc003806104620d0c031818d0eba0364315867d19e6039c042834d011b04941834063813608c41198343188e018443d80ad010a019c33e806306c2004c191808d05ce06649ab830721a6407c0588fa51b660ff422840b181ce4994157810b18e102361198007045608c4030834310f62c5c064895d003201e4020931f0772023406c40ad8136019c33e805510f6311c1a18233015a0b9c0cc8f31060e))) (q (q (ReplayFast.packedGroup 5 0x1ba48c0887b001e461400a8017231215147ec4017800200440098bab2a66178443a80dd00da1acc9a594af1ba1005600086e9230221ec00791850022102c71991752ae9003e0098011001e037c26a84e300da1aca007c001001a1ba4019918110f6007c94083051a16004c00888770a2a04dc062840b01ea46242ec81170ace1bfc00786b3002a0ffc19e807b1ba1005600f80b70d61003e00880131489003661e800080171b3c2969382800708b491b40018006019c000400380060002003cca11ca6046c72c40038136015411980070052524c01e800300120cf419f827901a201bc0498041069209b400c87670d0a199454280272592020a001c00d001601ac001400d81260104014833d04da026c02a8233000e00f400c866501e205fc07487670daa057c38c80e321a9002e014833d04da03c40bf8233000e00f400c85d10136003c005834900ea057442b882b29820032007c029067a09b4078817f0466001c01e80190cca018c03c400b80fa057442b882b2982002a001c09b01d2000a006c0090049000e11980070daa026c02a803d003219940048879109e3ccc5d5800300820184a4180d92a06020c0828f8a80170024020400380520cfc342803d003200a411980070136015400195ef006604d40968131067a09b43b3800b19aa0c1c6a980d88007036c07780028017034c3158c8a800700f4014809b032657bc51e809b004200a4a498231027d0006006887b001600043048ab12a22004c008890a8003002c007800100220054488400180be002c00780010bb621ec00492670006028401a80171d4a1a140238060802f0c044b390088007036403080650126000c025400f802e003c02f4017800e036402a801700ee0804034401780be001c06c8055011e0182007c34b00dd002e00c887b0016182400385d1018e0024a8f86ed002e032c02a879b00564ea41d7800f01563adc011840108a213ec0664023820a0212007cfab004229acaf7400b802e032c00c887b00120364011800f0016028405793ff1f56067401a822f026204b470a802f06721bc4114832f01ce084c071834d02d62d3c7ff848500f1003e06c801900260184032800f0cd2012406a805c801f004c065802300321a1c007804e8047006402a8ff3018e21fc0c08878802f006443d800900221c9401180071fe6031c01880d90dc21a1c2e88055006e0d3419e826d1ac2191400b88530c5620f42f8403780aa4a5c443888b002e20ec31585f0806300443928023008a0024376803119e20044200951f0dda1a2c50d879b014900c600887250cf63e6404e80a9150a0772011c0092422028407c8fab018a) (ReplayFast.packedGroup 4 0xc2c668401d8002007c086811d0022003c0028fcf002621dc3cb8977001a001c3748cdb003a33d200fc0010022003c0028fcf002621dc3cb8977001a001c00b8cd6803b1bfc7e3801987be08dc8bc401780023f3ca748015802e0002003c0070002006407d810119ce1bfc00a4019800233ac07e8087002b3f1c00d83b2800f00041d780ff0222045408d8f131e2e37dc37f816f1f8e3a8c00340058022004c0028e5f012e005200bc01b07bd001600080150f2e004c00888771f9e066c0078bab10f61c0c4cc8305002e00646ed8caf00e2046474b8005245a12ba002cc5b02461bf4638800480330004374811302020434656801f194d005e00080150f2e00440098bab0e060c1462d86e9001e266443b8fcf10f6006400e86fd18e2005c13182650202043465f8cbb003f1bfc48a85fb218a016c7e385f923ee3b9200bc19b002e0744394902b0176512a00ec0110026558c25740198002005400880130dd221dc007887b01ba036c06f83ff246e063406180f50ada144c8c2803a802b000437480010022004c5d58015060e21dc3cb81870426006c48a80190dfa0104938810501063aec66f82611d110066000800f0022004c07b806d1cbe0cfc06d8a85045a00742b64017a5de377a001c5650ad251ec001401580020c1491e400f8002)) (q (ReplayFast.packedGroup 3 0xecc6328e4f02263252003c001000a003c00880131f9e21dc3cb8977001a001c00b801f003200747518c6502264e7200fd4e9000100760008011001e004c43b8797001a1ba400c80990dfe0074289856d28f648dc06180f509ca028c359401d8026004443b887b003a08c400f8c510a2a23fa00fc3050019007600683050002204c00c800d0f2e003c04c86ff000a004c008887700a2360c95580c0803300043748fcf0031005e0008011001e00147e7801310ee1e5c4bb800d000e007400b8cde803b0004008800f000a3f3c00988770f2e25dc00680071756007c086801d002e329c66e8c770dfe3f1c6e88b6506ca) (ReplayFast.packedGroup 2 0x190e30001000e0008015000e0014007801100261ba443b87970426150c001800d0dfe00b4005805100b20022005c4a526b5002600086e910ee000c004800b25ea37a200ac015000e001400780110f2e083a00ac001000e001400780110026002400a8fdd0036207c4bb88770a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41834 : (runProg 6 (evenMask 217) (s41834,get4 s41834 0) p41834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,Z4929,Z772,Z772⟩,⟨(R u107 Z1799 107),(R (R Z5769 u48 48) u112 112),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2619,(R Z7292 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z180,Z3877,Z180,Z180⟩,⟨(R u93 Z1058 93),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1927,(R Z6762 u116 116),Z1927,Z1927⟩,⟨(R u126 Z2816 126),(R Z7594 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4442 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5252,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2075 120),(R Z6883 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7806 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4772 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1642,Z5600,Z1642,Z1642⟩,⟨(R u107 Z2276 107),Z7048,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z4984 u48 48) u112 112),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1828,(R (R Z5841 u48 48) u112 112),Z1828,Z1828⟩,⟨(R Z2663 u116 116),Z7417,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,(R Z3991 u76 76),Z267,Z267⟩,⟨Z1106,(R Z5134 u84 84),Z1106,Z1106⟩,⟨Z1957,(R Z6791 u116 116),Z1957,Z1957⟩,⟨(R Z2877 u127 127),(R (R Z7650 u28 28) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4527 u48 48) u112 112),Z387,Z387⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨Z2157,Z6900,Z2157,Z2157⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7844 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z657,(R Z4832 u76 76),Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5633 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2345 u125 125),(R Z7105 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z5010,Z922,Z922⟩,⟨Z1851,Z6715,Z1851,Z1851⟩,⟨Z2735,(R Z7450 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z298,(R (R Z4096 u48 48) u112 112),Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z6837 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7716 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4650 u48 48) u112 112),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5439,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2188 u122 122),Z6942,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3353⟩,⟨⟨Z696,(R Z4855 u76 76),Z696,Z696⟩,⟨Z1740,(R (R Z5680 u48 48) u112 112),Z1740,Z1740⟩,⟨(R Z2396 u112 112),(R Z7165 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z5043,Z976,Z976⟩,⟨Z1897,Z6740,Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z7482,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5215 u48 48) u112 112),Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z6862,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7761 u28 28) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4739 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u93 Z1590 93),Z5482,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2235 107),(R Z6996 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3412⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5726,Z1760,Z1760⟩,⟨(R u121 Z2544 121),(R Z7249 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u48 48),Z4933,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u107 Z1808 107),Z5777,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2633,(R Z7305 u116 116),Z2633,Z2633⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1072,(R Z5115 u84 84),Z1072,Z1072⟩,⟨Z1934,Z6775,Z1934,Z1934⟩,⟨(R u63 Z2839 63),(R Z7610 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6888,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R Z7815 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z626,(R (R (R Z4777 u48 48) u76 76) u112 112),Z626,Z626⟩,⟨Z1652,Z5604,Z1652,Z1652⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z5853,Z1832,Z1832⟩,⟨Z2669,Z7422,Z2669,Z2669⟩⟩,⟨⟨Z271,(R (R (R Z4021 u48 48) u76 76) u112 112),Z271,Z271⟩,⟨(R u82 Z1115 82),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1965,Z6811,Z1965,Z1965⟩,⟨(R u120 Z2914 120),(R Z7671 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4539,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1389 u89 89),(R (R Z5293 u48 48) u112 112),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2162,Z6911,Z2162,Z2162⟩,Z3319⟩,⟨⟨Z675,(R Z4838 u76 76),Z675,Z675⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),(R Z7130 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z5017,Z938,Z938⟩,⟨Z1859,(R Z6721 u28 28),Z1859,Z1859⟩,⟨(R Z2744 u61 61),Z7454,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z6843 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4655 u48 48) u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),(R (R Z5447 u48 48) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2220 107),Z6964,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3372⟩,⟨⟨(R Z703 u94 94),(R Z4866 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R (R Z5689 u48 48) u112 112),Z1746,Z1746⟩,⟨(R u107 Z2440 107),Z7191,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5060 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1903,Z6744,Z1903,Z1903⟩,⟨(R u62 Z2781 62),(R Z7486 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨Z2030,Z6866,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7769,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,(R (R (R Z4744 u48 48) u76 76) u112 112),Z547,Z547⟩,⟨Z1608,(R (R Z5489 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u107 Z2239 107),Z7009,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3425⟩,⟨⟨(R u71 Z740 71),(R Z4911 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,(R (R Z5733 u48 48) u112 112),Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z4958,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1820,(R (R Z5819 u48 48) u112 112),Z1820,Z1820⟩,⟨Z2655,(R Z7375 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3886,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z5121 u84 84),Z1092,Z1092⟩,⟨Z1942,Z6782,Z1942,Z1942⟩,⟨(R Z2848 u56 56),(R Z7616 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4486 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5264,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6892,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),Z7823,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1658 u94 94),Z5611,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2323,(R Z7072 u28 28),Z2323,Z2323⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4996,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1836,Z6029,Z1836,Z1836⟩,⟨Z2676,Z7437,Z2676,Z2676⟩⟩,⟨⟨Z289,(R Z4026 u76 76),Z289,Z289⟩,⟨Z1129,(R Z5146 u84 84),Z1129,Z1129⟩,⟨Z1971,Z6818,Z1971,Z1971⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7689 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4567,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),Z5301,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2173,Z6924,Z2173,Z2173⟩,Z3324⟩,⟨⟨Z680,(R Z4844 u76 76),Z680,Z680⟩,⟨Z1714,Z5658,Z1714,Z1714⟩,⟨(R u62 Z2367 62),Z7145,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5031,Z943,Z943⟩,⟨(R Z1867 u116 116),Z6726,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2757,Z7463,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5179 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7749 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4666 u48 48) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1563 63),Z5456,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 Z2224 107),(R Z6980 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3378⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z7197,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩⟩,⟨⟨⟨Z157,Z3863,Z157,Z157⟩,⟨Z1046,(R (R (R Z5066 u48 48) u84 84) u112 112),Z1046,Z1046⟩,⟨Z1914,Z6751,Z1914,Z1914⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7584,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4231,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R Z5240 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6870,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7780 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z553,(R (R Z4757 u76 76) u84 84),Z553,Z553⟩,⟨(R (R Z1628 u28 28) u64 64),Z5504,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2256,Z7021,Z2256,Z2256⟩,Z3434⟩,⟨⟨(R u71 Z748 71),(R Z4916 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),Z5739,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2582 u18 18),(R Z7270 u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4979,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1824,Z5826,Z1824,Z1824⟩,⟨Z2659,Z7411,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u18 18),(R Z5128 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1953,Z6787,Z1953,Z1953⟩,⟨(R u120 Z2857 120),Z7627,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4506,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z5272,Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),(R Z7830 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z647,(R Z4827 u76 76),Z647,Z647⟩,⟨(R u1 Z1672 1),Z5627,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,Z7078,Z2336,Z2336⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5005 u48 48) u112 112),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1845,(R Z6409 u28 28),Z1845,Z1845⟩,⟨Z2686,(R Z7446 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5152 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z6829 u28 28),Z1975,Z1975⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7698,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨Z440,(R (R Z4623 u48 48) u112 112),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5431,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2183 u122 122),(R Z6936 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3337⟩,⟨⟨Z687,(R Z4851 u76 76),Z687,Z687⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R u126 Z2384 126),Z7153,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5037 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R Z7472 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4165 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6857,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z7755 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1581 93),Z5467,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2230 107),(R Z6992 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z4889 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z7220,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3618⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R u93 Z1051 93),(R Z5071 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1922,Z6757,Z1922,Z1922⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7590 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4343 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),Z5245,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),(R Z6876 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7799,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4762 u76 76) u84 84),Z561,Z561⟩,⟨Z1637,Z5592,Z1637,Z1637⟩,⟨(R (R Z2264 u43 43) u48 48),Z7040,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3443⟩,⟨⟨Z758,Z4924,Z758,Z758⟩,⟨(R u107 Z1793 107),(R (R Z5761 u48 48) u112 112),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u82 Z2596 82),Z7278,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4930 u48 48) u112 112),Z775,Z775⟩,⟨(R u107 Z1802 107),(R (R Z5770 u48 48) u112 112),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2620,Z7299,Z2620,Z2620⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3878,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),(R Z5096 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4443 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),Z5253,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2078 u112 112),Z6884,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7808,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z621,(R Z4773 u76 76),Z621,Z621⟩,⟨Z1649,(R (R Z5601 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2282,Z7049,Z2282,Z2282⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4985,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1829,(R (R Z5843 u48 48) u112 112),Z1829,Z1829⟩,⟨(R Z2664 u116 116),Z7418,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,(R Z4002 u76 76),Z268,Z268⟩,⟨(R u82 Z1108 82),(R Z5136 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1961,Z6792,Z1961,Z1961⟩,⟨(R u120 Z2908 120),(R Z7665 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4528 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨Z2159,Z6902,Z2159,Z2159⟩,⟨(R u126 Z3303 126),(R Z7849 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z660,(R Z4833 u76 76),Z660,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5634 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2346 u125 125),Z7112,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R (R Z5014 u48 48) u112 112),Z924,Z924⟩,⟨Z1853,Z6716,Z1853,Z1853⟩,⟨(R Z2740 u61 61),(R (R Z7451 u28 28) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4099,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5168 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z6840 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7728 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4651 u48 48) u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5441,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2216 107),(R Z6944 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3355⟩,⟨⟨(R Z699 u94 94),(R Z4860 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨Z2401,(R Z7168 u116 116),Z2401,Z2401⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z5045,Z977,Z977⟩,⟨Z1899,Z6741,Z1899,Z1899⟩,⟨Z2772,Z7483,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),Z4206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨(R u71 Z2022 71),Z6863,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7764 u28 28) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4740 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1591 93),Z5484,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2236 107),(R Z6997 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3413⟩,⟨⟨(R u71 Z733 71),(R Z4908 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z5727,Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z787,Z4935,Z787,Z787⟩,⟨Z1814,Z5779,Z1814,Z1814⟩,⟨Z2635,(R Z7322 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3882,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1076,(R Z5117 u84 84),Z1076,Z1076⟩,⟨Z1937,(R Z6777 u116 116),Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z7612,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4475,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5260,Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6889,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3192 62),(R Z7817 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4778 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1654 u94 94),Z5606,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2318 u61 61),Z7064,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4991,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨Z2670,Z7427,Z2670,Z2670⟩⟩,⟨⟨Z286,(R (R (R Z4022 u48 48) u76 76) u112 112),Z286,Z286⟩,⟨Z1118,(R Z5142 u84 84),Z1118,Z1118⟩,⟨Z1966,Z6813,Z1966,Z1966⟩,⟨(R u120 Z2920 120),(R Z7676 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u89 89),(R (R Z5294 u48 48) u112 112),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2164,Z6912,Z2164,Z2164⟩,Z3320⟩,⟨⟨Z676,(R Z4839 u76 76),Z676,Z676⟩,⟨(R u65 Z1704 65),Z5655,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),(R (R Z7135 u28 28) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z5019,Z940,Z940⟩,⟨Z1862,Z6723,Z1862,Z1862⟩,⟨(R Z2745 u61 61),Z7457,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4147 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6844 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7743 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R (R Z4657 u48 48) u112 112),Z484,Z484⟩,⟨(R u62 Z1520 62),Z5448,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2221 107),(R Z6969 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3373⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R (R Z5691 u48 48) u112 112),Z1749,Z1749⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7192 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5061 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1905,Z6745,Z1905,Z1905⟩,⟨(R u62 Z2789 62),(R Z7568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5236,Z1203,Z1203⟩,⟨(R Z2052 u48 48),(R Z6867 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3048 121),(R Z7774 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4745 u76 76),Z548,Z548⟩,⟨Z1609,(R (R Z5490 u48 48) u112 112),Z1609,Z1609⟩,⟨(R u107 Z2240 107),Z7016,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3427⟩,⟨⟨(R u71 Z742 71),(R Z4913 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5734 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2556,Z7265,Z2556,Z2556⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z4959 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1821,(R (R Z5821 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2656,Z7378,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u18 18),(R Z5122 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1949,(R Z6783 u28 28),Z1949,Z1949⟩,⟨(R u120 Z2852 120),(R Z7621 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4487 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z5266,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6893,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7825 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4807 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨Z2325,Z7074,Z2325,Z2325⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4997,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1837,Z6041,Z1837,Z1837⟩,⟨Z2680,(R Z7442 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z290,(R Z4030 u76 76),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5149 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,(R Z6819 u28 28),Z1972,Z1972⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7690 u28 28),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),Z5303,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2175,Z6925,Z2175,Z2175⟩,Z3326⟩,⟨⟨Z682,(R Z4845 u76 76),Z682,Z682⟩,⟨Z1723,Z5659,Z1723,Z1723⟩,⟨(R u62 Z2368 62),Z7146,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3528⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3805,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z958,Z5032,Z958,Z958⟩,⟨(R Z1868 u116 116),(R Z6729 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2758,(R Z7466 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5181 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6849,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4667 u48 48) u112 112),Z493,Z493⟩,⟨(R u63 Z1571 63),(R (R Z5457 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2225 107),Z6985,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3380⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5700,Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z7198,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨(R Z1047 u29 29),(R Z5067 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1919,Z6753,Z1919,Z1919⟩,⟨(R u126 Z2803 126),Z7587,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4239,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1208 u56 56),Z5241,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6872 u116 116),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3071,(R Z7792 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z555,(R (R Z4758 u76 76) u84 84),Z555,Z555⟩,⟨(R (R Z1629 u28 28) u64 64),Z5587,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2257,(R Z7025 u116 116),Z2257,Z2257⟩,Z3437⟩,⟨⟨(R u71 Z749 71),(R Z4917 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),Z5741,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2584 u18 18),Z7273,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4980,Z811,Z811⟩,⟨Z1825,Z5828,Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z7412,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3978 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u18 18),(R (R (R Z5131 u48 48) u84 84) u112 112),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1954,Z6788,Z1954,Z1954⟩,⟨(R u120 Z2858 120),(R Z7628 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4515,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,Z5273,Z1374,Z1374⟩,⟨Z2136,Z6897,Z2136,Z2136⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7832 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R Z4828 u76 76),Z652,Z652⟩,⟨(R u65 Z1689 65),Z5628,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2339,(R Z7080 u116 116),Z2339,Z2339⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z917,Z5006,Z917,Z917⟩,⟨Z1846,(R Z6441 u116 116),Z1846,Z1846⟩,⟨(R Z2689 u56 56),(R Z7447 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z294,Z4091,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5155 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,Z6831,Z1976,Z1976⟩,⟨(R u57 Z2935 57),(R Z7710 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z453,(R (R Z4624 u48 48) u112 112),Z453,Z453⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2185 u122 122),Z6938,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3341⟩,⟨⟨Z689,(R (R (R Z4852 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R u126 Z2391 126),(R Z7156 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3821,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z967 u84 84),(R (R Z5038 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z7474,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4167 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5210,Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7757 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4733 u76 76) u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1582 93),Z5469,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2232 107),(R Z6993 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R Z4890 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R Z7225 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1053,(R Z5090 u84 84),Z1053,Z1053⟩,⟨Z1923,Z6759,Z1923,Z1923⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7591 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4347,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5247,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2068 120),Z6878,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7800,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4764 u76 76) u84 84),Z564,Z564⟩,⟨Z1638,Z5593,Z1638,Z1638⟩,⟨(R (R Z2267 u43 43) u48 48),Z7042,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3445⟩,⟨⟨Z761,Z4925,Z761,Z761⟩,⟨Z1794,Z5762,Z1794,Z1794⟩,⟨(R u82 Z2605 82),(R Z7285 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z4931,Z779,Z779⟩,⟨Z1803,(R (R Z5772 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2623,Z7300,Z2623,Z2623⟩⟩,⟨⟨(R Z189 u76 76),Z3879,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1064 93),(R Z5098 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,⟨Z2825,(R Z7596 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4470,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5254,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,⟨(R Z3120 u122 122),(R Z7810 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4774 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7051 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4986,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5845 u48 48) u112 112),Z1830,Z1830⟩,⟨Z2665,Z7420,Z2665,Z2665⟩⟩,⟨⟨Z269,(R Z4010 u76 76),Z269,Z269⟩,⟨(R u82 Z1109 82),(R Z5138 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1962,(R Z6808 u28 28),Z1962,Z1962⟩,⟨(R u120 Z2912 120),Z7667,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4530,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨Z2160,Z6909,Z2160,Z2160⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7851 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z663,(R Z4834 u76 76),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5636 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2347 u125 125),(R Z7116 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z5015,Z926,Z926⟩,⟨Z1855,Z6718,Z1855,Z1855⟩,⟨(R Z2741 u61 61),(R Z7452 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4102,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z6841 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7737 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R (R Z4652 u48 48) u112 112),Z473,Z473⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5443,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u107 Z2217 107),Z6960,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3357⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,(R (R Z5687 u48 48) u112 112),Z1743,Z1743⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7170 u116 116),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z5047,Z980,Z980⟩,⟨Z1900,Z6742,Z1900,Z1900⟩,⟨(R u62 Z2777 62),(R Z7484 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4207,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z5218,Z1193,Z1193⟩,⟨(R u71 Z2023 71),Z6864,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R Z7766 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4741 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1604 u127 127),Z5486,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2237 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3422⟩,⟨⟨(R u71 Z736 71),(R Z4909 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,Z5728,Z1762,Z1762⟩,⟨(R u121 Z2548 121),(R Z7252 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,Z4953,Z798,Z798⟩,⟨Z1818,(R (R Z5817 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2651,(R Z7356 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1079,(R Z5119 u84 84),Z1079,Z1079⟩,⟨Z1939,Z6780,Z1939,Z1939⟩,⟨(R u63 Z2842 63),Z7613,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4482,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),(R (R Z5261 u48 48) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),Z6890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3193 62),(R Z7821 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4780 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1655 u94 94),Z5609,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2319 u61 61),Z7069,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z897 82),Z4992,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1834,Z5858,Z1834,Z1834⟩,⟨Z2674,Z7429,Z2674,Z2674⟩⟩,⟨⟨Z287,(R (R (R Z4023 u48 48) u76 76) u112 112),Z287,Z287⟩,⟨(R u82 Z1121 82),(R Z5143 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1968,Z6814,Z1968,Z1968⟩,⟨(R u120 Z2924 120),(R Z7683 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4562 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u89 89),(R (R Z5296 u48 48) u112 112),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2166,(R Z6915 u116 116),Z2166,Z2166⟩,Z3321⟩,⟨⟨Z677,(R (R (R Z4842 u48 48) u76 76) u112 112),Z677,Z677⟩,⟨Z1706,(R (R Z5656 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u62 Z2358 62),Z7137,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3800,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,(R (R Z5029 u48 48) u112 112),Z941,Z941⟩,⟨(R Z1865 u116 116),Z6724,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2746,(R Z7459 u116 116),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z310 7),(R Z4151 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6845 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7744 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4658 u48 48) u112 112),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u107 Z2222 107),(R Z6972 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3375⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨Z2507,Z7194,Z2507,Z2507⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨Z1909,(R Z6746 u116 116),Z1909,Z1909⟩,⟨(R u62 Z2790 62),(R Z7578 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4226 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5237,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),Z6868,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7776,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z550,(R (R Z4755 u76 76) u84 84),Z550,Z550⟩,⟨Z1614,(R (R Z5492 u48 48) u112 112),Z1614,Z1614⟩,⟨(R u107 Z2241 107),Z7017,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R (R Z5736 u48 48) u112 112),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z7266,Z2560,Z2560⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),Z4960,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨Z2657,(R Z7381 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3899,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5125 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1951,Z6785,Z1951,Z1951⟩,⟨(R u120 Z2854 120),Z7622,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),(R (R Z5270 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6894,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3207 126),Z7827,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4809 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1663 1),(R (R Z5625 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z7075,Z2330,Z2330⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z909 82),Z5000,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1838,Z6057,Z1838,Z1838⟩,⟨Z2681,(R Z7444 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z291,(R Z4036 u76 76),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6822,Z1973,Z1973⟩,⟨(R u120 Z2928 120),(R Z7693 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4575,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,Z3328⟩,⟨⟨Z683,(R Z4847 u76 76),Z683,Z683⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨(R u126 Z2380 126),Z7147,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z5034,Z961,Z961⟩,⟨(R Z1869 u116 116),Z6731,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z6854 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z499,Z4674,Z499,Z499⟩,⟨(R Z1574 u29 29),Z5459,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2226 107),Z6986,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨(R u57 Z2521 57),(R Z7200 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3616⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R Z1049 u29 29),(R Z5068 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1920,(R Z6754 u28 28),Z1920,Z1920⟩,⟨(R u126 Z2806 126),(R Z7588 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,Z4331,Z334,Z334⟩,⟨Z1210,Z5242,Z1210,Z1210⟩,⟨Z2057,Z6874,Z2057,Z2057⟩,⟨(R Z3092 u64 64),Z7797,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z557,(R (R Z4760 u76 76) u84 84),Z557,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),Z5588,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2258,(R Z7032 u116 116),Z2258,Z2258⟩,Z3439⟩,⟨⟨(R u71 Z751 71),(R Z4919 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5743,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2585 u18 18),Z7275,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R (R Z5838 u48 48) u112 112),Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z7413 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3979 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1103 82),(R Z5132 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1955,Z6789,Z1955,Z1955⟩,⟨Z2863,(R Z7632 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),Z4523,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R (R Z5285 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7838 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,(R Z4830 u76 76),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2342 u125 125),Z7096,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z918,Z5007,Z918,Z918⟩,⟨Z1848,Z6713,Z1848,Z1848⟩,⟨(R Z2691 u56 56),(R Z7448 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z295,(R (R Z4094 u48 48) u112 112),Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z7712,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4627,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5436 u48 48) u112 112),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2186 u122 122),Z6939,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3351⟩,⟨⟨Z691,(R Z4853 u76 76),Z691,Z691⟩,⟨Z1735,Z5668,Z1735,Z1735⟩,⟨(R u126 Z2393 126),Z7158,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R Z968 u84 84),(R (R Z5040 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z6737,Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z7477 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4170 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5211,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7759 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4734 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R u107 Z2233 107),(R Z6994 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),(R Z4892 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z5715,Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z7238 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨(R u93 Z1054 93),(R Z5092 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,Z6760,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7592 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5248,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2069,(R Z6879 u116 116),Z2069,Z2069⟩,⟨Z3107,(R Z7801 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4766 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1639,Z5594,Z1639,Z1639⟩,⟨(R u107 Z2270 107),(R Z7043 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3446⟩,⟨⟨Z764,Z4926,Z764,Z764⟩,⟨(R u107 Z1796 107),Z5764,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7288 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),Z4932,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u107 Z1805 107),Z5774,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z7303,Z2632,Z2632⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1067 93),(R Z5100 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1933,Z6772,Z1933,Z1933⟩,⟨(R u63 Z2836 63),Z7605,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4473,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5256,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z6886,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7813 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4776 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1651,Z5603,Z1651,Z1651⟩,⟨Z2295,Z7060,Z2295,Z2295⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4987,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R Z5848 u48 48) u112 112),Z1831,Z1831⟩,⟨Z2668,(R Z7421 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4019 u76 76),Z270,Z270⟩,⟨(R u82 Z1114 82),(R Z5140 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1963,Z6810,Z1963,Z1963⟩,⟨(R u120 Z2913 120),Z7668,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4531,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u89 89),(R (R Z5292 u48 48) u112 112),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2161,Z6910,Z2161,Z2161⟩,Z3318⟩,⟨⟨Z667,(R Z4836 u76 76),Z667,Z667⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2348,(R Z7126 u116 116),Z2348,Z2348⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5016,Z935,Z935⟩,⟨Z1857,Z6720,Z1857,Z1857⟩,⟨(R Z2743 u61 61),Z7453,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z6842 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4654 u48 48) u112 112),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1515 62),Z5444,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2219 107),(R Z6961 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3359⟩,⟨⟨(R Z702 u94 94),(R Z4864 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R (R Z5688 u48 48) u112 112),Z1744,Z1744⟩,⟨(R u107 Z2438 107),(R Z7172 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z5052,Z989,Z989⟩,⟨Z1902,Z6743,Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z7485,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4211,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1194,Z5220,Z1194,Z1194⟩,⟨Z2024,Z6865,Z2024,Z2024⟩,⟨(R u121 Z3046 121),(R (R Z7768 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4743 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,(R (R Z5488 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u107 Z2238 107),Z7003,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3424⟩,⟨⟨(R u71 Z739 71),(R Z4910 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R (R Z5732 u48 48) u112 112),Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z7253 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u76 76),Z4954,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,(R (R Z5818 u48 48) u112 112),Z1819,Z1819⟩,⟨Z2652,Z7370,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1090,Z1090⟩,⟨Z1940,Z6781,Z1940,Z1940⟩,⟨(R u63 Z2843 63),Z7614,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4485 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z5262,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6891 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7822,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z632,(R Z4805 u76 76),Z632,Z632⟩,⟨(R Z1656 u94 94),(R (R Z5610 u48 48) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2320 u61 61),Z7071,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4995 u48 48) u112 112),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1835,(R Z6021 u116 116),Z1835,Z1835⟩,⟨Z2675,(R Z7434 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z288,(R (R (R Z4024 u48 48) u76 76) u112 112),Z288,Z288⟩,⟨(R Z1126 u94 94),(R Z5144 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,(R Z6816 u116 116),Z1969,Z1969⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7688 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4564 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u89 89),Z5299,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2171,(R Z6922 u28 28),Z2171,Z2171⟩,Z3322⟩,⟨⟨Z679,(R Z4843 u76 76),Z679,Z679⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R u62 Z2365 62),(R Z7143 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z5030,Z942,Z942⟩,⟨Z1866,Z6725,Z1866,Z1866⟩,⟨Z2755,Z7461,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z314 7),(R Z4159 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5178 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4659 u48 48) u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1560 63),Z5452,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2223 107),Z6976,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3376⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,Z5694,Z1751,Z1751⟩,⟨(R u57 Z2509 57),Z7195,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R Z1044 u29 29),(R Z5065 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1911,Z6749,Z1911,Z1911⟩,⟨(R u62 Z2792 62),Z7581,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4227 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5239,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6869,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3059 121),Z7777,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R (R Z4756 u76 76) u84 84),Z551,Z551⟩,⟨Z1620,Z5495,Z1620,Z1620⟩,⟨Z2242,(R Z7020 u116 116),Z2242,Z2242⟩,Z3430⟩,⟨⟨(R u71 Z746 71),(R Z4915 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨Z2581,Z7267,Z2581,Z2581⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z4962,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1823,Z5824,Z1823,Z1823⟩,⟨Z2658,(R Z7393 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3947 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,(R Z5127 u84 84),Z1100,Z1100⟩,⟨Z1952,Z6786,Z1952,Z1952⟩,⟨(R u120 Z2855 120),(R Z7625 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4494,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7828 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4826 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z7077,Z2332,Z2332⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5004,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1844,(R Z6309 u28 28),Z1844,Z1844⟩,⟨Z2682,(R Z7445 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z292,Z4082,Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R Z6827 u116 116),Z1974,Z1974⟩,⟨(R u120 (R Z2929 u116 116) 120),(R (R Z7695 u28 28) u116 116),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4622 u48 48) u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 Z1433 90),Z5308,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2180,Z6928,Z2180,Z2180⟩,Z3333⟩,⟨⟨Z685,(R Z4849 u76 76),Z685,Z685⟩,⟨Z1726,(R (R Z5665 u48 48) u112 112),Z1726,Z1726⟩,⟨(R u126 Z2382 126),(R Z7150 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3808,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z964 u84 84),(R (R Z5036 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u116 116),Z6732,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2764,Z7471,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5188 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6856,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z514,Z4679,Z514,Z514⟩,⟨(R u93 Z1580 93),(R (R Z5466 u48 48) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2228 107),(R Z6990 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z5710 u48 48) u112 112),Z1755,Z1755⟩,⟨(R u57 Z2522 57),(R Z7217 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3617⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨Z1050,(R Z5069 u84 84),Z1050,Z1050⟩,⟨Z1921,Z6756,Z1921,Z1921⟩,⟨(R u126 Z2807 126),(R Z7589 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4342 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),Z5243,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z6875,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7798,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z559,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z559,Z559⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5591 u48 48) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2262,Z7038,Z2262,Z2262⟩,Z3441⟩,⟨⟨Z754,Z4922,Z754,Z754⟩,⟨Z1792,Z5748,Z1792,Z1792⟩,⟨(R Z2586 u18 18),(R Z7276 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4983,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1827,(R (R Z5839 u48 48) u112 112),Z1827,Z1827⟩,⟨(R Z2662 u116 116),Z7416,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,(R Z3990 u76 76),Z247,Z247⟩,⟨Z1105,(R Z5133 u84 84),Z1105,Z1105⟩,⟨Z1956,Z6790,Z1956,Z1956⟩,⟨Z2864,Z7636,Z2864,Z2864⟩⟩,⟨⟨Z386,(R (R Z4526 u48 48) u112 112),Z386,Z386⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨Z2151,(R Z6899 u116 116),Z2151,Z2151⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7842 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4831 u48 48) u76 76) u112 112),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5632 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2344 u125 125),(R Z7097 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,Z5008,Z919,Z919⟩,⟨Z1849,Z6714,Z1849,Z1849⟩,⟨Z2719,(R Z7449 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z296,(R (R Z4095 u48 48) u112 112),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6835,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7713,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z462,(R (R Z4649 u48 48) u112 112),Z462,Z462⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5437,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2187 u122 122),Z6940,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3352⟩,⟨⟨Z693,(R Z4854 u76 76),Z693,Z693⟩,⟨Z1739,Z5670,Z1739,Z1739⟩,⟨(R u126 Z2394 126),(R Z7161 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5042,Z969,Z969⟩,⟨Z1894,(R Z6738 u28 28),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z7481 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,Z5214,Z1183,Z1183⟩,⟨(R u71 Z2019 71),(R Z6861 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7760 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4738 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1585,(R (R Z5481 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u107 Z2234 107),(R Z6995 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3390⟩,⟨⟨(R u7 Z723 7),(R Z4894 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R (R Z5725 u48 48) u112 112),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z7246 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩,⟨⟨⟨Z166,Z3876,Z166,Z166⟩,⟨Z1056,(R Z5094 u84 84),Z1056,Z1056⟩,⟨Z1925,Z6761,Z1925,Z1925⟩,⟨(R u126 Z2815 126),(R Z7593 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R (R Z5251 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2072 120),(R Z6881 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3116,Z7802,Z3116,Z3116⟩⟩,⟨⟨Z599,(R Z4771 u76 76),Z599,Z599⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨(R u107 Z2271 107),Z7046,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3449⟩,⟨⟨Z770,Z4927,Z770,Z770⟩,⟨Z1797,(R (R Z5768 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2613,(R Z7290 u116 116),Z2613,Z2613⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41834 ok41834)
