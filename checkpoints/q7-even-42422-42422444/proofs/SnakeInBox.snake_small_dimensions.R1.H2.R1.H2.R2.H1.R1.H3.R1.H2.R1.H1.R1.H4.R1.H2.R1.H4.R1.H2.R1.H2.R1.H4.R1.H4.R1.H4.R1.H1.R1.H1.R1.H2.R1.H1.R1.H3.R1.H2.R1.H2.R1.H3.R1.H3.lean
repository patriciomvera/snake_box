import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s36341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 16107044875) (lf 12953329821) (lf 12953329821)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 828744803935240200) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 109961632350236) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206509461699) (lf 8265060184905422045248) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245323) (lf 5534689831825006821388) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 109960223064075) (lf 14161207443) (lf 14161207443)) (node (lf 1466517) (lf 1053954470104891432) (lf 1466517) (lf 1466517)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 8781541973183208931348) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12550643867) (lf 900825487650652224) (lf 12550643867) (lf 12550643867)) (node (lf 11732417495893935505438) (lf 1117002666804314156) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967005387) (lf 131957099724906) (lf 14967005387) (lf 14967005387)) (node (lf 17248821441) (lf 828759099599880230) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 900805692213264412) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 131953610063926) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 828750301493461000) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 3391845) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 8412724189696705167388) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 8486511185782886891584) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 828747003226963980) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220741) (lf 10469212167) (lf 1220741) (lf 1220741)) (node (lf 105015642841239) (lf 1080989262411497512) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262509764628) (lf 128656551526476) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 1044931880639922198) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280084) (lf 1035937874518523976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702560) (lf 1117009263874179116) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1843421) (lf 882782501033508876) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 8191264187117543702566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 8412535038512355262492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 8412634134196832010298) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 8781397851398063046664) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 109955994976296) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 855785093665898508) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429708439) (lf 100059182366731) (lf 14429708439) (lf 14429708439)) (node (lf 1581241) (lf 1080963973643681836) (lf 1581241) (lf 1581241)) (node (lf 16577716439) (lf 9150639019429028773972) (lf 16577716439) (lf 16577716439)) (node (lf 16712130775) (lf 828753601236353050) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846487) (lf 1053958868151468043) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 1053968763756265516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321431) (lf 891809491497566256) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 1044939578966261808) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 162730942472200) (lf 7822284264148849655836) (lf 162730942472200) (lf 162730942472200)) (node (lf 15638012101) (lf 9150593969139103825978) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 7305766411889671651336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 131953275027600) (lf 1116994970222805032) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510190665) (lf 8634103157169387765832) (lf 6510190665) (lf 6510190665)) (node (lf 1080995317913796782) (lf 828750302298767380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1515669) (lf 963870384875814966) (lf 1515669) (lf 1515669)) (node (lf 104466155389082) (lf 918839882200645676) (lf 104466155389082) (lf 104466155389082)) (node (lf 1761481) (lf 9150639026026098540640) (lf 1761481) (lf 1761481)) (node (lf 1007725) (lf 7305658338692754096160) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 7527136373262611120182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 5534689829625983565832) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195163) (lf 127556637884486) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548869) (lf 3522857) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 837755296490520604) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 8855392018564662329398) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426180) (lf 8191029983444245594120) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532865974057410602) (lf 8486421093999130017820) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1679437) (lf 9150503900445091135552) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 123154362793995) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1053958868151468072) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761491) (lf 8412724216084984234060) (lf 1761491) (lf 1761491)) (node (lf 1153054011731804336) (lf 6125039690877872898070) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12550627475) (lf 1008911878707740736) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372719) (lf 1008918473160097836) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060556353738) (lf 891787501265010696) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195139) (lf 891813892429758502) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1008892084880769052) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 7822284280641524072506) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 8191075019440519381000) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81605370723245044590002182) (lf 3539301) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 123155772080156) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 828750301761896460) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525670533) (lf 102263641554984) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 1117021358502264872) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 8412724220483030745172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135255098540210) (lf 999900282413105174) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223397525) (lf 954875280248963148) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 1080981565829988396) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 1071933685383413772) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 891813892698193962) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 9150503897146556252218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 7231916385199915925512) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139277) (lf 3482023) (lf 139277) (lf 139277)) (node (lf 62125695672361) (lf 125351036813352) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449731143) (lf 9150503904843137646664) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 127555697999884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551422750854) (lf 117653515894791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 900822184887795756) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650839) (lf 136353669906516) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 8781415875692177211418) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 1008923973335646294) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1117021358502264876) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 5460866824533992112136) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 1044943977012838448) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 8486367050803601473564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 9150620990736868098106) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 7453367386077380771848) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026926274868150312) (lf 3959873587) (lf 3959873587)) (node (lf 6510157841) (lf 8634112164368642523208) (lf 6510157841) (lf 6510157841)) (node (lf 1076488969238724782) (lf 828753600833699860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1515657) (lf 1035927978913873974) (lf 1515657) (lf 1515657)) (node (lf 4094124061) (lf 1026926274868150316) (lf 4094124061) (lf 4094124061)) (node (lf 1843413) (lf 136354475212896) (lf 1843413) (lf 1843413)) (node (lf 892989) (lf 7305676353091263610912) (lf 892989) (lf 892989))) (node (node (lf 53330676293663) (lf 1053968765702455398) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 8412580088802280210486) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806307) (lf 6493920521460625080328) (lf 6778806307) (lf 6778806307)) (node (lf 3391773) (lf 127558248497246) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286731) (lf 3260715) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 954848888546983964) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 117659958689846) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 6125012661583527231496) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 918820095555379332) (lf 3277151) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11068532865974057410572) (lf 112160655638556) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7315497029) (lf 8412670166292385923136) (lf 7315497029) (lf 7315497029)) (node (lf 1071986469458493610) (lf 7231790286609372577804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981046450943836164) (lf 954848891969896476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 1008923970718318632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8634103159368411021388) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 6494001593950499291158) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 12886007872) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 1080976068271767596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122059885199514) (lf 666609718919331852) (lf 122059885199514) (lf 122059885199514)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675)))) (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 1080949679992438812) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8486367067296275890234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 6494001586253917896712) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8855491083462813499420) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464460) (lf 125357211287616) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726117) (lf 7231871351402665394188) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632915856606773254) (lf 117656804573224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 837769590141796396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907479) (lf 9150593983432754987092) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023543) (lf 7305793441184017317910) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 1035940073541779532) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 1053965465221333036) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 792724802137096230) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 819750800901554310) (lf 8264979100320919928860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528713) (lf 8634031091878768312378) (lf 4899528713) (lf 4899528713)) (node (lf 9076843046387410583718) (lf 8781442887394336833544) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3473779) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 360488) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 8191246158425383026700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237141) (lf 131950455947308) (lf 1237141) (lf 1237141)) (node (lf 94905178115550791936065562) (lf 1008908577555300396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653068439) (lf 125358687682646) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161204) (lf 891813891624452122) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375858207) (lf 1117010364392734806) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 16643981356) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 6493884492663606050824) (lf 6510321697) (lf 6510321697)) (node (lf 3326229) (lf 127556101013566) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490069641) (lf 3244369) (lf 13490069641) (lf 13490069641)) (node (lf 102266259726498) (lf 105563585773596) (lf 102266259726498) (lf 102266259726498)) (node (lf 99740291179273090748661770) (lf 136351925076026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 7453376393276635529224) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 954873077803057192) (lf 1466531) (lf 1466531)) (node (lf 12396716463577138528272) (lf 128656283091016) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1657386792662171696) (lf 7305703368091958116372) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10404098780955983101962) (lf 12214919222) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 1116998268757737516) (lf 1564735) (lf 1564735)) (node (lf 2040033) (lf 128658162139236) (lf 2040033) (lf 2040033)) (node (lf 2105565) (lf 882806692772347936) (lf 2105565) (lf 2105565))) (node (node (lf 10625756950164884652048) (lf 15435874315) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 8633977046484216512566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459523) (lf 7305577260705321746440) (lf 7181459523) (lf 7181459523)) (node (lf 3211553) (lf 8191246189211708604484) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 548899) (lf 548899)) (node (lf 1368227) (lf 10469310492) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 7305604282303086018568) (lf 15906709733) (lf 15906709733))) (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8634031075386093895708) (lf 4228259887) (lf 4228259887)) (node (lf 59928551661581) (lf 116561118134336) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 1044916486805815308) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408787) (lf 1008892084880637963) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1080987063388209192) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 8634112166567665778764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811059) (lf 1044926383081701398) (lf 811059) (lf 811059))) (node (node (lf 33537319477269) (lf 963880277192015879) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 1026937269984591916) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 747674512212148236) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 8191237165519779430438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 7527091322972686172188) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 105565599039546) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 7305658325498614562824) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433759) (lf 3211631) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 647243) (lf 9150639008433912496192) (lf 647243) (lf 647243)) (node (lf 15906676941) (lf 828755799320117260) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 136348502523944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 954863182198259756) (lf 1515703) (lf 1515703)) (node (lf 12618104419007622332438) (lf 125358553464916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 6125039693076896153626) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 963886877550231636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 1053967664244621356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690001951) (lf 101166881873968) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 999900284157935664) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3293511) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 117660227125306) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835916005) (lf 999900281473581064) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 864793387331960872) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978770998051014) (lf 117661166649416) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192058031) (lf 7305586274501646270484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237129) (lf 360459) (lf 1237129) (lf 1237129)) (node (lf 105015911211163) (lf 1080966172666970156) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711868629) (lf 8634103170363527299168) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 7453376403172240179226) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966595743) (lf 1035951068658057312) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8264979114614571089974) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 7453115184498247565320) (lf 15101321377) (lf 15101321377)) (node (lf 3277079) (lf 999906881764573252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 352267) (lf 3375445) (lf 352267) (lf 352267)) (node (lf 1053944579064422562) (lf 8412616103305648078876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 8633977051981774651456) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 1044946173351772168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 85770966892555) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1117002666804314152) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8265096220299510841420) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 7305766418486741418004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008792731) (lf 1080966172666970123) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211759) (lf 1008916274136809516) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967087259) (lf 8855491124144743727206) (lf 14967087259) (lf 14967087259)) (node (lf 17249018081) (lf 1044942876427452448) (lf 17249018081) (lf 17249018081))) (node (node (lf 106113677910173) (lf 15704580202) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 8265060179407863906358) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 8781316786604770230280) (lf 15369789603) (lf 15369789603)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 16644104312) (lf 15100813469) (lf 15100813469)) (node (lf 125907840344261) (lf 112162400469046) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 7231799291609604079624) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 7822338307344378200092) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 8486421113790339317824) (lf 15772278987) (lf 15772278987)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 112159246352395) (lf 12013756563) (lf 12013756563)) (node (lf 1515669) (lf 1080976068271767592) (lf 1515669) (lf 1515669)) (node (lf 1745107) (lf 116561923440716) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 6125012669280108625942) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008776339) (lf 900825483422728203) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405495) (lf 13422362668) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967005339) (lf 136355146301546) (lf 14967005339) (lf 14967005339)) (node (lf 1157561459784024256) (lf 7305703377987562766374) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 918820090991181852) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 136351656640566) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365639) (lf 7231844327605877866504) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385055) (lf 3424613) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 8486511165991677591580) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 8634085138372831739968) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 7010456379322219577356) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408773) (lf 10470088732) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 15301640232) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 9150666036628746534988) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736280076) (lf 1080973870792310856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047604256) (lf 14227767340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810645) (lf 891789699885613068) (lf 1810645) (lf 1810645)) (node (lf 3383707) (lf 828759099868315690) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122437) (lf 3473729) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 8486322014807327686684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 8486421110491804434490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 7231889363602151653384) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688745) (lf 112155286667304) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989323) (lf 7896125307828606435400) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 882806691430170636) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429905047) (lf 109960223064108) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1116992771199516716) (lf 16711688377) (lf 16711688377)) (node (lf 14967038103) (lf 128657088397396) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 7305658335394219212826) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 1080980467862077524) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1080990361923141676) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 909823890007081008) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 7305793455477668479024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 123157785346106) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803301) (lf 8191210127429340741640) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 792721505079361672) (lf 3539321) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080969475564880016) (lf 12482723880) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7583932489) (lf 8855464086054305038408) (lf 7583932489) (lf 7583932489)) (node (lf 8855513644349823500462) (lf 7010483405318030360596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416458889) (lf 1008906381149601846) (lf 12416458889) (lf 12416458889)) (node (lf 102816283967642) (lf 954868679756480556) (lf 102816283967642) (lf 102816283967642)) (node (lf 2040023) (lf 128657893703776) (lf 2040023) (lf 2040023)) (node (lf 1007709) (lf 7453232291282698944544) (lf 1007709) (lf 1007709))) (node (node (lf 14966579351) (lf 1080989263955099748) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 1071965575314260038) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 864776894657396764) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345246266892386) (lf 1044917586049024008) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 112710479126669) (lf 3162463) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532859376786292748) (lf 8633995046589074866204) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167996997) (lf 112163071557696) (lf 5167996997) (lf 5167996997)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190509587) (lf 131950455947275) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 1080980466318344232) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 8634085144969901506636) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011597586608) (lf 6493974572352735019030) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 837756402579759250) (lf 1008911876090232843) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691372703) (lf 1026932871938015276) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060556353690) (lf 909801899371872264) (lf 122060556353690) (lf 122060556353690)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 1876131) (lf 1026906483658686492) (lf 1876131) (lf 1876131)) (node (lf 98530627489893313900199942) (lf 7896071256936496496698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 1044923083607244808) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8634103132980131954716) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 8634103152771341254720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 7010483400919983849484) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295474325) (lf 109960223064104) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 15704342568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 8486511196778003169364) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 127555698081814) (lf 991349) (lf 991349))) (node (node (lf 88521223397517) (lf 963882479503720524) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 14362001452) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 792714906532446228) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 127555698245674) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3457347) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 7084387479601361141788) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 128649974349864) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 112163608428616) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666798638) (lf 1071957875780075532) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805764245) (lf 117656804573228) (lf 10805764245) (lf 10805764245)) (node (lf 94905178124558541550665770) (lf 918836583665713196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 118211661586583) (lf 8634085150467459645526) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 828759098794573850) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596059) (lf 1026938371845161046) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 15704342572) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926440472734) (lf 5682227753418909384712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195157) (lf 882809992917844030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605864921497911300) (lf 3539277) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 8633941003393546321948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 126456320278586) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 8191237149027105013768) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1116998268757737512) (lf 3691405347) (lf 3691405347)) (node (lf 7583899665) (lf 9150620998433449492552) (lf 7583899665) (lf 7583899665)) (node (lf 1974385) (lf 7305658332095684329492) (lf 1974385) (lf 1974385))) (node (node (lf 828750302433935496) (lf 1080963975187660854) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362575917) (lf 1035933474257109036) (lf 4362575917) (lf 4362575917)) (node (lf 1745097) (lf 126459138850916) (lf 1745097) (lf 1745097)) (node (lf 761917) (lf 828759099197227040) (lf 761917) (lf 761917))) (node (node (lf 53330676293661) (lf 1080990363466727526) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8486367065097252634678) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 828743704423596040) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 1071978769453793374) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 1053928081825529884) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8412724203990356328502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241507) (lf 6493947543058389352456) (lf 15638241507) (lf 15638241507))) (node (node (lf 112159850864772) (lf 3318163) (lf 112159850864772) (lf 112159850864772)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 8486457142587358347328) (lf 5167947789) (lf 5167947789)) (node (lf 1062978719843958954) (lf 7305577262904345001996) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1243039678052057092) (lf 963856091224653852) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 1026943867054456872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 8855464088253328293964) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 828753600967917590) (lf 1007715) (lf 1007715))) (node (node (lf 51129505521691) (lf 12885426187) (lf 51129505521691) (lf 51129505521691)) (node (lf 864796144299262110) (lf 1117004865827602476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810525) (lf 675616918174089228) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 1044939578295173158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 1116978477548273692) (lf 30239321546787) (lf 30239321546787)) (node (lf 113812943986883) (lf 8633941019886220738618) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 828753600028393480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 9150638988642703196188) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 8634112159970596012096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 7305658327697637818380) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256777031044682629126) (lf 123154362794024) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 864791188308672556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 123159530176596) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 1044942875756363798) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 1053954470104891403) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695665) (lf 1080987063388209196) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 101166210785318) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 882806693846089776) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 8412553052910864777244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 8855392020763685584954) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 855785093397463048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 270353) (lf 3506547) (lf 270353) (lf 270353)) (node (lf 91882494582086001678942224) (lf 1026920777309929512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14966972615) (lf 116561655005256) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 1044943974596919308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416458903) (lf 131948911886347) (lf 12416458903) (lf 12416458903)) (node (lf 94905178124557991190806554) (lf 1026922976333217836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 126458199326806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161204) (lf 127555698114586) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 7084387493895012302902) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348640) (lf 828739306377019400) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900799099506311300) (lf 3260753) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128654538793122) (lf 7527172387765978988572) (lf 128654538793122) (lf 128654538793122)) (node (lf 12175328513094859710474) (lf 7527172407557188288576) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1117024664621449416) (lf 8191246156226359771144) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 1035937872303685672) (lf 1466515) (lf 1466515)) (node (lf 12396716473472877428752) (lf 9150666034429723279432) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 132507192107241) (lf 891813891221798932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10404224882845128286218) (lf 12214255627) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356244535) (lf 12885426220) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040009) (lf 9150666049822886068324) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 891813892027105312) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972919820304) (lf 1080992562489983082) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 1044943978355015748) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 819740897712635932) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 125356540198966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1044919785072312328) (lf 15638241477) (lf 15638241477))) (node (node (lf 385041) (lf 3490145) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 8855392004271011168284) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 8265105220901695832128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 8781316788803793485836) (lf 7315742821) (lf 7315742821))) (node (node (lf 10537312403) (lf 1026906486007955484) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 126457528238156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 828759098526138390) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521685) (lf 963880280480464968) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 1035944469373550636) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 792710508485935116) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7453376409769309945894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 7822239228152575868956) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 7822320309438543102010) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695903) (lf 3244399) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 100059182366760) (lf 16040583343) (lf 16040583343)) (node (lf 647239) (lf 128655746220096) (lf 647239) (lf 647239)) (node (lf 1080994218402152652) (lf 7305676342096147333132) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671546515) (lf 1105960) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 963870381587218476) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 8634112170965712289876) (lf 14967038163) (lf 14967038163)) (node (lf 7986798647) (lf 828750302701420570) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489035404) (lf 1008922873824018516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119024) (lf 1080989262411497516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913153249393488019486) (lf 101166881923120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326221) (lf 127555698294832) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012103) (lf 8412724206189379584058) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659657) (lf 127555697967112) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 918836583665713192) (lf 132504104607889) (lf 132504104607889)) (node (lf 5302231113) (lf 8412724213885960978504) (lf 5302231113) (lf 5302231113)) (node (lf 131407411994831) (lf 828747003763834900) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1515671) (lf 900819990092513334) (lf 1515671) (lf 1515671)) (node (lf 102816351084699) (lf 1116994970222805036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1761493) (lf 125359358771296) (lf 1761493) (lf 1761493)) (node (lf 1153058410315186360) (lf 1044943975536443418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671579287) (lf 1080987064931844192) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 8412553067204515938358) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 8190984947447971807240) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293463) (lf 127556503666756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 614411) (lf 3391829) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 8633977032190565351452) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980291) (lf 9150485886046581620800) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133265261609002) (lf 8781559980984648679432) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161191059) (lf 9060024331) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 13422362664) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 8412670172889455689804) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363505) (lf 7305793440084505690132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671595675) (lf 1116994971229945914) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211743) (lf 1026930672914726956) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832787659) (lf 131956831289446) (lf 14832787659) (lf 14832787659)) (node (lf 17249018049) (lf 8191246169420499304480) (lf 17249018049) (lf 17249018049))) (node (node (lf 123705863954589) (lf 15704342539) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 8412634131997808754742) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 5903633718300100444168) (lf 15772475619) (lf 15772475619)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 16643981323) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342661) (lf 8265096208204882935862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 8265060165114212745244) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246211) (lf 8633995066380284166208) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 116557292929035) (lf 14161240211) (lf 14161240211)) (node (lf 12349489300) (lf 1117004865827602472) (lf 12349489300) (lf 12349489300)) (node (lf 14295916739) (lf 8412679180088710447180) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 828747003898052630) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579283) (lf 918839882200645639) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405487) (lf 954875276826345516) (lf 106115691405487) (lf 106115691405487)) (node (lf 14966939803) (lf 136355548954736) (lf 14966939803) (lf 14966939803)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 954848888547016732) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7305631303900850290696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 8634085118581622439964) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 8855446067257749012544) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 7305604284502109274124) (lf 7584194605) (lf 7584194605))) (node (node (lf 1745045) (lf 10469212171) (lf 1745045) (lf 1745045)) (node (lf 135802505322663) (lf 15435874344) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 131955086458956) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 882806692101259286) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663780156267462668) (lf 1117002667811340360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913386528) (lf 1008923970718318636) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810637) (lf 891789700288266252) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 7305703380186586021930) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 8855256896282189807644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8633995063081749282874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 7305676339897124077576) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 3441009) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 116553870049320) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 8265060189303468556360) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 891813890684928012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118208171532435) (lf 112155286667271) (lf 118208171532435) (lf 118208171532435)) (node (lf 2039993) (lf 12214255660) (lf 2039993) (lf 2039993)) (node (lf 16577650887) (lf 9150666041026793046100) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 828755800259641370) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 15435874348) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 127555160989744) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 1044942877501194288) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8265006121918684200988) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 8634103149472806371386) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1044939576281907208) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 954868679756480552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7584096333) (lf 9150611991234194735176) (lf 7584096333) (lf 7584096333)) (node (lf 1080995317913600174) (lf 7305631310497920057364) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1319049) (lf 1008906378532012043) (lf 1319049) (lf 1319049)) (node (lf 4362575931) (lf 963875879145439276) (lf 4362575931) (lf 4362575931)) (node (lf 15101239497) (lf 9150666047623862812768) (lf 15101239497) (lf 15101239497)) (node (lf 1007677) (lf 8191102054232423186464) (lf 1007677) (lf 1007677))) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 7896071254737473241142) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 127556906319946) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 900805692213231644) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603345245797105732) (lf 8781325793804024987656) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 112710479093893) (lf 3211615) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 8855355975473992138780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996941) (lf 7896161332227578953792) (lf 5167996941) (lf 5167996941)) (node (lf 1071986469458690250) (lf 828743704692031500) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46731190509573) (lf 136348502523915) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 1117009263874179112) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 828750302432985110) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1035933476472012864) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 1035940071326973996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060556288154) (lf 909801899774525448) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 1876101) (lf 1035913683047645212) (lf 1876101) (lf 1876101)) (node (lf 98531217785703672605851654) (lf 8265006138411358617658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 8781370829800298774536) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 125354795368476) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 8855464081656258527296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016382146554406048989228) (lf 7305631306099873546252) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832446984211) (lf 112159246352424) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 16107044904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 8634085149367948017748) (lf 47834326425623) (lf 47834326425623)) (node (lf 958565) (lf 1071957876451164182) (lf 958565) (lf 958565))) (node (node (lf 86322065875085) (lf 1008918475777507404) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 1026943867054456876) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 792716006044074006) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 1071957877793341482) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 7379535384781250838556) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 8265096210403906191418) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 7453277314084833198088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 35737416572945) (lf 131948911886376) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893198023) (lf 8412670170690432434248) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 7305766414088694906892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10134659209) (lf 126452897726508) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 954865381221548076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068487) (lf 9150593984532266614870) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 7305703371390492999706) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 1035945571099918422) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 1117024657037197356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 891817192172601406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129205167055019) (lf 8855301932278463594524) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829174300739) (lf 128655343566906) (lf 58829174300739) (lf 58829174300739)) (node (lf 1080992019110461640) (lf 1044942874816839688) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 12885426216) (lf 1499315) (lf 1499315)) (node (lf 7584096273) (lf 126457259802696) (lf 7584096273) (lf 7584096273)) (node (lf 7584210993) (lf 1044926382947483668) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269787) (lf 1080963973643681803) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1053947873035026476) (lf 4362575901) (lf 4362575901)) (node (lf 2040021) (lf 8855491123045232099428) (lf 2040021) (lf 2040021)) (node (lf 14020074998952721350716) (lf 7305703374689027883040) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53330676293649) (lf 1117019160485757030) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 105565330604086) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 7010429355525432049672) (lf 6913024067) (lf 6913024067)) (node (lf 3522845) (lf 130857454469230) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1080949679992406044) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8486511180285328752694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 828747002958528520) (lf 15369789637) (lf 15369789637))) (node (node (lf 112160656195725) (lf 3342687) (lf 112160656195725) (lf 112160656195725)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 7315496973) (lf 8634031095177303195712) (lf 7315496973) (lf 7315496973)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10537312403) (lf 1008892084880637959) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 1035951066443415592) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995625029) (lf 9150611993433217990732) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 7231871356900223533078) (lf 1007699) (lf 1007699))) (node (node (lf 15944730714125) (lf 918844284206678088) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 13690830892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 693631316683603980) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 56627600613411) (lf 10469343260) (lf 56627600613411) (lf 56627600613411)) (node (lf 127007083520195) (lf 8855301948771138011194) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 7010510420318724866056) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3195245) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 128653330300956) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 126456722931776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777044238822162438) (lf 125351036780555) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 900819985864507436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 8634103163766457532500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 8191246163922941165590) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 1080976068271767563) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 1117015860944044076) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 101166210834470) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 891813893100847152) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 8633913981795782049820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 9150539925943575281722) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 882806691161735176) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 91882494649641645491191824) (lf 1116992771199516712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040714439) (lf 8412679177889687191624) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 6124994653782087483412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1319063) (lf 136348502523948) (lf 1319063) (lf 1319063)) (node (lf 105015911276715) (lf 1035930175722176556) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101255893) (lf 8855491115348650704982) (lf 15101255893) (lf 15101255893)) (node (lf 25233924212) (lf 1071957876719599642) (lf 25233924212) (lf 25233924212))) (node (node (lf 10805829783) (lf 14362001419) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 7379535399074901999670) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 7231754255613330292744) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106507) (lf 3293521) (lf 106507) (lf 106507)) (node (lf 128655344124075) (lf 7822320292945868685340) (lf 128655344124075) (lf 128655344124075)) (node (lf 12175328513094792527882) (lf 7822320312737077985344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1044943974328483848) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1053952271081603112) (lf 12550856883) (lf 12550856883)) (node (lf 12396716473472877395984) (lf 131954818023496) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 132507192107185) (lf 127555698065428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404224882845061103626) (lf 954865384644313146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 918844280247222316) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117015867253227720) (lf 131956697071716) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17181802716) (lf 127555698163744) (lf 17181802716) (lf 17181802716))) (node (node (lf 10625756967207516225552) (lf 1080992560946429963) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681115941660810297348) (lf 7822338321638029361206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772459235) (lf 8191020976244990836744) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 8191264204709729747014) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 837755296490553372) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167501956) (lf 126456051843126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676933) (lf 6125039683181291503624) (lf 15906676933) (lf 15906676933))) (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 117660629778496) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 828744804203675660) (lf 7315742797) (lf 7315742797))) (node (node (lf 1286293) (lf 1080949679992307723) (lf 1286293) (lf 1286293)) (node (lf 135802102669463) (lf 15033172008) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 8855491109851092566092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 7231916392896497319958) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 1008916276754251848) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221944865) (lf 1053958868151468076) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820701) (lf 101164466003980) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 7896026204447548293148) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 8412616119798322495546) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 8191102041038283653128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 102258474057768) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 131954281152576) (lf 778319) (lf 778319)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 327691) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1008906378532012076) (lf 12953526455) (lf 12953526455)) (node (lf 14430134471) (lf 126458065109076) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 7010483408616565243930) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1026937272333533268) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 1117018059967332396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1576312652513787934) (lf 855780694075883568) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (node (lf 162730942472230) (lf 7379562406379015110684) (lf 162730942472230) (lf 162730942472230)) (node (lf 13490512009) (lf 8634085135074296856634) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803303) (lf 1071957875511640072) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 105564995960976) (lf 954865381221548072) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510207049) (lf 9150593976835685220424) (lf 6510207049) (lf 6510207049)) (node (lf 131407411994799) (lf 7010456383720266088468) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1319061) (lf 918834384642424843) (lf 1319061) (lf 1319061)) (node (lf 104466155454634) (lf 12482723884) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101255881) (lf 126458870415456) (lf 15101255881) (lf 15101255881)) (node (lf 1007723) (lf 6494001599448057430048) (lf 1007723) (lf 1007723))) (node (node (lf 12819095707) (lf 1080987063388209163) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 102266795671606) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 1044912088490803208) (lf 15101304993) (lf 15101304993)) (node (lf 3326231) (lf 909835988728627270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8855337961075482624028) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 109964048269376) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288167125515646877738) (lf 1044957168468213768) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403111059) (lf 100064618266635) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 954875276826345512) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 8634031101774372962380) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 8191246162823429537812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 1053952271081603116) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832787611) (lf 136354877866086) (lf 14832787611) (lf 14832787611)) (node (lf 17248952545) (lf 828755801064947750) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329823) (lf 1117024658043895920) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 8486421108292781178934) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 85764860084252) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377215173) (lf 8634031089679745056822) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 7453160220494521352200) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 86321394720901) (lf 3408215) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068316686594672508940) (lf 8412634117704157593628) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1053955576194228418) (lf 8855355995265201438784) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 117656804573195) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 13690830888) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 7305604289999667413014) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12550660251) (lf 954868683179196480) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 963882476215304236) (lf 106115691405471) (lf 106115691405471)) (node (lf 14161633435) (lf 891787500862357512) (lf 14161633435) (lf 14161633435)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 963856087935975452) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 7527136375461634375738) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 7453205256490795139080) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 8855446047466539712540) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 6125039685380314759180) (lf 7315693645) (lf 7315693645))) (node (node (lf 10537312389) (lf 9060057128) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1080992560946429992) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295802005) (lf 136353133035596) (lf 14295802005) (lf 14295802005)) (node (lf 1728691) (lf 891813891356016662) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736230924) (lf 13422878792) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115691389105) (lf 1053959967663112236) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810589) (lf 127552745070604) (lf 1810589) (lf 1810589)) (node (lf 3211529) (lf 882806693443436586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 9150404801462079504412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489772093574) (lf 8855355991966666555450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 828759097586614280) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3457393) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 123151745122344) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 8633995070778330677320) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143666995246) (lf 909828289194442764) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 112155286667275) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 864793387331960876) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 131955623329876) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 1044928582373425178) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1080992560946429996) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 1071953476190060592) (lf 14967038159) (lf 14967038159)) (node (lf 3326223) (lf 8191246178216592326704) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8412580074508629049372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012041) (lf 125356808634426) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 131954281685136) (lf 1008911876090232872) (lf 131954281685136) (lf 131954281685136)) (node (lf 7584096329) (lf 125357748158536) (lf 7584096329) (lf 7584096329)) (node (lf 1080995317645164718) (lf 6494001592850987663380) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1515681) (lf 1026920777309929483) (lf 1515681) (lf 1515681)) (node (lf 4094124077) (lf 1008911876090232876) (lf 4094124077) (lf 4094124077)) (node (lf 16711950549) (lf 131956428636256) (lf 16711950549) (lf 16711950549)) (node (lf 893021) (lf 1044926383752790048) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 15301640203) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 8265006136212335362102) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 6124985639985762959368) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 1071967774337515594) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 918820090991149084) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603345246266892356) (lf 5903651732698609958920) (lf 1603345246266892356) (lf 1603345246266892356))) (node (node (lf 85771571798148) (lf 3244383) (lf 85771571798148) (lf 85771571798148)) (node (lf 11068532865973856059404) (lf 9150503880653881835548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710733) (lf 8265096213702441074752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458690218) (lf 7010429357724455305228) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1243008891726479364) (lf 900805696441352220) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437512784544503578662) (lf 14227767336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 7305631311597431685142) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327662) (lf 1053954470104891436) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 120960373571738) (lf 666609718516678668) (lf 120960373571738) (lf 120960373571738)) (node (lf 3252619) (lf 127555698212902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 15302148228) (lf 1053928081825562652) (lf 15302148228) (lf 15302148228)) (node (lf 98531217821735768226848774) (lf 8412580091001303466042) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 6272640657369000624136) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 9150611986836148224064) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 828753600296828940) (lf 16175177963) (lf 16175177963))) (node (node (lf 47832447049751) (lf 116557292929064) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 16643981352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 7305766419586253045782) (lf 958549) (lf 958549))) (node (node (lf 88521223348365) (lf 1026932874287022156) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1035951066443415596) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832804045) (lf 747685507328426016) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 1044946175633473578) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 7822257242551085383708) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 8412670162993851039802) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 8191147077034557440008) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 139273) (lf 3424627) (lf 139273) (lf 139273)) (node (lf 62126769446953) (lf 136347495268392) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972619) (lf 8634031099575349706824) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7305793435686459179020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416376981) (lf 128649974349835) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 963872580610506796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 8634103164865969160278) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 855785094605422618) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596055) (lf 1080981567373705302) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 16107044908) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 6124949611188743929864) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 999903583229689918) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083120300038) (lf 3211601) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129205167022243) (lf 9150449837458353291292) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175202411205714526218) (lf 131953878499386) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1117020816129425608) (lf 8781532959386884407304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 918844280247222312) (lf 1532083) (lf 1532083)) (node (lf 12396644405983100600336) (lf 8855491107652069310536) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584194609) (lf 828759098391920660) (lf 7584194609) (lf 7584194609))) (node (node (lf 85231410240267290920763402) (lf 12214255623) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 1080969471201902636) (lf 4094009373) (lf 4094009373)) (node (lf 1843401) (lf 9150639028225121796196) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 8191147090228696973344) (lf 2105581) (lf 2105581))) (node (node (lf 10625612834976808796176) (lf 15436144742) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 8412616117599299239990) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 7231790284410349322248) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 1044943977952362558) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 1116978477548240924) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 8855446061760190873654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 7231817306008113594376) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112160656171140) (lf 3408225) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 51132458639373) (lf 8855392024062220468288) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 8191020978444014092300) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 1008892087498440732) (lf 1220755) (lf 1220755)) (node (lf 135802505339063) (lf 1053965465221333032) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 125358016593996) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 954873081225707592) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 1008922871206674476) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321741) (lf 720652914447876108) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 7453367402570055188518) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 7084369465202851627036) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 7231871349203642138632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 131951865233436) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8855491103254022799424) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1044926382410612748) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044239291965446) (lf 131950455947304) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 918834384642424876) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 9150611997831264501844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 1044943975268007958) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 13691314252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 15033172012) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690001999) (lf 127554489901094) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 909828291610361904) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3260743) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 116560715481146) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404901) (lf 891813890416492552) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 12214255656) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040845519) (lf 8634040106774604464200) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 6493929535256949604372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416376969) (lf 360455) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 1053944574500093996) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430150857) (lf 136353804124246) (lf 14430150857) (lf 14430150857)) (node (lf 16712130793) (lf 7305793443383040573466) (lf 16712130793) (lf 16712130793))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 7822257256844736544822) (lf 13624729795) (lf 13624729795)) (node (lf 17248821471) (lf 7305541231908302716936) (lf 17248821471) (lf 17248821471)) (node (lf 3227927) (lf 909834889216999492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 128655344099490) (lf 8265042150715703230492) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893214411) (lf 8412616123096857378880) (lf 13893214411) (lf 13893214411)) (node (lf 59930565173291) (lf 8191264170624869285896) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1080973869248479272) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 136352864600136) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 1071957876316946452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87421711769747) (lf 963872583899070522) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 954873077803057196) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967087307) (lf 136354743648356) (lf 14967087307) (lf 14967087307)) (node (lf 17249018097) (lf 7305766425083811184672) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829789) (lf 15704342535) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342723) (lf 7896125297933001785398) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1044916486537379848) (lf 15369789635) (lf 15369789635)) (node (lf 3326241) (lf 1044957172628963398) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 864776894657429532) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 128655075131446) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 6493974564656153624584) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 253963) (lf 3375461) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 116558702215196) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 8412724209487914467392) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 7305586270103599759372) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295474325) (lf 1116978478555529244) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841255) (lf 1053967664244621352) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 9150639015030982262860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 1026930675263766600) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047702576) (lf 1080980466318344236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241755165) (lf 855760903269236748) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1044943976341749798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 8264961085922410414108) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023109831) (lf 109963645616186) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 1044926382142177288) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354318982) (lf 3309935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941189365801) (lf 105557411594280) (lf 26941189365801) (lf 26941189365801)) (node (lf 909391) (lf 136352327729216) (lf 909391) (lf 909391)) (node (lf 62129856929895) (lf 7305703363693911605260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642899) (lf 100059182366727) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 1026920777309929516) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038151) (lf 8855491114249139077204) (lf 14967038151) (lf 14967038151)) (node (lf 16712130791) (lf 7305631313796454940698) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 1035944471588290644) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 15301640236) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12913153249393488019486) (lf 855780694478536752) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 7305766433879904206896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 162730472685576) (lf 7527136358968959959068) (lf 162730472685576) (lf 162730472685576)) (node (lf 128106595147913) (lf 8855446063959214129210) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7231979435594699227144) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456905) (lf 3473785) (lf 11879456905) (lf 11879456905)) (node (lf 131954281685166) (lf 1053944574500093992) (lf 131954281685166) (lf 131954281685166)) (node (lf 7584096335) (lf 123158724870216) (lf 7584096335) (lf 7584096335)) (node (lf 1080995317913796814) (lf 6125039689778361270292) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220745) (lf 954863185621057590) (lf 1220745) (lf 1220745)) (node (lf 104466155454618) (lf 900825483422728236) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843415) (lf 8855491120846208843872) (lf 1843415) (lf 1843415)) (node (lf 1007675) (lf 828753601639006240) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 7379562420672666271798) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 8781280757807751200776) (lf 17248821409) (lf 17248821409)) (node (lf 3162395) (lf 999907981276201030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 9150485866255372320796) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 109412288176132714901618730) (lf 8781650052977196253192) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 12013723795) (lf 105562176487435) (lf 12013723795) (lf 12013723795)) (node (lf 1515699) (lf 1008918473160097832) (lf 1515699) (lf 1515699)) (node (lf 5839151123) (lf 8855392030659290234956) (lf 5839151123) (lf 5839151123)) (node (lf 141303419314353) (lf 1044943975133790228) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537361555) (lf 12482723851) (lf 10537361555) (lf 10537361555)) (node (lf 96111964126363120197550110) (lf 1080973869248479276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832722075) (lf 9150666053121420951658) (lf 14832722075) (lf 14832722075)) (node (lf 17248952513) (lf 1044928583178731558) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813393) (lf 16107233392) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 8855355989767643299894) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p36341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c41a51718b9614242c74839912620e28b7c7710775218e41d8862a2db1ec43efc8e50fbd45ae0738130a2d3075405f5167843208ba8b2c2b50dd1458e02e804300e502a606a84bd01511f0e3e180a882af055c19a5161a19a02128afc0df017d457608787cf917a1f3a8adc45122b31bb42785157873607ba8aac07921b9454e42887a48f33015403d879922654546424884707491efe054885f0f7d43e687c81f4a2530f2489450bfa17e02a284bc29d212d453e429885f91ce217a8a6c2a9017d452e02a80a90f7a23943d2806b000e42628a4c04b0121451e02a9146a18302a48608132a28f01a4004842aa28b018415580bea287114c277513b839201dc89d512d80aa44b28a0c5cd09e944fe1cd8a5ca27b0c2c853513b81de0c2c86e5139843609da89bc035010944ce25c8055079244ca89ac0552267114421647c18f8202a2898c86d09e144be15a82788f831f043d4806aa25b002403447c78f8e02a2895c055026544a633c8474a24f0dcc0f750238b9e408a892c7a910e1448e16482cb15d944863de80a8a133426412148cd825614a2400c8ed119a1c6a3dcc7b91001447e3d48820a23b1f94037511b8196096c14b90a6a2330ce4197511787360b5a88ac5cf09e9431e1cc82e4a14f015486388931002090400a8007214d431e02a87ad0fb6431a85fd0bf048d20de45e8836a2271f5c3f150b3803602a485987889027224c4095111855e1ba2427c8d5109d216e41d885aa21f0e9c37c82e4a19b4334054510d8f7e02a2811c0a909ea408c3de510b855e1c02884c03700aa032c0c78069220f1f2c0875105a1e60e92881c0550186020403491018f521ed2847c061211d099e03c8266a1ff097487ec80711bd43ee1b582c7074920b6476882ca1f31f5c3f950f790ee20ec3dd47b991261ee287ac0db05b9435606d90d4a1e7236c42047958f2a21da878c221056209e23a8c75121df1db446c88ed11d5201e4648806a1db05542a9414f829e43ae0a583bc8f3f1e7c440508f8556423a874d04d0ba5439e167839e91b7237446d47c58f8a02a243dc8ed10f520ae08e83048f470e7c3d1882aa1cb07741cb50bb8782036485d47cb8f96239c3d347f981ae1fe2871c0ad2125202e472880aa1c3085431282488ffb23543fe50df8fe61ea646a87a8a1af016412d90d6a1bb015c05490c10271436e47b882aa1b302ec1cb50d7806e019a3d9c8e70f65405e38d876d202e232a86ac049011d434e3fd880d91ce203285fd0bf0ff9434610483c0a193016486450cf837e06440548083219b1ef447287b0a17b012c04947f98082023a3ccc85b0f2b02a43cc87c68f0f1fe440087870f2a1e9442c90bca1971f0405450bda17a01aa42ac8d510a9432610a8242a18f019c002813085ab0b5405450c5856e018418a908ea187430405447938f2602a23ebc8d50fad43063eb90bf91aa1f023c9c7930f850b563e282d510471e5441150bd801210b285dc1af21251f4e47287d2a157015c855509580ce1f9605490950f491f6645e87e48f271e4c3ec8130a147428c3fc50b9838e04c285bc8e50ff11f8647387e0a16b086c13c485191ca2142859c8e70f7d42c61d58392a15f1fbc0f850ad815a0b72855c0ef0f1702a43df878b0fc205c2854c7d9117a1ffa853c13100ce42963e990a391ca1e92850c10f213f1fc484ec8e70f95426e3ca8800916323b44585099900202a43ca87c48f1f1ed43c787cd021d425e10a8240a12b23943de5093808e023a848c061056e423e10c8250918f0cec3ad479d80c20adc10c825287231e74463438f872202e41c7482981760e4a3d0c7a11051423611182250e511e7e3cf88e0a117050c1985089811612d2843c7330e9d42160ff81baa0cf419c415479b91b61e6c420839ea1071ce42138534a1030bb4182507583ca41d41c9483da05e00c23d1c7a3107922662e9872f09f2226443e851aa0ff0b3c5dd507d84360124117507b823a41ca83cc3a1062241de41e882591ee209283ac0bd0b9541ce1779071868a0c12837c11f036941ae1a0906aa0db0bbc835c125060941a62d28774919f233c38d487d91ba21f2833c8f711ad419607082dca0c721e4442c8f7110941861af836105f609ca82fc2db05b202fa82ec6f30ee9416e2d9808b040e06da82cc229056a09ca82bc2b304e141563b688ef0f36228c3055053856209ca828c6b3209f169423f84aaa09b236c46e8898a0971cbc27c8518a093007c0168414a08f0d7c1b190458436410e1598272a0831de43be867290672394419503f80c6110c3a28440a07b215c81dc8bd0fb140e622190378c5a18dc3945035816e00c2819c72d0c1e40c63b688a311ba23ba817c21d043e1ca2816c063099a1102815c4d7017d40a62d584b0911723944455027815602cc108502580ba037c039502391ca21b2810c2af0dcd407e285850d203540763b6839f11d623b441f501b845a08ac01850198b661dd280bc8f711d1405615a8274a027088413850118e561d44305900f91b2228647688a0a01b0a24805c76d1032232447850098b561dd2803c7230e3e194432582b904a11d4e39587370ea540161b6836f16dd400e536836b14614006282850700610d2e3af82e906e60d941a54fff84420ac412c4ffd85961a941444ffb847609723a7c72b0e9d3fe627184e71a19) (ReplayFast.packedGroup 6 0x490e3a4832ea4831c8c30f805107a6105291fc74902860cba91ec5f50d1948ee2d2847f0b1148e62d381810b1548de470874ea46b21f428d523385660e4a918c77f0ee904a60948528a45f17e42fb8030a43b166490e522d8a061622915d0f30741081e10381fb017d48a646d8752a44f0b2c146486b90d62074147522582c206d2911c76d0e1a1d3a910c2ef06b9487e10d8272a42f01ec03c9216a43b01dc03a921b86da48660f581a2a42f179c33e52158f021dd2872c2b306b24392909c05910b2215484d90cb0022090a908c0d9017d483e2d2858ea41b0f3c22a84409097189c456884aa35f07bc8d78080a2a710b48a9806aa41700ec02b80c5240e2374904c7d30f61481e0cb808086ff0a641cd837ea40b17ec34652038b5a06ea900c039089e10b48ffd15300d147f60208090a3f7171c2848588a3f3076c07e818a917b040c177818a8bdb0734185813089f7096c14e821500aa01e401b917501ce1e943d38785216e202c84e9097219209a4135873b06120c2c2f6827b069a044c41784fb117947de30d8461082d47d628485a10b8216228f9c22f05e20c128f8c0c9007a124c04251a78d62469a8f7c18b020a16228f6c04308ce01ca8f5c1e50b9545e630191789feb12f425d8ff4a3d318f43218728a3cf16c43ba51e58b66024a8f1c3db07b21ca2851d0a304854786867841487670ecc3ba51df855a03848eec3ab05b9476e170877f077947661a383969fcf12fc25d8fe71fba18cc8ebc4570885475625e889ca3a7017c0f080bea3a300d4229849300d2473e8808082a39b1bfc3ba51cb8d661a4a83bd077073d42be3e990aea39317d430f51c7855e1be4170516980be45a28e2c2a12195470e35b8774a3830e4c1ca82f506c546fe1c380bea37b1adc80c51bb83ca40aa8dcc3c5085546de36980bea36b03d40a451b380a210528d8c1f1010646be3d987f0a35b433c20c51ab8b361db28d4c4d7230d0f361e6884aa0570aec81551a78bea1a4a8d2c7cd0f69468e3578692a3434494277519f8dd619b28cec4930105466e22b8440a3330bfc3945197826642a41244791a0761e428cac0af015a0e4a8c9c337072d46461e78414a31f00bc20b518da05e08ba8c5c52f0271462644e90aea2632274898518785761b9a850d0a103e1444e099911302e1461644986caa2d70f3c22451618a963ff28adc52b0c4211228a1c7a900d544ee26a83cf088544de1e2842ca26b1a8445b512b879e115c20c512990da13ba890c6b30ee9446e8188608a22f186c20c471b91121c6a88ac0ef037e1ed43d887b70fae1f7c3fa813102de07bc183834707320e32884c7a900dd440e1e78418a1c31db442383a0a19f0f541e98728a17f072c44e433385760e52195c32b0e420cca054c0d5015142ae0e590aaa13301d48b0503980b24262802c059217d400e06290ce9ffb018c81c48f781aa456a3ccc4c10f311e1e02d878691eb033c8a148f3897a4452478c299222d23be03d912891db0a8c89d48eb80b64382473c0e92211239603a910291bb07048b548d5838244aa469c1c12235233e25d9134919301d489b406b80aa01aa033c05500cd01b602a806c80d30154034406f80aa01ba33fc75d0cfd19f63ae867c8cf71d7433d460d8e5a18320b7c07702dd090602c8240810b01d4042426980f209a20b8c07702e105d603b8174885b016c216408180ea0202238c07b08e110ae02d842a8863016c218442f80b610ba0b9c07702e5091602c824484930164124424380b2090a123c059048d04e602b81388267015c099413580ae04d209bc057026d04c602b813088df01ec237447380f611ca041c07501051476397851c8a431cbc290451f8e5e147a28dc72f0a3509ae03c826a88eb01ec23a43538ebe0d4a1a8c75f06a10d3e3af834e869b1d7c1a647558e561d5228cc72f0a3123068029002917f0dac7fe460f8e5a183a304c72d0c11182e396860a917b2374467480591ba2012451c8dd114522de47688d2902b23b440a47e991da1fa23c6c8d50f191f3646a87cc913b2394890478591ca1e1242ec8e5116d2126472885c908f21244234831909220c240ec8491039202642488088fdb21243f6489b913a226a444c89d1111220644e888090d3227443447eb913a1faa1e6c8c9079922b646488ac90cf232443348a5919222923cbc8f70f2d22be47b88ae915723dc455483b9076230244ac83b112921de41d88769127224c45f4891917a22423fac8bd0fe91ab647386ac8f13239c3c4484d91ce21323b6c8f50ed923a6479876c91a723ac3b648d191d21db2465c8f10ed922d6477876c8e37234c38d484b91a21c6a3cbc8cb0e351ab645a86ac879b212c1e6401b8f2e006a3c8c79100351e363c6801a8f131e2400d47858f0a006a8c1c34903920a7c1bf509780b2425a8c0c0ef2173015c85c517b837e45ea128c06104a10966030825884ab018412a425380c2094a12bc06104ad110e03184428293017c0a4407380ba01ca222c0630889111e03184468883018c220502d87ae40b2812c04320493ffe0308ffea2ff1fcc0f7517d8d721dd28bdc07701d2063c0b751798c0200c28bbc7830ee9435e01b80cd220e435a40cc8c9103145d606690d6a2e71e0480447bd8c36105a054c0a9097a173c3de88e50fde21b40fa82cb09e511260318448906b)) (q (ReplayFast.packedGroup 6 0x174a4cfc019000e454a4cec5cb1c51266e02f805d1c15265e02e8e2a92b71adc35989f2921f240473e80b70166158c2e549018ae6269a44bc1e702d508fe1a1856d0ef608fc3ad937b1fd1147635a861e87cf00e403483f3109a1e9a11fc573134e14743318659047e04242b1890107ce26ec27389c287cf225c27383e69203114c9c248998d52183a28ec01d004e08ba1f3c9c913b213e484190630a3908fe2b9823f005200741f38def0832196433185631132139c44b89c29133018c4e489d9084e3bca44bc9db13d6273c2ca84f92106418c93b43e7847e017c02e899d132e158c0b585951336079c44c423fa6f200dc02e805f02d608040f38573019e018c0298029003a4e1c11f865d0cb210649c18901133a265c034890f1256268c4cf85950f4e042c35085d326fa225c4ad925104660f9c3c4423fa6f200dc9c3805f0ac615cc067806300a64e247ef8f2908a2039c4808069133626843d284290f0a08fc9be895aa71302dc05985caa70f158c05b80b300c2172c7c65379816e02cc02e856326f14e16031805d089a395a6f7c0631bde11442298efa9bdf018c02e8df1089a37ba9c1c45108a63f524b5c96b0cce24ca9c0c029003a185c20c4ff78d424aa219fc743067e4c8a73ec06300ba3fdc2288e7c8ccf199c331892b09ce24da9bec74306764db29b7c2cf074925ae32c866326de4df4273896b047627aa900c3c524014dbe32c866726dd4dfe88f82d2a6fb258c11d89d8a6f702dc05987410b9527364e68961047624c29bcc5cb1cb1398e02f805d1c120c2c73153778b4e4dd60c081b4a6e716c42d98414a6e3169c3ba536f92b608ec4d0536d80c2017c1768330a6d717cc328536980c6017472b825b1f69451e3d5885708a2451a1bfc1c306fd4d9e8528136a6ab0a5c81c47878f0e090a83cc1c7039241e28b6c0c9039606548ce916d26a94d962d381baa6c713bc8a1d14310e14d864278860a6bf1354221535d8c764baa9adc6db0bf6192a9acc0b1015e1ba29abc0e107561764108535581d206540b853538536031c8655351a11a09429a7c08f2032024a9a6c057039e1f12384c29d04911c16382876f0e114d2e0d69268a693169423b91faa68f071c077818f22254d1606b8072a68748ac3aa534189a21a141ef8486a67f236445086088a03140499ec7490e514ce60a187490ac24ce299dc33921014ce6284858924be154a99bc1d72545145e38b85170c114cd63b981b7036a011c049533388fe12ca98dc5f326354cc643488a6a4af187c0289256a65f0fe42048030a65b1aa41b582c705214cae0258096a6533df47c586791f214c9e11d8f8ea64b1cfc991c77b0eb5428e851806aa6433c6c7c0830b1f614c7e39585990ea14c767d58ec904fa3eea890c5ab0f02448298dc65b0c3d4c66084851aa62f1cfc3ad53158e4e0c12954d2a90ba51e463c888dca627083c1e05311841e0ef2987c8810a314c362cd87509dc31ad43ba4edb9dc23b6c0c88e8ca6171cdc80853098d9a224c3e247ed8eda1fb40d252f98e561d4279ec5e70c153aae3b981b68c5718ac394414f8ee2053a751ceab1d453b8e39b93089d574be477181951d553a8e7518f3ca6130c443a787a18f42238a983d02507814c1644088e10ea5440601a806922022322981c20107794c063cf851aa5ff0e444655235a46a22d297ed2550a314bee395874f11b23b7645088b70e26182a751cedd032e3a8a97cc18f03223a3a97bc2b10442094a97ad0a502614bce15592eaa5e31c3c38b85348453089c1148728a5df1ca41148362a5db01e414a87c4a5d7086412952e989820f2421892e7a29e11d2972c5d90b95475e1e791d6a5c713141e4862508614b8607790c0a5bf121c96ec5a524d54b6e03d84c311394b660ee835903154b5e07092d583ae02fa969c0e125a3076405f52cf89aa111a966c2a92597086c13852c99d9200ec77a52c78d4249e2962c5e720214b0e307900fa01e1d3a960c36b07414afe285854d07b61ca295ec5e70c1126be02891ac932b4af44ca83ed135d4af61f783e9133d4aee246848b1d214ae639592b78ea60dac87752b586d60b2c80e52b38de20e4446f51ffa3fe10aa3e5c10f0f9601a2958c035091a020a957c7d90f6e020a956c1c701de05ba955c2ad05b94aa644d88e8a54f033c25c90c0a54b19e436552a3856602fa950c6b30d1d4a7e07380ef1d054a763c487a6a183015c860529b84fa0854133529980a200c294bc5fd252b1d1c3945293816202bc37252918dda0b5a947c547251b076c07e8148a51714fc944c4d3088d497e266925ea18707048618136a50f07741ac82b307194a161ac9056a5070dc4131835ca5030e4c1ab91c0a4ff15542ae841485cf036c04942df85ce02bc16f527d87060bd41ae527b855a0e5a93cc5e50c1549de27c851aa4eb22ac44f5273868a0ef2938c77b0ee949be2d48774a4db1d0c33187770eb549ae284858aa4d303dc0c552678fd2225a932c2b30729498e3578774a4c3135c373525f87ae110a92ec8a31165496e35a870a883b1ddc3ba44138826008c20e52598096128492bc3d10829495644088e8a4a71de43ba51f588fe47d290bc69b242d494643d88a10c121c5c28c524f87c64142926c5030a51492e3b3876b00ea01e491352498cca187a923c181037149160a187490aa5) (q (ReplayFast.packedGroup 6 0xe9c37c89d69cc705846fe4e5184ca0d2a722c79f0ea937f6031805d1bfa149c6f584511de537f63088dfd00ba017c2288deb1c0205742978e210b9e27842af89d29c831f742dfc8950b7d37f602e80631bfa395a717c7350e9d38b605a80b30f020e5270dc0cd04b60a5c44e90c10f4a00140334e198a5e096c4984e09842a40e26fac29d219137b62d584149bcb1ff412149bd80c2017414b82951c5d18466fa861100ba26f40b08e5893af02d405582e4937b18446f28df513ae112c02e85d50bae11340b085691bda39524cac99513520fac4de49d79bea275c3084df59bca184422580631bea17542eb81610ad237b49c14dfd8896018c2288dcb1fc137e6014801d08321ae420a4df580c611440b08fde9bdb00a400e841922fa10526f2cdfd13c1275e031805d02c2395a308c44b00c600a400e86111bde3bfc3de8dfd0c22018c02e8df11dfe3bcc3ac8ded13be114c6f78df50ab6102c4e48de513ad37d60318eff1bde112c6e54ded8c22018c77f8def1bcf112c6f14de58e6a1d3c46c88d711422214978860c8c231144308493384b624ca6f1c5691b9518464d18dfd00ba37d4704855f121214ac0308de700be37846f5844b016a02cc0298029003a37a46f784bb0ab6059c20c853b0a82379430887290382034c4c690c325c237b41838de306ae0e5a6f4c05d00c2379c05a80ab054a0a8c14b8df91bda443c6f44e0d82ce3792704c05d1bea112c70485d50bae15a46f789a327021dd2704c05d271237d26fec5cd09b927ce42b88552076432c0078132931f179c34d860a92b7247c0f5898e8ccf1bdc82e4653816a02ac37e82e08c9f01dc80146178ca61c7432744dd8896018c02e8029003a185c3338e5727063f8426e8ef30a4e445a26ec66700c6185c02e8e572706114c7ef805f1e4e01847c484dd09c213a4273844b047e02cc084803701ce256c3d287a70fa61ecc84e85ed1f9a27cc7628dfd02d64d5c0d5818d1ea204440e38513026614ac2ba4dfd80be018c793805d021201847c480ab00a600747da82970126023c2508fdd00f622740e3816b03563d424f9c05d00c6395c01b80b3004e020c464818d032e06547b98f51250a4d5c7d4827d1f69256e02e80631cae3f840308f89005200748ba8fb50c36106420b895b0ce614948e646678c2e018c02f86671bfa3cd2333c9f30c2e058405b80b300c6199c2e58efc9c0f186c117466793e6112c11f84e909c2185c3df85750a26059c22980ab00c6007401b80e71bfa3dec7f881c10a4614943338ed11c0e063404884a10b11381e03080631f3a00dc05a81110f9a1f3c3f987ab03de45d41cc90f51f8d199e0cb86669bfb27cc9c449e393c63cfc0ca8eac93c7065c0c78ea492b71a5c35b895b13fa278c2f3933f0ea927ce3df8617003a009c11789f308a6018c7f88ff30a8214ec309919893e7186c73e85410a7618548cc49ed91f622724f4c47f0d19263618582a321851efe30b805d00c639cc3df84dd09d202dc059816102ce37c4712898d0a56172a4c6c05d00c6017c70281c101ce018471c80b50166430414e82a3052e39147308e4b074e0e4c1ac93471c311efe02e806300f601dc73885851c31185e27389ff08a21374270805d0c2e39f472d93890a561efa4a6c029003a1adc35a84168f7f114402e81611bee266c73e87bf02ce265a3dfc1c101ce4d1c0998e1b0faa161442f8e2b1cf1185e226845109ba1384274844b047e02dc059805f00ba014c30b87710efe1bdc37f898d129a1efc2e58e591cd6382472785750a4605840b385891bea38a407381c113d227b473f829b0f2527b605a80b3060e0e5473149e980ba01d448184a11bb51efe27484e109ba114430b877f0dee1bfc225876f131a25343df89e8929b018402f805d00a638cc71e8dfd1c8238c42c2829b1c7601ec1e4846f10c61f1c0e081671c391efe284852b00be01744a685850f7e38348318e06929b02d4059806300be017473f85530c4a1d243a283951cc625a23dfc23f005200742ad84190c22195c34689ed03821efc312894c8f7f01740298e511cf60a5c03d83c90f7e11ba4f6c05d13da189472e81671c5927b64f689bf13e61d52831c3c925c6453c23749e9889a114426e84e1047e017472a89e91cd5263622584dd08a2113430b877109c208fc05b80b300ba420c2e5898d1caa27a62ad9062931b156c6e5494d93d226fc4f6898d129a1d7439785950eaa0dac34f90eea10739ac2c5926b0a4615d230bc44d08a21374270823f00ba185c72a8e6b2106418a466c5b11199420e28185a302c214a2831c05d089a017c2288e03089615d40b381610a56388c6f781c101ce04cc3ea885f268e385c2c28e691c570f2423746178896185c6e54e0b838e4b826e5c029003a445a4f9c8e11136268230bc44b0c2e243e2d18774920324046e681951c1d24060cb818f1b95185e014801d0d6e185c20b466781064694088423f847e243c3ac890113e615b422580b50156018c030805d005200747058e571f124e0c20c86630cce0b949b44e0b88960174014801d08a2113488b8e5493e7112c3ac806300ba00a400e856d0ac62724705865d0cc627ca705c933131202d4055806300ba276c17282cf1c8e11447da49f393b2106421389eba706395a4e1d29d00d126ee02e8e5a934701746fb49a18b2a) (ReplayFast.packedGroup 6 0x1e4479380e7033200dc225823f0f92044a11fc791033202a402f80631e4e039c225830d019e08fc2ec8fdf039e12f440585df0bba136c7da83ab079a1dd226dc06300c23e24029825b052e27b211fc1990f22018c054805f1e4e033c0308f8900a608fc7ef81cf097a221c7da84db052e45d44f687a4910f1e440cc80a900be018c79380e708960c34067823f1fbe073c25e880b00c23e2405a80b301560eac1e68211031a221c09981310a560c1c44485250eea1bfc17248898052007420c896b0ae9221e0cc879100c6112c054803700be3c9c07387d5213a04442898dca9017017c0318f2700c23e24029832b1f9a0a8c18588fd0f2508fe3c88063061a017c79380611f1216d411f84dd13be202c443837106160cac4b1488780c63ed40f38fcd075626241d190f30ea9202e0cc80630f2216d426e806112663e223f2d09d0227372c28981128f23059c18645f185960dac1d2446d88a63fca1e6c0b501562534171430d80c60c347b9846d079a3db227dc51308290f3605a80ab079911b6054806300be0c3478780e700c23d840cc80b3004a45d414b87a510161f4c2f68f7708da063427d8ead13c64b640c58f69068e4a6a27dc0a903320c34236818d110d11b6031805f1e1e039c03090d71ec10c360548199006e112c031806100be0c3423684fb014607040e18f271e2e3c7c22984fd22ea096c7988f370f4a1e9c3ac90b7213a372c2898111002a03ac1208ee30ad2277a27dc1990152032c01b844b00c6018402f845309fa07c43f987a90f9a17c48ba8f171f2a13ec7cf45f180c6017c7e18fc91e3e13ee6e580e70a26044226dc06300c24da47c4446d89b613f40cc845308da0c3405480cb006e112c27d80e70382428227ec5cd120513ee031805f005200747988f3726e6194a236c30d0152042402f805d02d623e40cc80a9019600dc225805308a624142e685690abe15c444489111226247c0e284bd09f21cd40f8874f0fe61fbc46b87a90fae227444280670a72237411b806300c23e547cf89950ca50f361a082dc861b02a40cb818d00c602ac02f801d061a023c74f430d831a02a40cb806300c20c344438eb2861b070405480e7031a00940cc84530fca063c0cb80cb006e018c2258053110e36946d18ec51d9e3b4c4ca86531d7e242c8ba825b11a644f43d287a7061a0c2476687d325b2235475d807909f61e4444e84fd08da17c41e64995805200742d2892d8a4a105248bc5a50961242e0318025052e0a8c14e8fbf25b23e923f2c18f031a032c03180ab00c2017c029801d13c63d0c7a88f071eae3d6c04881c1094e12842548f591bc201ec25c8f4d22ea0a5c3f248898ad2157c2b889111226247c27c87350a6a222491b49059206245a26dc0a90212017c02e816a8333018c02e80a91cae06640b38e25120a173402e806300be38140e080e702661f5c3f980ab003a034c26d81f0920b0174031805f1c0a02a472b819902ce38940e080e702661f5c3f980d3120607c40c68197110e375a481c5cf09b914c60cb8530910f02ac00e808e8f2301e410a87888a63031404143e5805200742d48dec833301740318e631cae15a42b88167033216841f24235807e45b20ccc0a900ba018c72b8e630ad2059c11a8e2501a6017c70281c10ae2173407380611c72014c2eb8e730a6212f40cc81f10fe61f5c46e85ed060e221a0ccce630f020174031805f1c0a07042e680611c7236246c380a9016a02ac00e818d0336065c0cc8dd7012212243c882e51c95221e7168e608f23034c14b87910dde1d44501479180a6242c3ca43e5815201740318e631c4a112c055801d0bc21dd42da8df91cce0f9426dc18d032e023c6eb43e5815200fc02e806301a6017c70281c11cc6173407380611c7236246c3805303e21fcc3e687d70222237427c83e506120c3429a88871112200447082170eaa24343c6423580ba018c712877d046a16ac8e14239832e46c211ac05d00c6034c02f8e050382039c0308e390896014c014801d082a399c724803f132a195c11c8903136226a4496823507ca08ec3c8423980a6136c1f48905137e24bc11c823b0f25398e02e80631cae059c7128e630b9e2782731c06300ba14ac05b80b30b9639ca711c06300ba388c2268e249c93018c02e8e379cea11347364df1889a37526f7c44d1c9102a66f880a900c601746f78e571c1b113472a4e0380c601843a286509bfb017c02e844d1c05265622589949bdf02a40b08dee9bef38e46f9c44d1c6d37c622984510152018c7ea81611df5268e2f9861e89d7237c3aa40a9815213ac6f88451089600a400e84150a4e268a6f8c44b005200743de84eb9bfa05842754de980c201740698e1c8ca7194c6f0c3b3239a275a308c167037513ae30880a9098e37f402f805d08a237846fb852f1be201746f98de900be37840e7848900a613ac3ca80d31c191e563ca84f289d713ac7314df380ea01ec6e484a11be5398e02e8de900be37840e780530b7f16fc3e34df18b9e3832054cdfd0c22018c73180a90b9e059c77240a980c63bfc2258029003a059c77287bd00c616d424485a501523a4c25085890a06372a054c06300be3b6402e8df11cd6073c25e80cf00a601d401a87c70f86426443b87f5015213cc0fa8ef10dd60e644eb4e6b80c2018c775829705460a947788ef91e02)))) (q (q (ReplayFast.packedGroup 6 0x6042c5872706c5276605780b104e600bc24349c989ae0ad405f49bf89a614fc90649bd91b61d3a4ddc21904a126c6805828c935b0bd419649a98d5249e24cfc2ab04ad267610c82549337238484349978e4a19424cac72706612636852806893130bbc1af498789a20ad434486e28f0f267c3c34709842a1c224b1cfe51fda19e47d5495587de4af24a6cb9d0d4a34fa29cc4f90a7124be39c87351af924b63a48747088911b6228846c921333b435f8cf0920f1d1c2f9864a920b017406b902a9207035c8fe4901944628ac1f78a249113186c405c21b045d1f96281858a8f7f077c93447918e52433c3c6c5ff00611bbe2ca92fa8dc31dfc38346df878e122c237465386c60e5a300c63326bd1766110905289fb1ddc1a2875a89bb1acc300847d0d19127e0f0839488471b7c05e86e088431c74391908d07cb0aac12943cd8096023a186c6a70c1108fe39985e5267e1d3a10bc6a72021044e055801d23ca023a00dc05f00ba006c2ec8113042e11440b38dfa847b212423742398b6606ea10bc9010226006c10b823f1bce266a10bc4511bf902a62d78528814300ec11c40298eb219ca00dc0a90bb2044c2258167047e222424f801b0142202c05481130bb2059c11f849f1112006c05080c900fa01d4225805d0ca600a42b4855b125a241470f8217039e1f92014c029003a10546fc84b0842f176411f85690ab61efc4b140a180c2017402989971c7e39e424683cc8037044c05485d9047e222424f84bb0896059c030805d003637a470e8e3b1b9e38fc27e807b061a02843298e308143017403081671c3a07040738025014204cc86087d7053226f43f98e3503e206340c792d91c210286225830d00ba018405b80b30a5614bc71e87910b95006e2ec823f1112059c26e8569129a112c4448029003a13742b48415091202a4089823f093e37e41f285710abe173425d80e700ba241c21384210a5e14cc296801b0142085c03d878d1ced085e06981c10976039c02e80530846240c3c9879510be07d40f883090dde0e74167819b26aa085c2378d8b1b1a405a050c0a90226176411f849f01a6070425d80e700a6028403d842310be11ba050c05d1c9a378473c401b822602a40738889097613742af8571089600a400e8569082a241c29685330842034c0e08df907ca17341f1805301420a8c14b82a5053a24243ee87f711ba07c411b823d0036043449749098226034c24485cd097621dc2798909138a261c3528954930f1bc4461881510f6412c3b5828d12a924263a788d911be238c43d8391108e1bc43b48767073e146490a8986920f034c0e085cd00a6241c4e889890265137608980a90bb208fc44484bb02ce039c02984dd0a56156c2b1894d0382034c27e81331212277c4c4c7d7131a43043f9829703ea07c41b6896b8f361d524a6c44b1b96265a26ec1130152176411f8889093e12ec225816701ce01744808e271b9a265c03d830d12c6137427384e9039e14bc4e790c1129a0a5c6f08e1e92c717640b3823f0226017405b80b3139214bc4ce492d889600a400e848909c2138c20b89c913b6195c21389d8920313f44f043cd807601d407381c1018a0f3429847918ad21e4224fc889089602dc014801d093e105420b84870ad2156c0898901135a26ac29784dc9203018c03084e109c627244ed842713b2195c47fc6d10c2d127e444823f0bb2122424e849f094224041d9892d11fe258a1e6c7b50f661f5c2118133014e10841e648ff815200ec11f85d902ce03246f08997038223fa4b1c23f0bb2059c089806100ba014c6e68dcf0976034c27e81c11bba275c37586f90f2a0a946ef492d80ba01d46f08ddc92032224250844b047e17640b3805d120201d46e684fd1bba378c48449019112128411f85d902ce044c054805d1202387c6e6899701aa1f940e781c71c52161470747e5807601740308e1d052e039c22580530fca108a480c8890942122411f85d902ce02a4073811300c2017402981c1120a373c6e884bb01a613f414b88d3120614bc0f88ddb0b0a2402482c1c1015200ec06288ff89fa08e2469c1c101a24302211c7d508464432444c113047e222402e88d31bde0a5c2ec81671c4603440e080a901ce014c48284fd03ea240c1a088fe920b017411f88d3022637bc2ec81671c460e6c1cc89051be2222414b80d1038202a4055801d089a13f472f892d126707c40c6808e9027099c40992ec925b0704073805d00a61fcc48187d700f201dc46e8e431c2e242e1839286920b044c11f888900ba234c6f782970bb2059c71180d1038202a4073805300ea065c48184fd03e1240e3f987ef0fae2274211c4230265234e469888691f3065c06291ae91a7044c02e823f0152176472486f911a6132444481671c460704073801d11f2034c27e8653120601d44848dd50b560b9a481c2a5016a02cc02e80530f260c1c1858e5f11fb0e9c1ca48f9889a044a469c44d1cdd2226030805d1be5221e05a80ab05c1211603a807b1d69202e2928dca8f2337e43c6c5d70ee9177e1a289d08bbb226c42245d98226017400e8027047e11344dd8e071ca9136e2448414879b00ec03a80e7038214c406287b50f621f5c3c6889d047a04c2186c029003a129c496423f88a2044a0ccc1cf0a5e04ca089c06303321e449c180630f223f84054805f00c6) (ReplayFast.packedGroup 6 0x4f26354869b17914f1e3bf91bca78b43dc277479b85961e6a275c8a509d54c2e2f3930aa7834f043aa4813852a204a9e1c6a90d362e729e0c8d91e7b228479e53bf80fa4cb2404c8a910123fea9dec127011a08e29abd3571acd4eee17e9042a76716cc9d953b987da340a798c7770e860cec79853b7809a459a885d10b0d321a7c34d8bbaa76b217c36f53b38d6e107233dc5e70cf54bbe9779042a57b1d7481892bca7630a3c9d7c81d11514eb616589b0a7570b3c5e353a98bd61cec35f8eff8476189a67cceff19f14e9e8f184489d6b1cb475a53a59cd6183a9d1c3ef1f8d4e8615c9350a73f02c42e5539d83020bbc823539b86e248829ccc2c70eda407440e939786e24e3c1445395858e3fea9c9c50b20354e461b8938f84c648829c6c2cf16bd4e2e41f90faa7130bbc9c3c34110554e1616486f0a703142c394537d86e226229bdd09d10a54de663e836b17054dce997861ea4cb0d8c932835ea6d30b3c378536385961bc2912c16724494d5e35f8d5ca6ab0864328535388463ef29a2c75d1b054cce2678486a6630fa4825530f8eba22da97ec5f31d8945d60b69174a4931ad492452f1857209428e8c21b23a13b1621c8ec4a5cb1464433887ea5c74b8c355869d17394b8e67e869f17094b860da81b901b2024a96bc7111e6d4a562f99294a54f4a9c34e869f17114a9e68586ab1761266e440899a929b253434c869f173d4a761648288a5370b1c1cf529188ee12aa935c4cf0b9514862ca8520a4ab48641ae523d8882185a91bc7370e663072915c1d70369488e1af921985f60bf4018520780f64a9a8fec7370e6a2f928fbc0bd01620b828f2c8e32445474615482729b0f0d746c38728a13f044484f81f0a387102c1e88486a36346c434e869f172946c65e586ab1a41454e8a9869f0d322f3a888d1110d3a1a7c34c8b90a35f13942708ceea2db45b434f869917992d0634f8699168126b61c1833d1359469634c869f17654676328864d233313542205061817207948304e638d72398a8bec8bf1032210c1cf517583ce06d28b6cd7f0d4a2f228a9cd810d4a2f2a8a3c727208d44468888d1d0d562f1a88bc5990b2e2a2a888c6a30d4a2e3a885d10b0d4a1a845dc510f8e6e307a885cd6d0d522f1a0d0c5990341441655586a9145d43ce3a385ff0e514326391871f219143be2d7808d21c3103425a504386c6410c1af50d785ea1402864c24d0ca9430e1f18528a14b01fc90c4ca7994e166453750a18d6a17cc32b861ea1131d1439450838d361a7c5154f698d363da2684cd090b2e16645435063a0c632042cf8a64a0c7165c2cc8a5e9a1334242cf8aa0a0bb1d1c3c85059a0b2343c2cf8aa8a0b3165c2cc8a90a0a7168c281904d80a240ae0268528a02f0b1c80e4f078d6a3c1a809c69d0d3633ea801c2f50e861ca23cdc79b0e9d3fc616e87049fab1a6c80792bc9f931aa445b4fc7a57a3f0e98788a69f7f16cc8444fa584a219527bdc3ed0a31210645188409eef014420c4f6b87de49427b4c69f16d13d6e26887009dcb3b944534f598b2a28fa455c8ab11ad3d5e2f2873320213d46885870a9e9b44443854f438e8e0cc279fc5870e513cde39792fc9e6b036c3824f318cba1d6a793c65f0e013c5e24d93310c113c3e024809693b7169c4ed4f078eee198c3804f018cae185c3828907211d3bfe34d8a929dfb01fc24d4d1185ea0e0c1af4cf999f21aa43538b8e99f32ee43558d1095271a7c34e8b8a950b402c147486980fe23a4434849a95072a1467c8a830b2e2a4a67cc5990b3e33e2542c59b0b2a16745424efb953a167c6804ef998fe167c5304ef383d64382775c69d0d363452772c8810a413b6639a8c9c9da7197c30b4ed183d639ca767c5110312162a766d2550a413b163a2864a9d7f0d543944ebb87ae13342434eb58eba179c34d90549d670aec3834ead8736264a752c73f0ca93a7e3a286549cff02ec1ca4e7d8ba641343a741298b5e10340944e7b86e638424d3c01b134d269600d89a49303006c4c04e798e6a1d4273bc1dd072539d628580309ce744143a74e7183ee02fa737c75d0bd61ccc4008dfa9cd722044534e6787be0f4430f4e6388064c6a730c4d10dc9397e45b8e4991b21d52721c6590be6390a0d3c1eb034d268e32c89a29c871cfc3254e3f9ed6173c7dc4e3b83fa49ca71cc03105fa38d628687289c5b494446c4e2981aa44c2713c69b2589389635f8d3c9c470fb48254e1f8caa193433084409c3b014425a4e1783d6384691587529c1f199420184689c0f074c05f4dfd8d421db26fdc8d90e9d37e615a87049be7118c0b541a183d606826f8c2b50dc937be06793629bdb01448fb40a1818a02826f4c0cf228d379e03a93529bc7035494848f7897e23da3ccc0cf0f31255634d89548a731cd429c4de1839605d26efc5a526653776064919c9bb70ab496b4dd783b24b926e8c03b240d373e35b870a9b9b03248e848f381a623ca478c0d111e123be26088ee91d70a8447548e5806a23924efc5a713bd222602888888dbf12e436f4dcb81b60f32298c03b0a61368e34d92bc866707941994d8d8b2a49da46ec05711b9232606188c89b171ac491e44218c5e10826c4c11d2675010602093449b0f1a1c82c49ed8562404a4ecc9d9012600840118273017a121a4f1c6250f0d277e0c0858c93b7)) (q (ReplayFast.packedGroup 6 0x1bdc3478d8b04de12140185085823a4212a3ed477289e406aa3cc1e506bd184608e8611105551d60be811b037151be2ca8b0e95bb3e4c99e4adb95b6166c56e545b91c6211c87d8b1d09c22c1a8e6c5a71fea044c35a946f232651e48e687750dfe12c4a2d86fb21423c0482483cf2035516e85684b124824e748c994750bee50442da85cb28b648dc3a8874f11c2238c44d8847023a06ec0f3947d195243ec58e547da84a174aa3ad479045a08ac280901aa39b1ad48e6947528f751ec2fb83fd0c3d51eea3b901aa8f302ac05a82dca8ef046c0bf81b8a8eb121c2fb9256a39b1ad48e654718c2e5014816540d82fe503213ac2a904e94cf6284933ca47b501491e5193817a464aa37c5a71fea044c35a85f528de51cc83282dd015612c423e81b728e206eaa39c2a9055e1a3aa38c0f7203551be2fa86b50eea1bfc37d946da4ae362aa35c2a904e151a6028861ea7270b1c13050ad817242b29a7c36516b94ade8ca92aaa32702c416e4ddd807a37727fac77f0d6a4dc24a1c2ef06090efe1e8803082ef039c0994113928605dc10080490efe1ad43ba877f0b66044c04980af015a02c406d93e323260efa4a1d38902ed24ae2618ff482ef05dc49585b1025614a42828507134e406a495c177256e24ac4a149819302516a4a1c6b50c3e17d49ce492ba56e060495b82ef131224ac0eb8d8924c924ae35a92b7273a2624116892b134a250a4c0d435272524ae35a92b7273a26241b8822d0eaa238c423892b1287250c37b8981269d250e115822d1286024c4c0cd8927fd250e2d984dd285e06d2495c94312562604a32c36b25354ade35a93ef256d490e0a1908b2486518e15b8252a87749ac2c752b7a8ca4adc0bb90a10b4e0124a31943a8dd30aec374546789a6110aa32c1770d6a17d430f8049286611fc04980af0bea169c35a822b0eea09c437b868ea8c7250c00d9450a87b50f45e854618a5e382aa2fcc7106e6308aa2ec72b1cbd50ce2fa86b52866362a95bc17721421ad42fb861f0b4e1dd437b944f28a64adaa2dc2ed26794ade95b9455991632a42708c7ca8a711ec25552b780fa36243a892b71ad207de0fb8d26a56f0dac91b92b70ebe46c43aa92f911b2509440a8bb71ac60994147544f890a362a280c5a70a2205fc28093330b1d14062d394110b16121c0bf903482f71894900417782ee0ffc205817b0d6a4fbc025939d217a17d405580ad016248642d881810a06162c93285010b9551063688d8a82ef49640bd86b5273a17d46c586d30daa1a4c177861b28a61dc4415939d04de012c1819441082a022c4d38176a8834964a1cc3d3280150a63558b0682f71ad4a14865728aa05ea8e1c72105da50b49a883cf0ca1380e1b3836b18711e4680d942d289d05eea1486570096380c2d8840b07fe149c29190bd015602c406d87050da2470c9709439005608743c8817b288151663a38f930e51380ea1485f30cae15d43a28e0301b60b7436c82ab0c99380ea1485750e8a17cc32b8e03009608ac6c487050db2094432883cf0a7a515ea168728a8531ad430d942928ab1df4a29c70b1ea243d2a27c11b060950a6115944f28515146669937919e233b466f8cf70b2a1d7434f873325f1513e02585b108160ffc09590bd25c202aca1cc17f006150a6025822b0aea50a406d82dd012602d42d983fd285a50e401854298096186c92c8615045650c48d386b50e0a1c2c9ac877101260ff492c804b134e00c4a148fc0a89b0dcc636544b806e01a2a24c6ab0521511e0e090c0a88b0f3ca1652b78e5646c46368bdd18c61d74a1292b6a8872b5c571837315d950c635a82772862362aa20c503282150fe19881010e5150f66c1826518e150eea16901b2873046c182817f244950de29d8541205d50d63a48e34a8671a4c10d94318d261b54138542f823600c2a14c17f285150b617882f300611d465ae8bb717a22dcc8d8875f06ca509439592370ea13e4e17b8f929cdf1cac7374fc18a1250420bdc50302f53e4e17c80309ccb3f04732825b1f2524ae00d892aa8570ae4129417b8b4e163c0bd85cb09ae1c12a14c4d722e202e43744e1b80b2386a0fbc4e119ed05de01880bf03ee05dc0da542786ca4be2a12c5950b2e340aa11c37306ca3842a10ce5b1f76507e12d8f8ea83b1d2428682f90e51503ea078c62a1171d24845541b8e4e0cb2922d2450ae950666058c5706963262a0bc0f901f61ca2a0ac5b10c2139c60ff8e70a827075c1c954118b4e1622a07cc3f09c2312aa06c5110b15502e35192f89aa71cd43998d52a8130abc172530d8e564c328dfc385237d501e2d69214a6eb16b4101811d26e950163a2864ca8071cdc61049438036250aa00c1810b1d1e563768794a7ff02bc0568394a7fb0f3c22253fba46e1d3a9fcc7470c994fde3ae8d42a7d30fbc9f453f5a1ee13ca9f9c4c1240141860bc9060a7e34ebc14853ef8efa16b43ba53ed90be21ba9f5c3ed1f8d4fa61f68cc89e4b3c943ac8f329aa31cd46a853e78d3e2efa9f2c72b1cf14a0e941839ea7c71dfc82f83c0a7c31d14394878d8bfa1e329efd0f300614f760c0835ea7b70fec29453d980a2105c9ebc02f045d1e463a28790a7ab21dc3fb53d38d364042275c4eb0c154c2e34d930aa7a31adc25a53cf902a20fa9e6c50b0bfa42224aac3ef1dca25529e5c50b252d) (q (ReplayFast.packedGroup 6 0x449c0b7555f81be55760228072aab71cd498650678ea6419c1a5526f8efa49baaacc5a10ee9555e39087250c954ad635292b4932f1c844cb55558b96554e2d0858eaaa306440f8554f8a4e1062aa6c5090b21552e92f84b0aa931ae430f55478eba1a742cf88b694a3551c5288595149d551e2cc859d18995516016850f241e550ea758588aa83323c2cc8a60aa7f16642ca8a94aa7b00c40c49222aa771d7434c92f8aa73250c0269524aa6f0dbc2cc88b6aa6b1dcc38055338d421bc29d7c6a905224ebc304553185761a3aa97c20f0ae954b607381cf026554ae1d48332aa5306046885405819e525295ec69b25790cd63a383349d3f501474f84390ce5549e2fd868eaa4b09bc1174eff8e763bfaa91ce67090d49b619d926caa430d6c2c18d86937b26f4417551f8ebe0d9480e551da05a3a92a8dc53f20591efe90787bf0b11470e1b391c2a4a349446fd431f8e521954846831ea31f00848c7431f856e0c7c128551986d60e7aa1ad4350061521e26b9486aa1f11fc4ef547983be51e282ecf9320b9528e11d94a29c0b015402b805b1c0907ce2e781f2a6c3140ca6c509f81ce070484f4f3f878e11c49b083f29e773cfc1b147518bf61d42750d50f1e763a82a8bc6f9130d545607b80fb0b15544e2d88528aa231b44902550f832e3a82a0dc71f28353d1e03c80771e8d278e26489e2aa1b030c035550b8386034c3e355098e7608eca4d550786960dcc3d155058e5e167445b4ea19d52063c7504f3b832a3ceaa81c3030781540615d86e4a9ff00d404054fd81de04caa7dc0ef02e153e61148270a3df07741ac91eea9ef08a482b54f58e9a19ca014c61b005153ce1e484c1085953c601a8068a9df1a943508b7aa9db04040a454e9803e53a21a6c2e9069953ae0ef818aa9d300b420b50f9838243e409854e79f120c2c7e654e584420ac412854e3899a0f5c22454e1a2ce537e1768337009a0c12a6ec013003240e2a6dc3d1266552d635894b4a9b311fc90754d7a37e48848a683baa6ff03349bf806a8f3f1e7c71754d5897213c2a69d42d0062045c182540f86720bb4a079242a9a31a84a67c72d25f61c3c386905487bf1c8c2c5858f07be4ccaa66c5a70839532e2fd864ca9930dc4118832ca98f12142c454c5866e4202a61c369116d397e395859f06da397aa60c051077d490e19c92429a3f35bc3538d1ea97f09b49ce54bd83a6062a8acc0d522b142c60eb90b08f8301543e054bb8c76475aa5cc4c1079210aaa5bc0e9037e05c21d7c3af0ee9462e0e7918a9be31a246f84f6f9ede3db42978f0aa96b17d434747e58b461f92a59c0cd00d552c63d58068a95f426c12454ad830252ae393835ea953165c45b44ff81ce13fc29b54a78e92274aa52c689090d528e174830e8a6b13e429a50df819607bc86f8068a06340c418654a1a1d2421aa4fc5951cf94c06980874ea93b14bc8ff549b85d20dcc18754998e8e4db2203c40726355036323942a83430db40d04e3b8ef638ea6f4c4bb1bd1378e14d8de2925716d449547518d5e1d42a00c5a7280119ee34d867a920b07944824ddf8d66377a6e8c0c51ba142ae2d3940c9fef1cb47fb479380ae1e4a83cc1bf20f13f9e25c8fe693e701dc85544af80ae27ca256c4af0ee612b2a4bc1c102ed5256229803900d11ffe3ff87ab00ce001c12151ff9bd2114481d88d5002e00148ff4e0b80ee382aa49c04310793f263968fc89dbb1cb476e506f82da41baa48c5fd0881523e450860ea91b20ec367548b859e4072998c59b266152260278414a90f0abc969548583d616642e94f4d9e9a1c026bfd4851afe1a8c68f54858d321a746915483817202ec37254359f2650d2a40c373073d51fe38f8721020d51f62fb83ff0c3d19163228728a8f71ad42fa9257286551de0f28392a827504c0b554758e8e1942a2fc69d0b2e4f92a2ad45f197d50e60eb81b2a84f00c40be9222a7031d249c04791845a1e42a08c61b07c1503e10c908aa39b0bb494b51c384ca0a220fbc4271aad044e08986b527dd044e4d3811303ed3fd63af875d18d9044e2d3812b1fea38d408981bb0822059c3c84ff59c6a14a4283901a9c6b0ffc2828528934b1aac34f8c448ea31b4434746118d561a7c64241f78ea226946b485a7022607dc35a84b507fa103ca1686109a631d1471a4d0d9a1a34c42cb8d009a1b16542cd8d0c8ea3169c08986b52872503c116822b134e509c08e84b10d6a503c92081130b4e4734a1c822d1fea269c9ce81bb03ce515439282ed0c3e1c143a886d923851d463a894110ea9515608985a70c2151469ac8704a84f1ad4a3d92570bee51d2a07d439273a3fd42d381130d6a195c3aa94270c3612cc8d8940f06020bb4a3b81baa8235154a28540f9fea269c089811d0d6a186c25986130372503c08285832036143ca08545b823a06eaa2ad45b28a9509e7fa87550cae50e49ce85a702261ad4116861b0c2608aca13830105da06ec25a9477a8aa079c3a8945b28a1509e25a939d236251d41ee940fa84a5154394940f0e621d7ca135425a84a34cc2cd8d0ea8eb121ca3b9034a87317d42d381130d6a269ca1c94750c3e08b4115943328ee0efaa3ac9a70b4e1ad43ba81130dee51f2a1cc9a70b4e1ad42fa811328ea08b4a3f861f04560efca1c8030a8ff08b408985a728ea269c35a87750bea) (ReplayFast.packedGroup 6 0x545e25f82a72195016602c8e8900f21e9444e8e8d02a73a3c0e68e810386054aa59c4c90c4a10b294fc25b2965468601488fca25b032c03442a1854226360e781c51d02055474242a189920a8403c91a1225a18944c6512d80f20a84264805b05aa1f1c42d889d0f4a114489651a180b60b543e3885b113a1e942288621225b44b4467498da5e63a1a257c4af0855076e9da886e83a718ec74c4029a086074c22582d500523a4caec8e870176114c7488e9923ae48344df86210c6614ac2a38e971d363a0430082a52b8a382c74781dd1d05074e16a80291d26576474381d3097e12f425c8e9b1d2e3a540f181e503be0f5c7408e8f1d060c2c0ed8dc9230240ec74c87ab2b2a17b6a4a8e9083b7074c25c8e95097a3a5c0148e9308ba546a0e9d04305aa576474381d300ee000c0078e8303b607747408e8f131a17b20e9ce9903a63a1416a80291d26576474380bb253e3a6c31991d71d2257a4151829d052e3a3c7448e8b03ca545c74b94952b0a173c8d055eb90ee13baaf4c0bb00523a4c94f8e9b0c66475c74882d52bb23a1c02c81bd2bcb432c3d49494a53f0b540148e932bb23a1c02c81bd01760a9486587a9292a01a47488005079e115c220852b2182151c74041d385aa576474381bd03aa074c0eb929f1d010b5606780d305a956a68eb8e9891db116c74c4029abb23a1c02c81bd017602e425d88ed1d0207840ed81e303aa3a3c7418e971d0a0a8c03b80d321962154ad48dc908a2408c37580292bd23a6caf2842d078a3a642308e90abd356a46e484512bb23a1c02c88ed1d02075474280d30976076c7418077037a078474782a321961ea442a86252bcf01a4004842c8053576474388ed1d02078474782a3037a076c741807703aa3a1406981e31d2e0164ad48dc908a2408c37584bb2196215401486252bce3a6a014c42d078a3a3474c80291d21579e4768e8103aa3a1406981db1d0601dc0de95d91d0e01640f08e8f0546078c74b95a91b92114481186eb017602e4af2c6210dcd56a647695a8abbb11348dc48ed8976576474381bd11da3a1406995e50a5e3a5c0f281df253f3a3c741929f05460c2caee55e591da3a1425d80d323fe410a476c4bb2bb23a1c0b181d303b2075c6e48e831d2e3a3c067852f11d918062638e930996130c74d8e9507ae1802a83c3652a0d08a61148278abc70d1c0ba42d585aa3a12af0c63b04a5577e3ee885b085d16a62d48528abbb01dc3c955db80263a24218862125ed576605c933b1375575e1838250abab135422455d383c20522ae8c1310382059c74255cf81c245a2ae6c4b9078e11c222fc45f1d31572e29f8dd6ab9318841588e8900f20aac74582b91d36015c14980d5097e1bb498455c7869205d2acbce9b0dda12fc06a8621052602f429584392b2e3a0402b81cd2b8a3a1c1588e892b364bb2ae2c1cd00ae0c2c8cb90cb21ba1ff400a8248a32f003c0089196ab870adcae0d0a31d0d565e21e9596ab7f3ff474c4839873622743f787c510720c1c18c837f23063a041a38e830f26562c07295b0ab7b07040e18e8106463a3a8a0d1410b9556ee183839927fd56e61d38332ab6f14ac29795a4ab6b01c40715023897a408aaaac1e50d125552ad9d0c51d19457e02e915eab6306340c555af83860a6444e55ad80f20a7c8655299a19e4a62372c4d70dc956ae05780b10dcd56a60ac8e80a5d314bc97455a7874e3a32ad2c1491d0122ee1d88e8c90bb114416ac1651b9100668518e870432035442e886d1176215444984c900b6114427a80190c424bdc9758e89056e4bb474781cd1d02095418c8e8c8033114426488cf226610bc00c8e950b720b5474b55a385520b72ad0c3151d19382603c8e08ab3f0c1cacece89227b4a1c741416382c63a32851c9e32087372481cc1691d19278e06a82a504b611444f148678b0a3a52432c29700b240e43e28213042a224c74486c9250a415c33a83552085204e00180112145127e3198e98879744f474042d5899e01840de85851d0607240df81c71d1e3a1474082b7064602fc105849e8033004c14d86ed01aa12ec02d87c7226221dc41d84f500321b2a13dd2f71d1100662cb83c9078a0f2c00c801301aa12ec02d8d8f1b221a7424d886510ce22bc465867d04f60b541b28812ab37224c366559982b63a32ab8c2bb2ae21ba20a9c1531d09565e2a384408c5718c4315559588ae180299ac6b726693b6e35486a717293a867508edaab27306c658837318cd56462a2853d0e51563e5b9958d968a0dcc5ae558b819607baac4c4bd2131561e2d984aaab0b124c2458e94a287033c8a194d4ab07122c79f540d89aa5034323802f0891106e028841aa203030c88055818916535433c886f10be11c2a6ac48b29a955fe0e387d902e104ee09d8106aafb43dc27852a585424a92abdc1871311532e36894caaaf343042579577802e10aaabacf5f1f1a3c4c7c48e33097a5272ab9c36303ba0d72ab8c7250d0e194aab7c72906aa1a4aab6c103031555ae6058c5706e63262ab4cc5918220dcc64e55678d560a3aab2c6af28e61b543814a4d98fa0db41b28a4caac71d7c61f5561833e4cb2463c743118d449e28c887f114a0c32510c36b06da28827a8c6af0eee1c043698f510e1615c42b185cb015a079471d82dc82df03bc3da87b10f6e1f5c3ef87f52302))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0088e9300ae026c74580d510421f1c42d847509a2135c74a8e97079214bc2a8842a88eb5664740802902da51fc0e98e9b1d160f94320830701323a1c1858e8f08ea3a5c06a81c7013601dc02b8821221a1f84072802923b111d601280bf005a007c01593592ae20e5c90c8e3908ea0d8a410d5991d020264743864106163a3c1838e8b07ca074c74d816d00223a4c016801f004a00a425b84c1017e3a549ac8689072e486432946419d16029e06a80a7002219021f2c0d503a63a6c04c8e872b323a040088e9305763a3c18584bb014d074e04c8e8700223a4c41083e501323a1cacc8e81055a3a3c18582d503a50f9616a80111d26026474383e51043428c74543e5ab323a0404c8e8703a63a341858e8f07ca46820e9c01103a63a4a1f2c0111d261324acc8e81038e01dc04d80e5060e0b543c940998056026441080d507ca3a2a410c16d013220840158de1014d20860088e932b3200ac2648e9b0572096417c86498a22041a04cc02b01320adcad08250893f0e64199409985aa3a3c74c8635013200447498e9b03a71324053d5991d0201dc0e3809d81ca026c3c9409980223a4c74d84c92b323a040e3807700ae026c072830721f23a2c06a94e5221a3a243f095c6802340e46e480a70c42027418395991d02026c016802503a63a1c1858e8f1d1a004404c81cf0382071c74b8e851d06134c1d48103020a4a1c6ed8e891d16085412d8243216e1e94adf806e80235664740809d03a63a1c746830b1d1e40e46e4849f014e1884183809b0052192400887ff91fa3a2a008d5991d0240e46e4849f014e188404d80e5005a035412d801109aa1ffc81d81330a56110422588132295004604d80d5093e029c31090391b92096c7048e892b323a0404e830b1d1e0c1c74d882110ca004403b8399227920863768e9a8023035443282d7002237944104649855a0acc7458e8901aa096c70441d383a6029a2f6d1451d0d127e05384bf08bf127c74d40a7805a029c221844b2b323a0401282d508be3a5c3248dc90bda02940e081cd038e3a147478e831bb63a2c74c84571d2252543d7887722b613c42c29584a2b71bac37691a91d351f6e01c914310cd17b601680a7089256643248dc905aa14ac74080e5026617b481d84bf0f563a6ca4a8e912b2a3a62324c02d014e192222fc2d5005a029c22195991d02073c25e85ed08be37222f6c02d014e110c22584490a565664740809b01ca04cc860903b000652c209cc3591d11029eacc8e810136039425b84d3099a3a5c74a81cf00f60b5486082d52b323a0402b84b709a63a5c0e7809b099a3a5403d889d0f4a00b4295844508aa117474894951b91027604e84d31d2e566474084b7039e0b54072809b099a3a5403d8792813b00b404e8441014e04d629f8e96814f0b54016809d08861884220850d0a565664740809b01ca073c25e90dd00ee465c7418e870206029a04ec13520761eac22e8dc9013a3a1c09c8e8b01aa525474894bb1d3104e601581390556456a04ec45d1b9204d481d87ab0fb6426c225809b253e17b4745809d027117b674c84570bd945068a0806aa53f096c94f9141800e090209ac44b2b323a04aec8e8f2bca026405281cf0382071c09c8e971d0a3a0c7458163020604146e4940d1d0e096c8a095991d0203942958134a28304e4745809b005a00a4224862123d2091c74d88030dda21dc8a0540d856e5032af2d5991d02039409855d9ab323a0407281cd026104e6acc8e8100ae026c072802d2bb20aac15682a91d0e3a3c74481cd00f204e416a90caa15342a438455d9ab323a0404d80e5005a009401480bf22be03040708dc91d0a07040988793207601dc00187ab1d0601a408181052b7f112cadf540dab323a0401581cf038e3a5c74185830206029c129515b897e3a6c3238252a1f30aac01595d682731f5c3fe813922b61c226f0c30704a91f9e3f081748c93117c2214645890e16942c5464189763a4a053c6410c921ca204dc2930056026c12886451d36026c17c87e70a22029a3f3c09b052600ac129464581360a4c0158251054e3a3cad0809a8aa3114482140a78c7e191204dc29300563a1c14e8e8904e63a1c14e8e8905463a3c87c8359005a009400f921901360a9474d802b0d0e029c74b84750a1a38e42a8810688eb1444aaa40a79d0e0a7474482a51d361a2474a867505463a3c87c83591d060d1c14b8e8b00520a4c04d915f1b9200946ed8e85014e028c072802d0b9e37843f187e70f52218c44a84750b7600241e4852b1d264664225912ca1f33a1c1518e8f053a3a24015905681373a1c14e8e89052e3a2c1518e8f054a3a6c04d829301ca00ac01484d71d2e50341cb90b1072609e418382f91d0a0e641d386870b9e50fc19390f91d0150361528e9b09a23a5426a8e930792135c74b8025053a3a241518e8f014e0394016801f068e48641ac8e831bc21f9c43184750cea411a8ecd1d91bc1089602a84bd05aa5792111d40d04460894ac8540d805e23b422250c9838a408a210c2f7219243ca13dc1cd00ae0b54aec84210f4a1ea442887d3026e04c4295800f002e545c74d940d1d2612ec46795ad0c4209ea210c2d5292a3a448678069089611447498e99084218ecac88444abb3073402b82d50006002400281310fba1f5c979885b0c42233c74986471d36) (ReplayFast.packedGroup 6 0x9c00e805f1d1e08bc740830b1e020cdc4b442a19d321be474d86fd0dfe1dd481c8dc92b463a2415085771d2d18063008e928f8b569c7474601813602f474c91c705c23a6c37591930f8a180474347c5a072372422884b7054a3a341d883a71d0a3a3c0e187991d2a133c74b88f32b3621d2300d2f3211e195ca7044c588a656148a183c700da1afc3d2884908e109d63008e8e8137026cad182d51d32026c3ee8e9b0f8a3a1c3128e930c4209d492f8e952072372474483811d22464c8eb43818cf2131401c84532b0a0f1c79f95810c0a467a13ac44b0f8a3a1c74c809b0fba3a6c15284571d220e0413a47dd8df2502213ac02900c6453481c8dc900720b543e28e87097e02fc156805900d1026e3e28e870c423a64014809b0dd61be416c8e9b054a1894749806304ea02fc1c0c4d3099a3a5c74a807b044909d616a8029097e0e6481c8dc900aa1f7492f84d31d2a3a5c03d95a71d1e07443e187c7106e20ec1c086cb254a0d1c33a82751d11026e3e28e870c423a6481c8dc9238e0b8474d80bd05260ab415486251d123a4c8eb8e910072026c336844324be469c1e18e95098a40e46e482d508a62424ac0409ba072372422582d5097e0164896809a844b115c74890391b92263411247dd80c602fa3e2c62120720c546e44641a11a094a300c3ab1d09154615c92ea88eb0a6c86544318efa54d21f2c4bb089a44da1e5ce931d0e0a5c02d82d5096e02c4008802921463a6c26884d71d2a3a5c03d83c90aa226343e2889d2196426c3d288551d3210acadb8307228247b46e44223844657821bfc2d5056e0ac415c8e8f1d123a6c0e680792a2d0956476928a80673a3401982551d1500ce14f80792b7a032c183806100aa00440148e8d1d3220e410c84b706fe00cc03483e51d2201441e54033896e0184008803300723a441e5c3bf29763a542608e9286ff0e6c3d283cb10660d1c1bf43e58896113c3008e931d2e18ec94543cb802200a43d287ab10661fd48c1958b2b623a0a18ac99f04f73a3412ac30706320c5418d83131d0209ec74741d384b6035488441639d0207341e5409d879e565204dc8bb1d0902660e292da8023004474984bb0132026c742409984aa0b540088e9302c621746e4809910b61ebc037409980223a4c42e81d31d2e027404c8e832972219a12ac4311d361f7474381d31d2e009404d8e8502c6521c6e4825b1d15026e12a84311d360f9416a809d2b323a0404d80e5288d10c60e98e9704aa0b5404e80111d265664740809b01ca00a42188e8b08ea3a140e091ff1b92457c2678e9500f6430223ac25503a63a5c01284311d160274acc8e810fba3a1c16a809b00223a4c31295c51d1e4b4c1d591928863004474987dd2b81095604e87dd1d0e004474995991d02026c16a82551d361894ae28e8f055a570c7454255813a1f7474395991d02026c07282bb056a3a3c74481cd0616455204ec2d500223a4cacc8e810a561f7474381d31d2e026474180e5013a07040978e8502c611d46e485851d363a5431283c9119e215c81d95d11d1902763ee8e8700223a4c12a8e8f013a0ab415d8e8b21463a6a04ec4312b323a043ee8e87013a3a3418382551d1e00447498057013600a486587a91042218c32087fe90c71f7474380991d06026c0158e09250a3a22410c23b084e01bc8214255ab323a043ee8e87061602760e98e9701323a0c12a9599013a3a023eec7dd03a63a5c1588e8905723a6c03c809b05563a2c06a95991d02015c15b8e8f039a1f1c43180991d060044749858511de3a523eec0991d060414016801f004a00ac128825328b218bc74c447589ae375a218c1d31d2e0264741825580f6219a0e9c02b03a63a1c12a82b72bae074c7438255056e566474081cf00223a4c29780991d060414081809b01ca00ac8c587dd10b60b5486e807900f6004c7448e9508620d6431090f104b21a2c192872884ab3a3c0088e9301ca5664740825523161f7442d87d703a63a1c0e7852f00ae026c16a90dd2b5a576a12ac1d31d0e0c1cacc8e81039e00ac12a95c904a1074eacc8e8108ea0c2c0e98e8e88eb004474984751d361894acc8e81039e14bc04d80e505aa465c86e41d383a63a2c0088e9308ea3a6c312882100520c1c47e8e8c9043004474995991d02039415482ad1d123a3c18590a9231511d60e98e8b2b323a040e780111d2614bc04d80e5055e0b5486083e581323a0c015807900f63a2423a8e9483a7566474081cf00223a4c297809b01ca03540e98dc902c63a144108e9b218200ac03c807b1d123a541f288358d1244ba410c01121463a4a1f2c0991d06004474995991d0203941a383591d1e0c2c8c5883506fd074e06a95991d02073c0088e930a5e0264741809b0056096c0e986251d360f9403c807b1d123a5415a84758d12062413c43e5ab323a0404d81cf00223a4c29780e52181074e90994dd0861029e26394608133004474984bb014e3a3c0e98e8b07ca00a406a95991d02071c03b80570136039488687e101320c1caf18396813301dc04c8e872b323a040e381d31d16035423a862101363a34802864184b605a46e440a783a63a2c04c8e872b323a0418580a683a7074c74d80991d0e566474081c700ee0044749809b01ca0b5425d8e8d28c21e4c74b8307061656e4747447583a63a6cacc8e81038e)) (q (ReplayFast.packedGroup 6 0x14ac4678e93079e466a019d5991d0200640708e85038201e403b959f0065016600c80c1016240e46e4949500d23a44228861b00a23a4c895855b24190056acc8e810032030405890391b92015474781cd00b23a1c185801480b3016410c801900db02bc12840599d1e0164743806d01363a4400880791d12088403d8e95003202aca60409b80da003c00183072b323a040e68019018240e46e4845325ea01a2036d5991d02073400c80c1015e40e46e48055219621540368e911d324d749758e930c420f92036c0190156004474683130636086494c4059860e56647408e8f039a006406080b12072372402a80159d3200cc44e90cb0f261e943fe8005002a525403482491d22114431091d71d2500ce00c95991d02030481c8dc900f2003c7448131111240ec74887ab292900660198e9302a60064269898d1d2d00660198e932072372402c80191d0e096c0a9809b1d020734747802900c6073c74b91bb1d361bb49518e89038204d414b80d500da1e943d690b71046425c6fa8de305a604bc746862106d6538c8b58e111d2a12b495d83451a0d026e09a809b00663a4c031805900323a1c14b90391b92096c008802902920c1c03687a5216e425c12082471d12001c31094e322d602fc74a8e91056a131474d406d826a00cc74990391b92016400c8e8704b60354036806f1d22112c0e9c3cf088104d60a980331d26074c74081cf0269074e01985471d25054e04d80331d26016400c8e87052e40e46e4825b01aa054c748803908a61f04409807b0c423a5492f856129c5054e0e98e89013600cc749806300b2006474382972072372412d80d500aa00a41e78153219601ec74a84cd254602fc74782b504461884acb8813089640b2111c0331d2601ec74a84cd2b51054e0e98e8900663a4c03180590052054c1118443254602fc2208e8f056a565a111c7fd2072372402a805901aa026c00c8e87052e00cc74984cd1d2a01ec88687e104b6134c74b92db103e135474d86ed05ae0e6405e81d31d1200a41118e8f072a48cc183834706b20904741801502e9088e02c80191d0e0a5c06a90391b9201540198e93099a3a5412d84d31d2e4b6c40f84d51d361bb4478822283a7026c0198e9300b2006474382972072372412d80d500aa01e470492ed2196188444987a900da3a441e7815324be4d7c74a8e9b0cf21bb43654153a072372402c80191d0e112c0e9406d8072114c036409b897a3a5c02c80191d0e0a5c06a90391b92096cacc81631d1e00cc7498063097e46ec74d4033883e016400c8e87052e40e46e4825b01aa00a44f183cb08a212ec74d87870c423a640198e89056a02fc02f8e8102a623ec04d4153839a0894747403380323a1c81c8dc900b2096c14b84bb01aa11443c38e990c42278c74d841f079600cc74782bb02a608948e98e80844b071c0e78e831d2e46a437b86f30af21dd20a9c0191d0e01e425d90391b92114402c829704b6035404dc055223900ce00c8e8700f212ec81c8dc908a2016414b825b01aa015488e81cd0fb9006602c90391b92026c14982b91d3612fc37681531d26006401986210d9900ce81c8dc901360ac474482b71d1e267401982239d0a059c746415382a6026c1588e8905723a6c05e805901aa40e46e48e99297618ec748925f07023a520a9c09b05260ac4744821900f201840088e991d1a08947498275044618e40a942258c76089412a8e9684eb3a4481c8dc91d1a026c15c8e9b05623a2415b8e8f089612fc05e8055078a09d44ce803306323a14740837f10aa10ac295852f1bae3a5a13ad0391b92015431088cf02b621541bf8e80844701840088e8d0432267418d815385fe4a6204dce9900b240e46e4809b1d2612ec97586210c6a3a6c14d86ed00321b3204dc63b0445016681c8dc91d163a6402c809b1d0e18ec18a409b9d16016403180290542026c25f8e9b055e02fa04dce8b013609d4744829d05aa40e46e4805502a601e486587fd0e120a84746805900c600a405f82ad1d1e0c2c0ad8e8082a70a847468e8b00b2018c0148153055a02fa150c2751d120a7481c8dc91d1a0b5474580590136015405e84b709a6133426a8e971d2a3a6c150815b039e3a02150c67900f21f1c41d86c90dd60b8213ad0391b923a3416a8e8b00b2018c74c80550052453437f95a31112134c26684d50dd60ec41d38e911d2e3a5474d8e851d1e114c03d82a50386408a02cc6011d26026c74c90391b9200a416a84510976016474a913310aa21c41508e89229a4514743827510421bac2788889257509d602f8e812072372413a879905461f1213ac1c1039a09d2150ce9301360a842f68e870ffe1f76acc8e808bdb180401491448543016474a8e930c0200a42f6809b2072372414e87991d1a4aac0a940599d2612ec81c8dc908a20b54300809b1d3201540088029228a3a1c150805910423a2417287dd1d1a0ab474d8e8f02a656b442a87fd085e23ac295830706165692410c02913ae453202cc601005245147438e930136016474d82af017e017c74087ff1be23a223ffc4bb2072372416a80551d1a0e9c7478153061656b43fe870880b312ec81c8dc908a20b5404d8055054a3a341d883a71d0a3a3c0e186ff1d120164ad688552bcd1bfe15482e08543180401491451d0e3a4c04d8e990df23a34150905f074e) (q (ReplayFast.packedGroup 6 0x450601a950ca1630ab4858513d831e52da89bc5a3245944be35891c8a23b1abca8851098e66502a87cc05d292539e63978e78a1eb0be4a1f50f38d364faa878c69b274543a639591e49f8f1a6c7e350a586d6429278bc6a71e2d387e39f8e1e9fcf12dc7f34501803e140286ec11f282925562cd8954a16f1694a2950a98b4a4a42853c2f721e539067208176a14740b4258483d809a20f2062c0c52aa1426e2ad9258a12f071ca7e509583fa0ee2846c4c30916173c36f93ed11e9422e13e94fea113012c1e884a1082d410e0ee92a2875b0eb43ba5039856a408e344921e932b1c7c4ca500b83a24c22802c59707de4942716ce2d0ea939ae735830c91a3234486d834c9fff1dfc16d86b50cca1c2a7cfd0e91c5d3dae39f8e4326d63cfe15c89ba9e0313e439a85950e9e527c46c88d710f6221493b904b0a6e13fc01f81c1021e034c3e6917e8cc319849924ecda2ba1f0a74dc9a9108243ea74cc1130cdd3a5e39792349d2b4acc3a74e938b363daa748c5e51dfd3a3e1b786a511693a361b6948a9d170f8c8504e8984763e7a743c50320a64632742c6a52539096612c8fff06b93a0e7a88f4c9d03104c20c804b205139d66be8d850d7e360a734c69b0d522db271cc33929a6386e09090809c130dbc03f859f20160a426f8c72d0e5e33326f2c5090e51378e2fa81131bc3100c9244dc98d261a3415a86e69b23013caa74d8f8be64222320c32f06620adc3204d07855a0b84056927a84b30adc12c4a85a9ca48841b182b703ba0e52525c38305ea48fa4f4c75f05d220024f1c2cf15a1275e25d84f0931b089439194d882c7058c326498183c6172a4b4d1792345242e176872891fb1dfc93148fb89f21cd498048ef8b4e516a374c4d72352180437448ed897647fa475c1c103e122ee37d86f50ee91efe281847f0f7e14a2111c5f5044a377c10d8049044522263bd927290d321a450f8365143921a61b583671495219e1b7836d16cd2196031944490c71cbc766485d891a39a241cd1e3088120de02791ac9067036404a482188fe17b482889170e4a207e02591ac90271d7ca6147ff8682250a3f6c37318f91f76261846e8fb706dc02381b48373013402481b88f8b015412d829721291f0645a87878e26182207dc0fb1ce91bfe8b286e906b91bce17691cd27bd1b3602380908cf3478c22246398a22143c80d46018efa498a2f6c6b313d11536017827104ee0ad426e44c58c06089225ace4708a63eca23cc03d018a0644957817088eb00ac00f822e88bf4fc430544498ebe0da497c44398d6e1df480443cb8e9e0b3c87f43b18daa46da186c3ef06190ea620680a8874f1c4c808438185da0ce491f437f85da26021a4c2ed0672422a18dcfd11f560d247a9431988724daa18ac2ed0be62602189c4cf25a10b56a15868e85a70dbc355886885a30dbc355807f0b3e2a12158c6bd29690a8627c83ef0b36146212ad23904aa500213dc6b708fe544213ac71f0256544c1f1860e84ab51e4935425386d63f2208dc01f02364b82123cddf07f6090e01882418c0609bc112c47f2395088e04780af20a209ca110c7710ede12aa0b1c7250e3a0cb20a9c4bd03a2227209cc2bb25a904d606d8049012643542d990f524620b82052c0d108e9027e3b881ba81370774a1c405981a64752019c5a5096900a602583be8033108c37384d10d250056065949c802311e4003c6b32409001600280071d0e0a5c15282a31d163a6c7478e991d1a0e9c37c82de800f001481c8dc92b663a3c14c8e8b04f6423a002d5990032030481c8dc9000a004400a8033097a12fc0038e971d363a1c0b18e8d2a563a3a00ac0151d1640e46e4825b00523a1a019d039002a038c00c4029800e001200ac00509763a4c00c80b1097e3a6c74c86330df24082008c00509763a4c05295991d02006406080b12072372418384bf09723a6c74a83d71d3218ccaca84491d2214ac9b39494800f086400c80af04a612fc74d84bb0c8e3a4a002c015000a56cc743400580660054acc8e810032030481c8dc900aa363c6c880051d1600441cc80070f4a1eac3d680290fea208c74282d105ae0704ac581f50d4a22742cc836f00ee1fb2003c0330032030481c8dc900ce026c001800680530ea47464011800a3a2c01980152b323a0400c80af207237240148059000e071c0e78e831d2e026c3d290b700223a4c4f18e9b06660c1c1c990970271004600c95991d02073c74b81c71d0600cc00a80b1015640e46e480110b06027c09a8e910fb61bb422f915a826b01441e78031042640bc121854d0c4245aa04fd5991d02073c74b90391b92114c4df8e9081370064acc8e8103823a140e78e97018240e46e4949500de3a4442e89bf1d25001e0028e8b006656647408019018202c481c8dc900aa227486590951c361e943fe80070a5601bc121844b084e18842238e9280b356647408019018240e46e4807900ee027c7448e831216429a002c033002a56647408019018240e46e480e11d0a07048538e8d060e0e9c002807900ee5672002d5991d0200640708e850382030405890391b92015444e90950f4a001401c806f21823a44228852b241a3a4a019c0152b323a0400c80c1016240e46e4805504b63a2c74c8e8d01c20e9c74281c10066227486587a510aa525402c8e91001200143c990c10476) (ReplayFast.packedGroup 6 0x18c02e812f025a0c2c2478f6d1de2392c0f680370f95123e4f0899113fa2434029852f091e07b42ee839f06ca4ddc4bd45dd8b2a13e441f887b0a32363401f83c509be42ca247c9a10bba0e8a11cc2390ac2177c44b4239812225c444b856f0ac205840b3875313c2273c46c85950472273c4c8897100c2221c4a586a5257227346d842398472272c73184e5135508e640a8991230626ac11c8931277e252a048c971091e0244491899106da1cdc73981eb0ade278224cc06300be16d42e78f6e8123024449d8991059e27fa247c961140502464b08a0312e2024439b86eb1322248c1b689910036014c2b7875313c2236447181eb293e1fa442383a1074a48741bd8379097a38a2048c99101220db449140918e5e25c404885731406248c3a988d92a8e018c03089f913de1b4476940918b361cbc4b88897068a15bc2b0816102ce2784247893b13221d4c46c887b0e76007405584890122166c030823b123e07ac48d89130cca412c6db8eb709324f9248fc9910036018c030805f1c22527c7398f091ec20dec1bc84c701aa14bc009448f93c2007405584890122018c030805f13a2256c48f893904763c246d78f611d4e3b7c29792a9032a3d942478f390b0a3d8a290d3050a41246e4c881eb12b6246c4dcc6a720091e7e3cf89758b3a412a4b0c345112d257e35385e5206124461b291c8912f225c4c889c51c322784813946113721cd471788e11136257c48881eb12c252124afc05f00ba395c4dc8e2f11c6211c0f3815d1b12250c4af949512e951862b089a6a04f15ac4d349c5912e269ca29856b1389225ea29889714053c3643d8d8c912f225c4f08e198ade269a44bc991134e017c02e8595112e079c0f5856102d6521c08488fa912f225c2e689a70ac236249b68731293e258603190271ee6017c786852f1c31225e2e68991134e225ca45856128162584a30874f11c6211c70c811d128625dca4ac36529270dcc1d04e199322018c030805f00ba409c4898f0d1ee63d7c710836d1c3239caa45c8971322269c0f381eb0ac2521e02f805d1226395e08e816a912f165402f805d1c5e13e446c887b0a36042444b84f90b2a38bc46c887b0a36412c01f81090a56173405980ab00be0174a308e57280a1e9c84e816b042206346e6810f01ce03a474e81ab1e095186a05949ea8b707140f84e5780c6017c02e8e010a5e395a9eec2ef27b94c5609593152a25514e2b989a69e5f539c7974f3d8d363cf2a23c5ed0e4648eaa22c72726ce50fe1378362935b47e44d6928ca8731ca41ad94f8a8171cd439b8960a0d741ac1798727281604941a085a30a5201440188e3523e542c681290b102d54e8639287210e4e19449d09556a86b19cc328541580a247caa06c68d0d260ad4a7c4229856608a271bc0bd072d11b62368e36a8170bc483547a186e6528c3d090869fd3123446440159fd23f842638fe11eea3cac00a8e5aa7933b240cb8f74a6c720748af44af8a1240b2036c043043247b4039806d015e4bac257874700ba0bb48f18e388c7f44bca9244afa3da010c03984af015e4bac31f821900da1d1c02e93c8895f0174021821923da01cc05792eb00da4d8c31787472791004eabc8013095d3d2603c80771e9102662e78098a8132cb45e793f1858e32f28f6c15f23d94fb6396872f1a6d304639a8c10a1ef12e424684ef21ee02129f5c2cf0596281a9efd0010a514e069c09434814f01dc05353db8e6a389a8f6d1ed267626728f6c21923da11740af8169060a4cec9789556a3db01c48f6511985da4462962c73525894f2617693a2a39b473471c53a38e524d9e2889366a6e7080c2d681b4a6cf143c01845778aee16140da51cd87ba47329b1c7470432192c2fe8e38a6bb0d041dc41378992577c09b5309897e1bb427a52f581c20eac17152ed8bea47946e4420d841a038a96dc75f18e14b5610a829d04d14b462eb80b1015a15042e552bd8b42178295dc4d1294944a60c48648a17f01dc85f40998972034c04c912886af07741ab956ca36f46dc52d516fa2de0f04105813880db01b40394a758b3e166c53a4efb9df616742cd8a8ea5670dbc5a651db871e486493241d5817202b40f081d523b642b2957d56d016616948b5942ca5570fdc85b52a580f20a54865514f9c56453ca5c529f8efa16ac38584b101b649ca94ec36b0d520b1c22f4ee58b360fbc772830ca5231c84392864ca4e712c41e684aaa4d749ac68a86ab177949ae35486a7172549469e48bbd0d3e35ba91fc47f000d48d641c8654a45b1cb43508812a0ef0dcc83b9508a4371cb495e5213880644ba7bdc0dd22c539167228f7a9dff17ac77f4eb387260ab475951ff8ea62fb28f2c6dd240944ae028861b225546de8db8a70a3b318b48eb4ef38b323bca8eacd85165e0b3c65f51c986e60d328e1ca9f0b3234ca8dbc37314914686aa0859d0b2a29928cfcd470b2a359a17cc72505f24dca151c2a3053e3df2114c7210e4e08a28cdc0ff2ba5465eaa1858e98231cdc60841238ab615ac220902d09a644da08cc119024600c282ec13d20b903160df80c4a3171a949b151838d4e3a4a8bfc1c1026d3dee2ca8f7aa2d711ecaa2515f8d3e470a8acc4bf22b114060158500a2bb166490d4e2b898238aa8adc48b2b99455625d95dca297134cae551458b5e4f6a8a1c0c329e1)))) (q (q (ReplayFast.packedGroup 6 0x11043e58dc08f9f1d74678891b0d6216843e7925319ed1f3e48d88870bbe332c3ae8cf112361ac42d09563242a31f42e18631124e2a045c1807f0f9e33d4165875d19e217d435895630ec21d948d38dc90b1e098c1ad9295051a2fcc9148816924f003c2d0818128024dc424285db0fb6488a48dc5a119ea1d746788ce712361acc92986809237339c2ef85c119b2334c48d8cca92472a045c1807f1e1e368248dc7131235177e2ef85a1110e1d7467895631d9e1624489c485112f003c80d45df8eba33c467385df08fe1acc91d850f1d0241422efccd30bbe332c386871319ee403c18646318eba33c4ab188970c62140c4898926923f120c6c54913923e0d64a6c4631912e0794318875d19e2558c49185f5124e169423f891f122617b2494c4d722e1249e31888329247225c0f286310eba33c4ab188330b4a11fc359891f06b2163c8b8871f09ae208248fc6b308fe089434885fb2351225e31895630eba33c441987d1a476543c39187d09067337c44b8cf48c6318c42b388330c62334c2e08cd90b421de43ae8cf10e26494c24786b11996339c48dce6b054120ce31885670c62177e66995630ef21d7467885df15021684929848f0d62332c673841317060fbc03f8da110661782486c56919a5217642390e88c6318c467a890d03ca558c66f8cf70eba33c442e8ce709ca17d466585a508fe17b4112891389ae0d648b8490daac61d7467886830c62337c67b8cf510ba339c2fa87d1112f139466546838b4e049a340c85d19ed18e603f8da68c63003cab1863103ca168467b8cf50eba33c442e8ce70d62485431c94b5289e09bc1368e39072918e600782ef066646a431c92948c63168467a86312ac61d746788cf710ba339ca5a8359110e162a318c00f2ac61684767875d19e20aec3188cd30a061f9489b9053030e0d6424186810d0a1cec05f8019242a429c9ff4631aac61d74678812705de33dc67a85130d061dbc42e8ce70bea1f4444385890e52120c92b8631230d221e007863890bb1d8c3b294d08d071d8c3ae8cf10eca1dd435894d119cd049e00781810d0648e409394448fa3169423f822523de16323e7c58513111f2e3ae83c929e6130497347c999a24fa4672478784de1cee0079367298e00c2341c1812a1e06e497045df93be4dc434189da8487003c20b94d90312090a29bc7610e264cfc8434491801e45e2158c2630561123e3599068876f1abc38343b58072032c4e143a3801e049ca17418b8efa1c0205bc24d27f102d642e8dd4801f514c00740b3878a0fc2055c70d0e2a4c02031c4f91d2d01861a087812621017e35c9172801f003c49d405d8f02434200ec5a11dc1003e4d3856f13c2003c1a0856b003a53149b694990212280ca5389c713de266c6c6401d8ac2003c1a0856b0ade2784501801d128604244e989710ea6236478689c6803b25f4007834107461584501940b0ad600742c989d30b4a248c4e389b70f3e1244224402789f227a2012c77f1dc10076007805f003a0ed42b0856f016602dc2e58537004a05744a1830503161c9c2c5401d801e0d0402f806100ba0074013877500c6508430c822e80c705741db405f801e0d042ef856100c602cc2b780b70b96278402f825b1c7e003c3bf888680c7003c05a80ab003a009c247405f80c23d7c065806300be0174aba448f8782123c17045df8bbe15842b789e1001e02dc059805d0b960d0471085cf1cb1177e2b0856f0a6e02dc059802502ba059c4a1830503161c9c2e5858a8bbb37ac70a8dd31caa08d472c43b7801e02d4055801d076e0b8477091f28a6f003c1a083a28933498c9ce448f9dc208ba1d1c00f00be01741008e5685bb01fc14842398b4218020f6c5a3249907a64239464825f05b4488412d8d7e462a048c4bb0855014e3998052801f225c19c800e80a71a6435f8e94801f269c2b589c70122047444b8053001e0af4055806300ba0074013822f1c1e199435a81670126027c38540539322003c0298937058e2542029c99105960b3c493401b8d421e1c3b6400f801e25844b880911406225c0b38737132204742b785610e9e238c4238053073e0dcc00d89d280a726441b2801b26ee25da00dc7370e9e236443d89e10b2a1bac05a80ab09f2412c6c682dd007e26443a788d7110a27840c6801b00ba12647cf84ff0a6e07b408787c90fa21f3c3ef88770f564ab4a6a80691c2639342c28e4e801f02444b88897132208e40078345023a24e40b3805306d6249a029c9911c5e238c423839f06e64ddc494400f847202444b880b501560b940c6889700362644030805f00ba0474007823b1e2238c4773812d006e043c3e7856f02ce1eac4f08f5d03da01a2007c0b501560b9427c873d031a225c00d899100a604bc3a9856f02ce236446b88e313c221ec44288470b2a49dc28c803f091e08dc2ee81e9019e003c03441e986f607a41d145dd807e018c02f805d1c9637fc096810f26f60f92007c7a50f4e4274087800f09fe16dc44e448f80c6018402e8f831c623d74065823389764802097c11d112e0d1405a80ab05ca063400d806100be01742b78167025e3c447188f5d1dce04b401b80cb0f9504be05a80ab05ca006c031805f00ba04bc6ff8ed71e163c7c01b80cb00d23c843d2846110a20f9478e412f846e08cc4f080b501560b940c6801b1322) (ReplayFast.packedGroup 6 0x30941b58b489b430bfca0a4d9f99ca31dc7088bee9b331c8c39392349b2b0774915400f801e4f7a4e4c00f1391364e0078e0695bb003c9d14a5d801e4d9a501c00f270127fe00791cc93fb003c8b749f9801e41aa41ec00f10790466007811893df003c82e49e1801e476a17cc00f05f1276e007904293a7003c71c4969801e25a218ac00f06290c4e007831281f7003c07d478d801e1e324e8c00f27c1273e00794568de7003c37943b1801e0ec2014c00f0051273600792989397003ca604139801e04e24e3c00f28b12716007953c9387003c91749b9801e49524dbc00f29ad26ae00794d2934f003ca1349a1801e39c21dfc00f077d266e0078adc8f23003c3c8437f801e0dfa4c8c00f237d25f6007942c92f7003c7c94977801e4f8a4b8c00f24312586007922292b7003c9974951801e4cda4a5c00f229924ee00792d29273003c9514937801e376a498c00f2421081e0078206924f003c8dd4923801e417a48dc00f203d02fe00780be8063003c0184913801e400245cc00f200d20865108a5d06de2d7a3f3c6a90d422dfa3e5c2c722bd1c4634e955a8dd340b432a46e78b3a166c53946cb84ca3a12303c73509f24be43a788d910f627a4303904a8c63179c7ea851513d1170679b871125f115e635b90688a930bb441c45378b360fbc4dc870f0e22449a24dd1831bf51046354869b16f9095e12b898e8667099445f42598e6e4be212bd3631151091e27c8fc6824f0d9c1b28b5e8157003c3ae956319e2091c09382570156140c2d1841104b206241998485243200c4137835d0eba33c412381272ac6096412b80ab0b461abc0c085c115010cce00781890b461abc2818411234e362c1378031121e1bdca3e4259801e558c12381270eba33c412b80ab0b46140c208858f090a48641b1800f0eba33c4ab18247024e095c05585a30a06163c24184850bea104490c8729207e2e0c66586eb0ebe09bc3448537284e00c45408f0f01ca01fc6ca8da91b3e369426482a70d9607243f388b884af003c2fa847f239617b4137825726ce123c20786f7225d095e007847f0bea472c137849b20a2103c1fe953c8157049c44383330b4e2a04665875d19e2049c2fa82472ac602ac2bc857f234e5104137826d06b60d645c18f0f287201fc6cf825920061d0412b8bf3251a18c212cc5a10eba33c409385f52ac615d4ac892450a922fcc12c86319b260c2c6cc40ab99a61d7467881270bea091c35795630ec61c3431892570cc62bec67b80ab0e9e042447189891286211c1b8834117061a06a328c7c8c631d7467881270bea091c3579563234e362c2c886d3131255bc2a095548667049c4439563024e1d746788ccb06660624489956303022a040b682470eba33c4357923118fa334c3b185890b6a2e0c3008cdf03d6429493389a08667558c12381270eba33c4357923118fa17d4386858f24ae198c57d8cf70e9e238c4238b8326fa5192121c40d0485049eab183330c62488400781270d021d7467884852ac60ccc0c4826f20a600c2340d563066606043ae8cf1024e44dc12385b51502168c357923118fa1d8c386926f083a337c67b81eb1cf918c6ab181811502091c09385a30eba33c435785c1a46231f43b2837124de107466f8cf703d64d0a199d56313121d7467881270b461f94ab182470d5e48c429b83630e4a0bd4199868e8a6f1f940f285a30a06163c24186af246209b41aa868b0a6e4cf41ca45378c0247aa093c75d19e2091c093847f223a33b42d28ce70d5e41441f1841d0a6e33da24dc00f29b2062491d847f0d5e0d644b4869123760a860448916824f339c209812719a6332c1f786811245049e0078cd319ce332c1f78413048e1d746789563054214242e08b83024e16842d39445150201fc6d08575008e41ca093d5630eba33c412385c10a121c8c35781270b02447434686d30dd247aa093ccd319960fbc093849b15011706391858706b2468a24dcccb0ec61c543b0858d08d62e0c03f92e50935049eab1875d024e33c2150ccd319ce332c38986310b42170418688a711020a842b18cd88c631d7467882470d5e180420e85c08b8b01fc6d045c199a6339c66583ef048e1d74678956319ee14dc2ba8ced0bf61d443a28ebe848f003cab1875d19e218c42e085030b46091c20885c50dce12142c292228dcf003c28185a30bea10448d38d8b0b1e09bc136952109ae062401886e70c860ffc1f045df85f6159e137835c8823104481542478b82140c3ae8cf12ac6339c2b3923b29b2062412385df0f96124402383a8848f003c123840d1bbd159e67a8ccb0ace139466f4787812e4cac02385288d034f74ab145678b82159c67385df8d0233d22e2c5c10b4618c43ae8cf12ac63b3c91090530f0d170600786310eba33c4ab185c50bea170423f91cb0bbe09bc111840f07fa4d9c018818929b117062e088328f9f04fc89445c58b8218c4ab188330b8a1f3c2c189888f9f558c3ae8cf10b8220cc67a8ce70b8a1a0431887cb0e3a536435992212a4220823e5d4d908fe472c2f6826d2872135c39f86e68bbf52b4a0045c58eba33c4359847f0b4a558c767923b0e46472c137873b20a2012c48b45c1801e33d43ae8cf10b42177c2e285c30b82246c35885f5242a31f43e7847f239617b46e489c91706188481490510596022c6e583fd1b86)) (q (ReplayFast.packedGroup 6 0x281e80c8a0b06d6281a516cb6b145a0dac5344b6b86da0dbc5b551db83124eea894c2fd225147367288c6297fb2f045fe51c9a006306a7b2cf651e13012478451bf86de2d728dec35703ba46ee9348304a30f0d9c61651798a02225a8b9cc030b36302a8b7d56b0b36300c64583731895457e5f1859b17c1453668b859b1a7130168a68bf90b3630128a6c5970b2a2fd2893cca90b2a3262882c1d5077a07942a94e039c062dca5e9ce03269e2dca598cbd306d60d945984bd397a60d9c599505da0ba16642cf8bf8a1d3434454f859b152143462ce859f1a053be677c859d0b36297a7accf59180a166451d4a878b3a166c54350b38efe15e2734c36d1cd1402e11589aa9cd30dac51a44cb8996402a655ce691ed232aa854c04d0061429634f8d70a0df420c88248b9a6aa22e2835c3872441417e38b8608a0bb28e42cb8a3e9a53445c5524ce187de322a659d3c317321a7c69a4c838eba2ad2508ca1117ea167c51d4a118b3a166c51c4a0f9422167450743198e8a0c62550d53f154234a2621c1eb21f52f06355869d17812ff668c8bfd171a320c8008c4296f732cc34f8b6a8c9316c40958e350f220bfc44b815b0c91244e11589128a0f141c44b4b7596f62dd434e8b7c96f71a7c3558cc6882310445bd869f19c1410e07b92648277060c09d503186de2da2815cb8b0b2e2eb2813cc5b0b2e310261acc3506ca0dac5ac4c3596de0d9c61a501fa73a357c6528c171766400462f45c1a03617025bfd01f19de1a7c5bf501f8d321a945be4a8d8b3a166c546501b8e2a146280cc36f06da2afa807c59d0b2a2aa27acc59d1eb1401e1b48367140d40161b2836b16a5400e6588d71177e319c800c26520cd3ff63c6864c92ef0d041c38991041625da7e3c77f07760ef40fe89229f3f05740b083bc9f271d7c3ae8b569f070ff4aa44f6f849a0cb27a6c049009a06ea5e1cf4d17853db63af875d18653d9635a840300653d8e52e85889ebb11a4a7193a72b0e12b4058808e9e9b1a643528bc09e731d746c04f21805a274a57ec37128c9284657e859f1421283e2cd8a0e9e3f02e405682e09af31d745954b0b963216545854bc39af21a7c5e14f1da8522b42788c5f30e8e0bb4115822d15b93c362fa941c9e17464c7a642d5a5ee0b5236cc273055237e2127c7470db2093c3264f09811e4354a284ef193f215d2773c22b13a53b7e198879d065d3b5e85485ca9d8f0dac1b68a2a985f2da41b38c2e98632dac1b38c309d7f393c9394ea78d4e52a274bca5d0b21386635488b490d321a470c836906de2d1a740c02f004608ba73ec7010ee61622738c59f19f539ae5e2836718d533063af8cc09cb3052c1954e5785b61c2a72acaad177e01fc68b4e4f815a4e7a726c6af0da21c02725c5030e5138fe8f6846882af055c1964e3986d62d42718d3b7060938be35b929e9c530f3c8cc4e218b96077c2c740898b4a245c2c4808914b9207e30b864d09a65242258c4ab103e12c270cc36d10d1385e3b987710e0538560f280be9bff1d7c6ff4e138bf64cf2704c6ab1c11383e084933a82c71d1c15682af02c5381e12694748c9305fc3244df594ba1bca6f8c75d1ae133063ae8c64987f0e2c05f4aa1aa7e16745504a7586da5412526c50b13a11b9e3738a75198124365268a8119ce33d43508bf30e6e24340558c3f25f2164c2cc859f19be332c90a86b3261633c261fca4d150229e61b78b82949b11241779387121b29345f980ab19ce33d45408c7d0d420db412c85990b3a243466f4a4d88920bbc0c093dd24ca0794341939c8893112467b46318b424852303c36f1f9111265f986310c0e29e461f89f91502339c39b877f19a6167422486970d4e41a4665460794f21fb43038bf3149a15a46f847fd8ffa37d2303ca79149a1fb45f986071be32a0463e8e1719bd181e5f98a4d0e5602ac61f8ce719a62a042ce86070abe336253cca7913f237c26ffc3671f9137c653c863117e61cdc6738cd30efe126c2bc8cca9bbf12143464a798fda2fcc53c8c3f18fa0d942d887531cf623640f3882d20de0d3253ccbf30c6202ac61f8ce719a631f41b28a7919be1d4c2ca88d91f922e0a53cc5ad0efa0d94055926319e21a6c12c859b237a332a318ccf70c6227e43f68bf30e6e37c461f8ddf0c621d3c46c8a79105a0d3467a8a8118fa48b40c98e1094f315a453c4df18c6227e45f986311bbe30fc09587ed1be137ee3c190189be31cdc2d8874f11b220b41a6816d036a079c73d8c7c9bd75394a384ddf8c6230fc1b289f918f9376e3c093128c6333dc61f8ddb1be2377c6738cf50d4202ac5f98cd30e6e126c3a792f9199623642ca8cdf0f02123c3188cf09bbf376c3f68cf517e631f43a988e3108e0e7c1658b829bb730fc1b38b8299c730fc1b48a808fcf1f9ca778ce29bb31b6c36e80be97bf06546e647ed99b62f7c66d87ed1849367e36d935b099a481266dcc3f06e62fca374c6e9240931de8f18ffc987b53a40074809901226a224cc5b1093122be19c8c3c8cf7227c457867a987b04948404a79949a30f463b8a7919b62fbc1b981eb1b3d375608383a90061374e6e9859f0b3233126e9ca770b2e29ca108c5690421370e14e80989b833704246848b1d8537067eb84931d8d02d605a848b092637626d7c2951ef936a609589429b4b0994a834127824e) (q (ReplayFast.packedGroup 6 0xc245164a658d3e2dec1848b5e94c74e9c35a926f0a0f2994013875d0e6e1cac3a788d911be235c4568885274e141c8d08a631cd24be434f8b6f143e2d8c5af879f06120f8c8508b7a98eb31d4649936d15c9141e0928e350a0e1d7470192f89c6b02a4831450796c202a620585050a0e02a2701c86905de411c2d18189193f38d444b4c9b824a327c64d8e02993f07b41f18fd5193d380e3ae8f6925f1326e8188a6d8ed24f02532d3a7004e15ac53691a10e6e1d3c46f88ad11b21d7499f88c114ca4dec9d48a2d1cc6139452f4a6da3421cdc3ae8a6d191b39a497c4a6d8cca2d847318f6494171d749894711941629b49d48a68804f009c2d68203274e04740da8711185705fc643861b1855321e7c188968e231cdc01393a70ade1d340898c8d0e221d74643930d191532360138203023a4ddc7014c2b8d7205fc85b88968e2315a464c40279952009c9d3873727561d746158711260a1d340898b6e9857009c9d3873727561d340898b47a73a407c27381268e231d3463a811309ce325a013d3a70e6e4eac3a788d90e56009c6478c9b09f21c446408e63194217ac4f4939d18591c465a3875d0e212d1e9ce8501a30e2d9a013d3a70e6e4eac3a788d90eba1cac2808e6318563264982869f16f64e745b28027168d30ae9ce8e028a031cdc9d5875d0a0230ac5b0930498571d74646945f18fd14069d3873727564edc9ce8c2b273a309c3b5874f11b221ec82583e3045a14044e1924909ca407a9dbd39d25c930ae615836716c90aae1558304a7574e9c08f89130b6245e671a9178a74f4c2c65849138816244a9cfd39f17394e8e565944d164f51949d5839e95972b2c5938adf059652029cfd46506e631429c0c6b926fb0ff485b5355a62a4d524eec69f278124764ee921d12392b9e1cf80d30d861b0456cc37b2311094632d8250957f2b9c5728abf15b20d9c982501f992e481480f5315a62a0ffc3c84a95952a47ba9bdc75d0e56282c5739313157d4db62f5823b084e18a255ec36506d62af29b3c66502254d8e0be8d9513c14d6e84894e524414d56095941526290bf617e8910a69f1664a2e4cfd99fa165c6964b6f8d3e1a645b74b8989ce2e225b0c69f0d3a2d828e6d39d239a2eda80fc75d16de407c34f9304a67f4be4a9d869f16dd321e34c869d190d30a6614826516c5299e8188cab2a0a299a8f7d1ef25f1309e5b08367184d1706355859b07d21702184c4f90e6e0c2299bc76b06da0dac8258a26a5c31a7c34e8b36969f4ae4a2e8365169d445e1b6836b144939be9709116861317ac73784270c520c2429c532f86da0dac50d4a6396ca298c64d93138d3e54da988c8211ba62dd497c49a5934a2d5a1d4c43917190bf60c7942285571c9c1d4413b85fa04ea0b1c2ab02c524363a6890ca613035498447a18e661e82845c0c321150e9e38683a683e7034c0f948ed819623b205bc5ff016d491e2d39246a5eb0ab497a516b8b4a45aa280c02d0a013e0e2fb8f82a3371cac9f6422986aa08a28a2c3212335141628291448f831cb43e047c5819a1f1222fc6a908bd0b4e2cf82d2a60b165497c530181de55fa97ec4d72aa905be0e4816e9ed719647b543a78ec20e9a3dfc5a50f7d4bc606895ae80b3071402c41f3838a07ca921c2ed248543c62cd90f0981b2fdc2cb8c0ca5670dbc5ce4a4f949e0da49594a4f949e0d9c51252e7a5ce0dbc1b38a54a5cf2d5c1b48a2ea5cb4a645b18367185128de51b836f166529964338a64a5c32d941b78a62986729845b68367186529861b5836516ad091e52f824723fa126c480cb6306de2982123c6050ed60dac1b68a271202091c5124a5fa5a6297c1b78b60a5a70dac1b68a229cd339a453892a986de2dca951d2a316da0dbc53552a386d60db4517529f86ca312a94cc36518ad366638f8d98a49b1d14392924d12f91e5eac986a92b1d145639585e71faa14543cb4c17982e16546045267992e302469f8b9f2002314a92accf119ce4f6c66c524d887a1952922c50913a148e66968599153148d669c859d1559430e18190c30c1d48be6b185951a8548ae69c85951ab5327e5338599193d48a650d85991679304e5fd859718250ea61788119075225f2911c2cb289a0e7a90ccd432a0a2ad288bcc8d2a0a298a694d1171a52167c685500798224be2504d00714120dbc55e521195620dbc5e34a53a422294c1b78b52a4230d9c1b48a2aa40b4e7461a51efa73a30ba62dca530b32316a18cc31925e24bf2697cd4318ae32647288ba2922704aca89822d122534ae1b8938f0519295e5cf8e5118a529165228ab1146229b47288a5684a34bf418c82b90456094267fc3e30f3d303e0b681a29547303c2ca859d1545303e6958599152d2a365468a990b362a2a546c59d0b3e33f2286ca8d0a192a9e609859914812a6e5538a9b0b3234ba553c5950b3a2a9a2c6c7350e6e303a286ccff0b3e2a6a1cad2212ae60e52013c5eb004d060e0c381830b1a1c9ca3c4183830e163a0a2d47924c9041e17e850d028a060c0834c3184160b6cada4b019602284a5aacc3106d60d945aa4b0180fe2c02802c3bb077a07e44914c4f989e166c6204c2fa00a30ba54acc9f0b2a3242543ca871529346634f8d18a3db1c9417882f31ebb256c9244e718e3a05a6415856102d23d7254ace71152940c6763903114cd) (ReplayFast.packedGroup 6 0xc6601383190ab61d7439b874f11b24c2c5338c908633009c2af80270ab61d7439b930b19562a52184c8bd23750bf632d8318824f049c2af8026848f14041b28e38824f009c3ae8737024e39a42ad8a8318b5049e09380270eba4e742ad850705fa2dac093939d004e156c28382fd048e1d4c46b88250a561a7c95392e322222d2c56182e92a120c245fe8e8b0a41091e3ae869d048e09642cb8b972002313217ec74d06ca0dac94f8b5109ca0bf461a43098ea62364416869f16960dcc4889423268e3b8a123c75d0d3a166c12c41278eba1cdc5b0812720c63232093cb61004e1d7439b855b0e9e236409392f9048e31fc2cb8c8e824f1cdc9ce875d004e156c5b093a7157e1d3c46f88ad0e9a309c17e920527522d5412884e3024d0bf62b08112848f1cac45b93050b3632020b4c4392215009e013816906f60bf412383090b3a1dac2e687370e9e238c42388df0722236440a8a35156e4fac92585f123162484573430986f6091c17e85b70e6e009c3a788e3108e236440a8a9f1746351c3b3876b0be20b2c0cf8290848f0bf412381690efa0c221d4c7370e9e23644168d2e8613164c77042fd848e0dec0b485b70e6e009c3a788d910f620b418483a90b561ae4214869f0d3225345d48a31209649dc1f1810905fa2d641778775208e0884946912908f6225a214c75d0e6e4be495c836d14690ea639b875d222210a42b786288613091c1bd81690b6e009c2b784390e6e1d3c46b888511be22b446c887b0eba10a4314869f0d3a2dd45c3904b06120f8c85083a88c531cdc3a788d910f64be495c8a7525a628849988a2688534b8c88b92f8848f0dec39b8027048e442c4a286290b6e10a24a2c75d0e6e4be49858ec6848f05a421c837b0b6e091c39b8e27150d091e1bd81690b6e1cdc01384390eba33e412346298b3a389c55644298e6e389c69c437b82d2080c2d6811d036a10a4615816904060dec98590028853009c39b874f11b220b40b48203023a16b40da816d122216dc47188470eba1d34214856f0226444431489450ed62b6c53282cf22de0e7a4a2c7370e9e236443d8b4f25f24b9494f9331024d18a60b4842904060474901822d012602bc90f93ff244110a601387370e9e23644168169040604742d681b502da24442db84290c52389c6274629804e1cdc3a788d9105a05a4101811d0b5a06d40b68911085225242db875d0c52251497c49498d361a746204945985e126c94f46298e6e1d74809929925f110a69ba816886f704749bb41698b6e1cdc013874f11b220b40b4837b10d218a452890011222508c21481930b2a28a2314c7370e9e23643ae92f90d3e10a44a289490d3e2e943148b50929307aca118b5c928b1a7c50e8a270c5313e433b4429969a28945b28b9686f716dc0b4837b201e1cdc3a788d90e562e8c54f8a0b1a650dee17780270b6e25140b48ac50d72122439b874f11b221ec3ae8e6925f254ec34f8ba3208e05b41bd904b08520f8c5188c4723490dee39b874f11c2226c46c87e91292289c5d281a103d652148ae810d268639cc25e80c706f62dea214c7370eba4be434f86b90c0a12243a788d7110a237c456880711b221ec82583e3214228d46238ac7175e17ac11d83091ff618a412f82cd08520f9a623c7370e9e23643f4915d00fa00ca5a4c19314492b1656287370eba4c2c76393e725f12b1639b8ac48cef1cdc3958676958b389c5504169928a1d345af86b902d237ea549c12d27522a4c2ca8ac6952704b49d48ac482d31ae40898e63080647b4332874b045a05a24f4ce63169125162db80270eba1cdc4a28a83152621a44f492f89527009c2db8a93128a2a0c39b874f11b221ec3ae8c4718b746c497c4c4785de0db41b5911725a628a4513933726620f8c988822d208e06244e1924909ca28c24a2c5b7004e1d749ce894513d22daea12825893d31cdc3a788d90e561a7c34e92e3170e2d2c27c8677a0ce19dc4f44945804e0dac1b2939d16b9091e4a2824725f1141e67c875d0e6e4e74985850723dd29b64d39363006116de2b485b6928b33e476392f88b6f049453680a90b6d19261b990e68b6f009c39b8a6d0c922dac3ae85b7128a4be434f869d254e288c5b28b4a928b29b432490588b6f009c39b874f11b229b43248b6b11c2226c3f4875d05de411c0b6905925f21a7c34e92a714462e1c4a281eb22ba52140d09343007603242db85b916f70de484c4b6b824a21a41779047251a168c8948c9e96272c4c34f9083175a2d4c5b2c1eb28452c4e3ae825916ca316a536d30b27ce009c5af8a6d26161d7412c8b651626316a57ecafd24412d963ae872b20020dcc5d68ef314552c4e39b874f11c6211c829880b155a48849a78371175a4a6c5894a9396be009c53687370eba4c2c6848a9325f129b61b68a6d15592d7e39b8e27273a472256cc0d315b12b9634e8e5e94cb29942cd8b9126ee40046234a65a6ee499a531c59b1a4925d6745904a8a0f409c800902a804f1cdc013850712ea15a43ae874f11b22dbc5388c9925525412388c71116de1d745319505118240649d48b6a94c7325c64993a915c925d639b8a630a0e4e9c2b7874f11b2009c53290a107c6326464e887b12ea29c2532c7370e9e23643ae8a7114ca2d9434f8e6e94cb1cdc3a788d7110a237c456875d18ea167453292f91042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c46c88e3105a211c13f831904b20c4462e8bb106e610a41a543118e6e1d3c471884706222ad40f590fb28462b7a188cb570cee28ba13fc2ef04fe411a054c125015109fe35c850084eb009c12392a30e6e09d43a788d911c620b44238311063209644d292a706e60d2c1d0839f03d609fc51743198e6e1d3c47188470ebe3e4c52a8c5d03d643ec56f43118e6e009c13a874f11c6211c46c87e9048e0bbc18c92a7208e05b41888a2f171e12548ae43118d560c4454543198e6e009c13a874f11c6211c46c8815048e4a8c5e58319154a2c5c6859465058e01fc695431985de1cdc3a788e3108e23643f49047156a05b4188c1eb22ba43ec5804275848e009c5358b6d190a01fc3088ca3254605a439b874f25f2236443d8275192a17042728c79196e08b433280971b4d09d6092905303da025c1ff8ded1b4d091e013874d02d21cdc08e939d1866064c123874f11c6211c13a837b15962c9c1b98b5718ba174487d42758b2645e428a4247994616542cb8c95122632120c9c027273a30cc0b4874d0e6e064c3a788e3108e091c1bd93a2848f1cdc3a788e3108e235c41288d9105a4e740c6824704b22694174837312220d2ca4d839f06220a5410a827f04d24c044084247a73a3fd20c9c027273a30cc0b4874d0e6e2db47b692f90c221a941bd8cb682d3009c0c98247254609d4555831902d110a613f839e863316742b48d3482d305a46f8825884eb009c123819300a610a413a85b70ad21b2c2ce83188b6f009c123871088534a8c39b874f11c6211c46c881502d218a421485690b6e519416393968b6f284c2ce8b08885328bc2ce8569173905a60b48cf8848f064c39b80530e9e238c42388d9105a009c10185ad023a480c0da816d1222091c5dc8c65163e41f457e424780a61cdc3a788d9105a04740c982030b5a06d40b68911240601f440a8027273a16da0c9c73700a61d3c4718847004e091c0c98aab177235640f590fb163d064e95187370e9e238c42388d7104a236441684290f821c4448a82e906e624441a5949b07420c4483c819301de28bc0b894650fc63d5c3fe491594aa166462e47c18d5241bc5d88b5703d639ea388d2a30c531cdc97d4429a5461cdc3a788d9114209d476e87630b2610a491c8a750b2a2a92214d06d0a06430a13ac6a91795091e39b80530e9e238c42388d9105a009c08e939d14c2091c6328cc117720dcc488834b25820e7c0b6827f03ce4be42c981b4848f009c029939d14c2047439b874f11c6211c46c882d048e16cc13a84290ece1d8c31486cb0b2a31741b9891122ea4b02365c7370e9e238c423939f161118a65d89305173910a60138053273a298439b92fb0ec210a213ac7370e9e236445083a708521d9c13a8e868b6f2d5c9968ade88531cdc3a788d904a62f2a123d39d14c21cdc3a788d9114233e4214824725f2145667e859b0b2a342a123c7130ebe091c622442999f2047439b81ed07c64b0a1d4c74f11b2236c45087c08633009c55a424798a20c346324127a91e2362079c18118a1014e65d8027804e157c0798027024e10a42ad85150e6e0c643a788e3108e2364416875d00a621a431486cb048e1a6453a93051451091e4348a4516b219dc5d940538ab61cdc3a788e3108e23643ae82ef048e0ea434c8a7527d63a5402986c10d8616dc98283a5073e245448c8ad88b6f0dac5168a291cc6139c51043a98e6e1d74490869f179d091e39b874f11be0e44456875d222e253449082591526142c55140f3804e157c09380270852156c28a873706321d3c46c882d0a561d749ce83a901e61a6438887370e9e237c456836506d6091c55e93a909ce27a45aa43a9a73a0ea2079d39d031a1cdc3a788d7104a23642db869f01e62d62490ca9b11824be2388d305239916de39b874f11b220b43ae920514ae4c1462f8e511765043608680848a2b1cdc18c874f11c6211c013852b0ab614542db88690abe18a4365958d1c222edc39b874f11ae209446c875d260a07ac0798a1c8d9728945cb8b4d0cef07aca4946298e6e1d3c46c882d0eba1a7c7288a5104b116de09384290e9a0dea079c82d06e62444a1181bf105a1cdc17489110cee0c4407991128a2b049c39b8319004e1d749ce855f0a2a403c73492f90d3e2edc39b875d25f21a7c177874f11c6211c470889b11b21fa4244904702da28d40f59485034245741d081d1021a03241bc89572b1114569ce855f0ab61cdc3ae91171a66145497c869f174514562cc8a9e8a0f010471944298632009c3ae873708522d7c2af88690ab6141c97c869b1625141e39b874f11b220b446b875d1542294417483731222394428a8b491c2110a69ce855f08521a6c9f344298ab61d749858ec71542096218cc0270ab610a418c850716de21a43ae873725f2148664c859d14e10c662148319004e156c28382ef0e6e1d3c46c88df115a1c44285c7450be634c4394850b112d141e2148027024e1cdc2ad843923421d7473492f90d3e2dca280c189190e225c30d90b68853009c2af874d024e0c641bd8b6f004e4e742ad875d0e6e2afc3a788d9102a10a4280930516ce30b43658ca48a03009c093855b0e9a0c649ce837b0eba1cdc5b78abf0e9e237c4568c35048e4ea45a38e63196910a65b18c9725ca30a4742437b845a1ae40898e63080619948f68e711bc1) (ReplayFast.packedGroup 6 0x43cc6bb431189f2355a184c5711b09029e0538cf71ad2139c6c2420789c2348a053c77b0682029ca6294df05da1d0c463815d02a20f04198821925e618bc3a182ed15b9029e0538aa9014e2adc2738a80814f029c1a0877b040e38ec7cf8889077641cc18283090e4e1c948478311055e3984372859086233a94816914b0b21081e1a093250cb21cfc3bd820720e60bbc41b8117024205743c683c10e52435482390e51e7615f493884ad0d75081e214950106f60d048de873f0ef6081c08b812102ba0f043c68311205a11041ec85908623423c32a4207885254041bd8341237a1cfc18287270e4a0c7c8168590814f1dec1a08423014e4d5c18882071c763e7c1dd90731dee43541848ecb032a3d52188c3411fd9081e0538423040e41cc177812102d1081e1a093570852111c7f18cdf06820ccc188815f040d0cce1a08165040f114472e40a78ef60d04053907305de04840ae815f02a23e7c82390e502d2108c4b1902d0b0a00520b4c757032619b2053c4230ef60d04199820702d238ec44483bb0612055410582e1017a0a4c27384ed088e24247968f551fc6029c7f5416986660d04214844702d24c8c390830502ba057c28ac151002905a62148447068246f419984230cda16dc28a81fd02ba05540b2820b075624248488ef71cba24e40b48fbd1e923e447f5803709be073c3e2420786661dec1a086110e421d5c182815d02be05447cf8429040d18463bd83410eb619b42db81650416186c67a861107760b8405e84470a01184621484470a2916de3bd8341023d14561a081650c3614064f593831c1910a605e90d886671dec1a0928b06f638ec7cf88890b960c1405e87210eb60ccc336437b83ca38dc8f5433386820574105830506261c9c39282f32822225a188c77b1112091c1e04275862209d218cc2af0dc50c462b98d82851b301c584823b1a7509d665d81a11b05091e4a191bd21aa3a820d0c56d0ac61dec1a081a1264a4c8c2b88721060a05740af81511f3e0f0415682e10162393c103c4470029068667881a10ae209fc2b182071aaa35b469f83ed1c4621fc4528899178d081e2738d4b1a5a356435083ed274a388a0d0c1a119e1068e1a094c505da08ac0a88f9f28c60cc20d0c5710ef618640d08d5f235e41a468e41a189ce138c8348d0a8327184c1158adc82d33cb43768f1a823f0f0468383bc821b1794772410b944a167c5c24053840e1f6a013d2970f1a271a00ec027003a307a013c0270abe042c029801d021a05a2085c1690b26042c0138203023a06d461581690342166c013875511c6211c46f839111b220540c6819300a6173400e915f166e047c5ff41a182d2009c3aa88e3108e237c1c888d9102a06340c980530b9a00745f18c09023e2ce20c9c16900a6042c013801d0e9a15bc0898439142105a60b4875d003a09d40c98b41200d064e00e802700a605a421c82750eba4b840c98e7917ca28f472f8bf683271d745f18bf515ca28ea0b4c10b004e1d7400e874d040616b408e81b50ade044c5a0945d03022cc208fc76b24960b2c8c585f1073e1b0c36080d3038625bc8c4410b804e157c085410d98161674524410b803a306c08f85e70ece304480840538ad2009e0858053004e00743a680a91eb24e741bd8c17021a205c097c8db0ea90436086859517ce2cf41998bd8821b2ce45f1833317ad042e00e875511b2014c0858aa713ba48a2085c81511424e744c78be915a62cfc3e58bda80a70074013811f00a602a4244875d0e9a1d54a2e88d911ae2384471869f0d322d043f4887b110a226c4238b39166624fc4a08b3d06f6286c55d81eb290a0e941d085b5097a074406a82c1113a44c43d8810b021a2cec0b692dc821b07ac0d0810d0345042e93b904b021611343c98538823f04bc00e875d28ba1a6c60d405380a609d2013c01d004e05a42c98c0520ba047c8bc4169825e00743ae92e128b904be00e812f04e9009e00e8027180a41742ad811f181a1cd40f683e31faa304a013c75d003a009ca2e8169003a064c1234275a65e28da123c24706da28fc51c8a410a6e28ea123cbe717c22fa429b8be2832705a400e80270ab600740c9836d147a4b145204193a3fa326a0b4c12f003a009c3ae945c825f0074029d39d1661009e34d869d17f500760138169003a04bc02987370e9e236405487630ece1dac90c40538e6e0074029874f11c6211c0b4812f0ed6091c013874d040604741bd9377274504be00e8247004e1cdc0c9874f11b220b40978569151904be2c98203023a09d409781b484eb080c2b49377188a166c6284193990a166c2b48c94803b009c39b80530e9e238c423801d03264a8c5e582752446360213ac2df22a61cdc3a788e3108e237c1c888db0e5622d479c8d7913ee27ec2f8918b0596519425f837106f2542c910883b0bb21b3c079c23b1b61007600e8439048d007639b80530e9e238c42388d9102a236c013872b01e64a8c00e9111116a1d7c5e58d2118da2ad46c0807f05960a349c8839e803b091c3be801d02d103ce39b80530e9e236443d882d048e05a4013874d040616b408e855f0ad206d40b6856f1222044c888827506d64ae405580f30b824ddc6224275971e2e745d3933116f9091e0b48027048e09d469480a904ff48e42ca859d154909d60138247254605a439b827500a6)) (q (ReplayFast.packedGroup 6 0x2b48da8575242a08ce2ea8014841f02ac5068af115822bbc3978e0882f705a4086805f0682250c02681170922025c8cd953924fa1f1411282bd082611b4055890d14fe33247048b8082d3043402f83411286013408b8491012e4c9444482dd070a04e4117802f088a0d0404b810d11120e1416e894305c215c472785148033006434741398d6244bc17086c10162372204bc341012d02d61778762812f025c3e0810d1286057404b8659111205a416e4097821a0bbc02f86750ce619b41a186210bf61cfc4a195390e52013441b922120d60d8c93e94ed0b060e1484887d102ba3cec287809705ba1a548cc82e11c0a03042808139016a332a09cc13902f63f641198fde82f724ac0bd92011fba42347b9417b9ee23f5c7618fa7091a370a09cc1391f323e749f98fa0827324ac09c92011ec242347cd41399f2a3c549748f96823f0ad4138410d821a04e40bd952e821b0d0409c817b00be15d48908ddb259a04342fa86b124ae469a086c13902f615d43c081a3009a042402f91210826047c117802f088a11b405587e70dce04346a9820e87bb1244347411f8f02068c02685fb22ce08bc017811f0e8e46721d7c46d089105ee1a19323067e1c84182815d0b6d04e60bd81392a5d0dee1ee862a82731dec0bd837b06860eec02f81390456184c30c9057075e1a3c34984d113f904e61bd805f0cda17ec3bd83430776082c0ae94c502710dee02f80e1259a10c433980e102ba0dea218d1c729690deea629071211e1c948e394b50d2a547433642dd86861dec1e0417b868205ec1e0877b0f8905ee966834100be05ec33986710aea469c115878113fe047a0bdc3410ef622243ab81690cb2231c08f40a7809e106202fc05f014e0d043bf8676814f017c053817b05af0d043bf83050e4213f4a9781a38682068c1de417b82ba017c3bf950302f60b5c02f877f2a0605ec0538341077a10c42f081e50b86248a16bc6f50c610a368cc864323c505ee0a8805f0efe0d041de950305b6411402680a70aea4c940bd8cf1051a4b3c4938014851b1c04783822f005e111435b8963266600520bdc05f0efe0d04053932526461c7c123902d259e4a2473e40a78682017c3bf8677014e0d040bd854884ff030c0658ea882f7017c37e80a702f615d20a7d5d3029d068630d891482f7168491840a7814e33c402f865d0cc60d040bd877f078205748f98023088a41c46d0850082f7029c02f86630cba0d040bd907123e6368401184450a0233c20bdc05f0ae2029c331865d009a08bc48a802f088a33c4331804d045e00bc23a865d25e61bf40d08757118e0a340bd92310af620f20bdc72f009a08bc0178301021211d486a827f095a48c441e8cf909ee15f428d904711023fd497388e8814f017c331857106821dfc3ab8475118e0b74839907123e61c9c01180a707820eeca5e837b085219142c84067819a096c16b911f00cd029e02f865d0cc60d0416e91f30046111402490711b4241cc3ab88c70efe209423a82bd0dfa1be445c92311f8e222425b8155297a029c2808611123224847e98ec11f9a394c7e580c302f5248648c830b1e4a380474e8bdf1e0924667c38eaf1c662f7c7a048119f9e3ca41858f8c8c232cd45f7825717a9029e28085a519a6029c27c8cd512aa330a16ec34100be1dfc3ab86630cba01340ae8301045e2454a81802f043e1bf486a82dd2462411c2be872885bb111415e80330e5213dc28080a7199a30ec12b8b7680bf017c1a082dd204a376a16ec05f0aea09d61a086ba834318446fb4061a21e4be202fc34100be20441f1805104ea2454115806114f633bc66b8ccf15ea2df45bf859d1356412c164836f1f0621fc663881905b90186408834104ea06842ba8ddb00c20ab417080b1241a091a48ad3d70831068602f81a084eb204402f83990c3653d413a48119022017c678891386820c22408c8110e9a1f04a7a48c78682531417694e102a20cc245cd5d32161209684790910775204602f839904e9058e31b883880bf017c0b183410e9a1ff681285488f8b0d042a4cddb0ae9083e67192f882c70d0402f874d0aea376c03082ad05c2083c0d1904506021f140b180ad0f02194c94992bd0b0a258a0b1c5490682017c3a68575041e01840d181171bb60ab417087c5045a225c05890450456058c21184470ffa0f444b147fd88461f2e236833386663fb23e2c54900be1d343e0c5750c3218c23b1c74715b9152602f874d2a5e017ca7a83410e9a15d46ed8061055a068c026822f22ce00bc3b18419088a11b492a41638e8e058c2a482e12526241a086ccd119d633940868cc88ec708bc170802f043e02c4949923c8e2302bc05680df072e4d72372d1e3206a20e22a4c2ed0a92478c81a46cb910e4a52360c9cb07a208ac20c46bb8ef619de7bd930683470c148a2816a827342448f98023085204e470f41698cda08ac11682ad05c226ac01680ad07561dec3ab81a3029205ac18081688c23114c2288f9489db114c7584005806e00d40024333921233d218fc0cb03e90c46391871f11710c2672d84531fb50aae29383fb0555091e72d84511fc1046608c8304814f332c8788ce680bf029c2b88cf70682083c6ed80610ae20c2418882bd00be3bec6a48ab91aae091c08484f90a3621fc40c86991a4e2f441b782dc8623352455c859d0622) (q (ReplayFast.packedGroup 6 0x4c8a033c3011b420bc41178049211e1c8439282ef00ce025402e856302d20172033c05f0682019c339866d1d4a471c102936480cf4c8c1d7405f80be157c02e405f80ba158c02e805f281e017c033805c80bf03ec4fc805f0682068c92f81d512860c140a784ad009245ac4be41d58682013492f81d5079e402c88141d5868212b411082d68347017c07d834100ba068c4a1830505e6151c29f816b297a4b720d1c05d01f6013418085a106020134117821f2b2105a60d18e9e81f7017c85980fa8273186c33740fb81f60d04338813900a201341168943075d04e607d8671068204e402f830505e6321c338834104e904e607d867100be04e408b8c86827327e407d86711d02106423682e081f7017c859805d0e8a0d0409c8305009a03ec115821f043250d209cc05f05e60bbc9d0867322d6225a07dc30101f6045c4e840b5855611b202fc05f00ba503c02e805f00cf0bb4a6f94c527960d2408b82190061017e02e856300be0af4033834113f204e4338899f03aa250c18292cd05e602d492f814f012a469c8fb831903fa19c418440b5a59a267c33882bd02d208b48fb81dd0d82469c18c80b503fb083c4b18ce9264e2fc20eed1f70ce244bc23690210665075602f813900ce27e41a0805d009a0c040ea8117012a270cac841d5809a19c408b816923ee40840ea86c11b1602d419941d582d219c489787ca82d3104c24e413980be019c1a0805d0e8a04e4182908f0e4a05a432693a103471354157834100ba151c0b580e103fa02fa0b4c341060a017486a908f0ce6186c116924d0c66471c056820b117a14047508a7314ee139453e413980ba04e42f9804d060208ac2be413993f2017c15e80670ce6181c2098912812b47dc09c405f93f2019c1a0805f12860254338899d2842068c54180ab0ba902d63388246812b01741a0805f060a019c4fc8943016a08b44be843d012a06842808832816b19cc209816880bf019c05a8341024219c44ce942100be0c0408b805d13862becac8824680bf068c02f40b580ce017408b812106021d143c689d10afa246c10c86730a7a194204ac43d2741019e02e856300ba019c3a4940f062a231a033c77f0682017404a8067077a02d421f843b02ba250c18282f3029e225c3378168816b02543bf834100ce0ef402e85c702ba0c14393872121d9019e04a80bb00ce01741a0927b128602d421f84cd09aa10ec08b88970cde0f748fd40b580ba02542e3834100ce025405d927b128602d41d584d90df2145205ac34100ce017404a80bb24f6250c16c804d05de42441d589f90efe133c26881170d8202d40ea86530afe3b84337851483ab0b6c822828d0c7d02d63a2878d0ca9025603382db05b20d0405f81d5012a3f1c4a190b0812b0d047e3809500ce0b6416d80bf00ba26440f281dd016a553209cce81088502d628483d7016a40fca7b409580ce0b6416d80bf13f20d0402e8fc703ca0774aa6834100ba1dfc16c82db017e142404a804d0e621c744c881170d8204e47fa850116ea338c67b8cdf260a334a09cd2cd0d5e498c34786f908da04e20a7c05110c902d675d875124bd02560ea91051276154a033c77f06820f04033815d2989019e3bf8341078227e41dd81d7016a0e5c15d87070d6a104c1a080b50efe0f041dd820b00ba10a40eb839705761c1c35a8449012a0adc14991bd0dd614ac1cc815d02aa0a5c280853f00ce033c0a784ed097a08d47058f40846b3b5478a82351e050a5e3b9829722e2177214bc6af1d76140205ac77f016a0f02033c005096a0a5c033445f80fe117a303c0ab121a339453f8cc917021cb4704460386de01fca2445e18c5a56422eacaf915e62bbc57b8a09221116de2fd857c8b4308ac2f9857d9a6229340184549a4be4d7c6c5449d8cde11b448684808347068c27084e71605068e58c84e315fd017e4868af880bb068c1a086bb0682068c02f8ef1204a01720d1c05f093a1dec0d1449d80be3bc43c081a2890333cc66484e519b910c608984128347080408e81a280bf27e402f43dd8ee61dfc38043858da244746f58750867f167c30342e1921a33da16ec80b0ea104360868e3284ef09cc13b80af017202f44db42d7a1aa42ea13ac943048e112208cc97d023105a61848448829f38f42298f9880bf017c13a83410ff904e6224912f28f61274a1940978ea252d4337405f812e05a416b81170242017c3578139041607f41d8814e8273025c0b482d7022e04841a0877f00be1abc1e083bd05b604e40a786d30da2111c17082dd0d820ec44bb912f08da0e2c22442e192ee4b3216ed1a3234e180c117414f87ba202c2488c8728d904e604b877f068205a416b8301022e017c9318f51067e053c16e813900290b76357870082d3017c04b81692a5e0b72146c3410d5e1be41ee821b1016252c14689aa85bb0d043bf86af03460f041de804d022e1be41ee821b259a202c4d58977051b12046c5416982d2082c0fe815d0d5e41c4839872507621a3c96686e082d3198c3bf86af05ba068c37c804d022e202c1ee410d88a23e2204bc097021a0d0405ac15d1285025e04b810d00be0d044a1804d022e124405a8169225e05ee1e7889682d340b417795390d2a04e614692ce816b04340b487c500be0d044a1804d022e124404b817b04561ac489786c1234e09b409c82e1016a) (ReplayFast.packedGroup 6 0x1822003c6bd000d096623f86b30a06155c200913729b2077c76b42178c0a085c12c8a210dde297c76d8a0c9443181467c9059147a533a377c9f90c0a1bbc10b83a7144228fa48ac91500b9288602e80fb122b1dfc48a46ef842e28844fc86ee94431da47ab8a368ddf48dc10b82591a1e3b6c3778d02941b4164a67421784b2085c3539059067f39a4a67421784b2085c4fc86a7067e1c3c3a788d91142183c1f78d4709ca34ca4f4cbcb06de2ad219fc6a709d5085e4f48a0d074e3a1c39882170e9e179c46c8ab5067e2f2a506c25920b2283475a930b1449284636b84371da527a63bf86af121e23f42c986a704b23d5ca6789e9149e05043a882dd868254e212cc3a71442096407d8569147d09665088a2114be0e9c00e8edb18062a4412c90d11eae346c82982dc942327e450880fb14420e9c51fcc03152243a45ca873706de4be251bcb8d06de2a22508ca3700ba288411c8a3d299e15945084a3d95220dbc5ca4a1194224c2c5464a378d2e18c2510ca3314421a9c51b8565121a0fac30788a511be1d3c2719402946f1a9c87494cf05560fbc30788a511be1d3c8ff8737265d2886519801d0d5e49bc51990e91cd228824f5c2bd13d528ce2b7805c94532a7c1b78ba2944f4acc54c4a2594920dbc5a2469388d6098c349451f87de147a511c07f2659288635394ce943b167ca6743a98e560ea4387870d2235042e085859b0b3a288a17cc6b105f1286e17792ae8b43197c2d045058a0a37521dac0550769006e454801a89970a9c2654a1381a6432217cc0bd25d90bde17b82f888f306fc23c4a0d9ac614dc6a149fd8d4e1a8469249f7a8f2172a4f5c3411bb527a629b849b0e6e30624eec3ef07d6334a3cac29b0f290836038820c93a3140c4e343e98b360fa44d646a38d462e524dbc3bf1ec5051e0a386409363032487b49ad8e56252c46c874f0e1a4b5a4a5c87b129520a605e8828934b1dc42c4499f94c6351a19ac9ad0669092e12580188d471aac3518bce881310241fc89a692df1d7c571495f83d631ca09fc13f0e95255623f85ed2b5649ca4a5d01b116d25262cf8efc928b1dd40dd82030f0525061b38bce927f1f445a2492b8efa5562491d1930e0d248654886ab146918a635386a9166d0da61b491bf14b51846314875f0c224be2314c62917b9246e62086ab16a50da61b383691469246602e856f1505062e35786d10cbe062a48ac65f1c99244e0e78e40920334f469c89a9174523a619888c782a24cea1efc77107bd14662ce85189173434c96a48ab86da3bca374c5fb0dd1222608b90a885170b2414547118d4a1c4233dc67b131d219613680be90c7169c0bf811a906f012404943c1823a08041a083c126ca20ce02482e68f931f2463447fd9dd6347a3f3c2c71da11f463a988ab27511f2e391868c8f930fbc4af47c584561f0237cc6f9159a1aac58147c193863d723b1c4271d111c461648e948df31a943518ac28deb2acc2cc8d608c8b19145378369186d1aee5198599176907de0fb8cf68d2b008404742d985b21f2233bc72d2235194e19980308ca32f2490d8bbc8c8b0db41b28a5889230ec4347433394ba0cca1c3cedb070d05a624881690061190e73b94770b15189e018848512d1184e2488ddf0061184638782348c0f178c17045dd8bca189a2eac4d71b91154e80791c2869724442a9834a8b8f317c2ca8c528b431b442fd8ec48aa7098c0b6898c870f345c3558bbe851b0a341c38b708a9b497c89b9467257e4a221c3c28d070d145e61c82e917d905160c081450d0514562d68a6c8a1f1d3c46c92f91f921a845e744eda43e0e5226cc59f00fe26c225ad25f22761a3202fc05f179a1a845de443b890210ea256c5fb23ca4b2c349449d8d421aa4518448186ce0dac61b447d8302169c21fc50f090a163a21ec0bd1cfd10ee5ad836516e110ce1d5859526ae48ba1f0c8cb10c63cdc452851682d315340b443dd98c632a41b98c18877b01b412343afa53e309a1d5cd471c4a350a1c3c36d14650c6618c86a70d522e12199c48507c10b6e1eb84331b910b6616c82db1a6d0c665cc86ab19f50bce12c8c1a85e3296c625807f16b90b8635991cb023e1a3216dc3e907da345216cc3eb07da340216bcff909010aae88b8900852f162c2c887731eb61912146c36f06d629ba13ac75f18dd083e177897d0a9a083a11ac72d20a9083e392816912f907f68b5803083bb09c400c41d59cb20ee20d1c36718d905a623e91ca829f50ec2c54141952e0dbc5cd41358ebe319a07dc0fb0d4a1a8c3508b8a81f703ec5dd86ab1a2503ee35386a91721019e1c3898880bf1a943548d7280bb0d0402f805d00ce0256036834880cf017c7bd91630e22057c4a1405f80ce362402f406780be0d0402e806701f6044c331809481f7017c9c4805d0ac6017c100805f0682019c3c8802301f60ee41e0876f0ee204749b28d95072e02bc9be809281f7017c1a080670f22008c01680fb190e0474173936481f7017c1a080670f22008c02e80fb060a423c30c8671249a0abc09a936481f7047402f406780be4e1c033805f068201741778201023a05ac1dc83c1013e05042a18049072e25f40578fc1013711ec049406780be4e1c0338e8100be0d043bf82ef060225f4024809b08524c0a04dc77f1246026c802406780be019c9c340958e82)))) (q (q (ReplayFast.packedGroup 6 0x6ce0d98c671eae31aa0d9cedb1235046e0218665086244bc10d811b08124b343438704823710c402186650d6a086c897895b07f24a1415486d302361dc43858833126e0e8c0d9411b8cca44bc08d895a85531c043b8811a80870edc089821b00864a1421882a9076e202c0268049037206cc3b886af075e477c38343af8da219ba021c43105520edc02186d11d31010e1db81130daa126421886af076e202c0288043009a01248299247259a1c1c370809f1b1211240b389550f2e0f74ac9956b0b2a0fb427083af07c125567e584531ca51b5621886af0daa1a3440546d5876e044a24cc3b7022616b424c42a9855218fe2d6877d1dc2126640582031e9911b60dc880a88634e7489c42a985520edc35b821b0db21a346f1880a8553086c36c84310daa0aa4382443184361b642188771076e044c4058f4d0efe419438286d3134110c61db8611273a52fc24c86af086244bc31f953912aa010c88e805d1d021c2c380906526be11b42ba815b0a5627747bc8f331cda23b47f949558d5e1a243804611843609c496691390daa1abc38143b78c2201743bb821b2b4641ec13891390daa0eda308c0af20f64b2a247c48f0809125e2d286b312a9123e2d3847f091e543c0c187230c210be68d382f925950a4639686ab1142205445b8899092e0a42255d02d27fa12aa3b4c5fb0ed1076e0ed8a8885ab18cc96740c7818e4a92125d2f704960b52544c4b9091623d24ebc44d13ad2a0e3e988510a5e131cabb819894ff15849464a7d8b323fda4eecce713ba332a156c35d055a0e5253dc0ad117929de35c900894e329c427084e3176529c65c48b9080331ac400c45f7a102013411585f706fd29be32c875a8ca7194c163907e8ca72b241658b2085b70b6c32949c3845a045c4e1861f0456299c3294a6d98f6332453f8a6d1701248e22392cf124529b61638e0894d328a48404a678cb6538c33282db2baa362a532d2f728c60d722fbc7230bee051e3a4897b028e00c2531cd5125f1298635c85f512a9296e3589406906b098c80640198bea0062343d0150d0e20d4a1844338d7a29542194a59880a088a52bd2db268a0bd42fa933c94ab17d42f64a518d4a4bfc9c243fd87fa103c4bd4a4f8e8e1d8432f824e8ecf08643b34a3f947e293c75a8b28949f2bac1b68a16949b43ac1954a458ac20172521c6af07621c02520c72d1d4d28fe58d8599142d28f66a085951ac128de58d8595161927b63a3875113da532a1f0c72d07c128b63af8b5c94531d0c7988151144128962b9805c94430bb476f4a0d9ad216546a443e187c21c4c38a8fc30c1127a669383ef1a910b5e4ee93b8840f0b5c6b2820719e5272691d85ed044a536472781df139107de0fb8d7c925351bc58e4901976e16545d147bf85ea009a3b4cdd92541124635784908ecf50ac97987068ec302f415d84410ca91c362fd83848ddf148400e86b3042e1814346880b098a08ba287c5b30a1d1a362d9808d1c39184635990290d1a472c04589c88bab17543464405891e1c8c202450fa77a045428746078efe498c2d983c08bbf169c855873a8baf0b6c19945218c0a085c2908201823a0d0410083c123e61dc47a64521842e18140be45178caa116c326417d823a0d0410093bd23e504560be811503690b6e21a82da8a1f1374950826f0061123e23f9400880b16cc23f85ed2a1e06040c1892884b3463ca748028846b1aa411a42178ec2096410b84050a1e1d3400e85fb0d66169423f85ed044a123c8f281830db609bc3c180bf0bae0222287c5170e1a143a28bc761003a10142fd8259042e17b411291f50d7a098c608874f11b2237c41683910c0e145c1a58ae30bbe31ba28bc82d10d232f45388c390a2e48b41a8852102da4d82303cc2117da2b5c2efc6a126d1143e3b082590e9e237c1c888d9105a228410b801d080a17ec11282630bda1af4434850f0c0e50642ef86ef0696296c2ce86108ddf32f4576871116e5177e6108bed23162d12202c2590e9a085c3b0801d080a1e0c24744058ec2096491b8217003a16ac3a788d911421acc4aa8e690a1e178c927860884b31d8400e821708fe44743b386ef042e1d8400e86b32556414420285a508fe0f8c12c92370e9e236441688a10c0a49cc9ff87690f7e0d2c7348901201e0ea43548b5d0bbe27123dfc2170ec2007412c91a10f7e08fc51683a88f7f1d843548b728ed348dc3a788d911421d843df47678ec2007410b847f223a48dc3a788d911421d9c50689a914591d9e4f48761003a085c23f86050e9a44743378e2f246e1d3c46f88ad144a2b445db8bc50ec2007410b8a210ece28d474881eb0d7a1da4a504a258ec22dca506c47f0c0a1d3488e866f1c5e1d3c471884711b222843548a0d14422abc5928c431ab92886927823e941b1aa44d483a714d24c7c65049e98ec2007410b847f0c0a1d3488e866f1c5e48dc3a788d911421efe3df8b45246e1d3c471884711b2228456b89a921f6290c0f58c148f7f2fac4d48b3284b3159412c4243848641423b4c5b5288d1d86519870d1c4e1d82386c70f0e1a1cdc5a28c1914922894354859904691d864fc876113d2085c3b0876b14521da49278e2c8ec328cc3df850f074e4be48078a9f263e34ca287c7610ece143a3dfd0b3042d1bbe2d586008c0f16bc281847f0f7e465c1f1802b0c0e) (ReplayFast.packedGroup 6 0x12f406085bf02fe015471980710a8e26621cbc7191f1505fe7c7849f089602c41cb809d05aa18cc7c385470a7e05fc92f8f131f1a037c06b80dd1f16370442280571f023abc7af877b0f62212402c915b052a19d48b28f7c872f127c06080b11f221e8c7c6882f1f0e475c1e7920d23b218842f086370a56151c29e8f13039e0e5c7c080db01c23abc7af85cf0d923ba4027924c8d93065c8579496872f015c7c68f91018202b405782bd0dda1b24757804b01b225c44bd8f5f072e0ee47c28ead09951b267c886ed05363e3402b84bf018202c403a934d0996224c7c286c90cea08a499482a925bd20be3d18f8d097e03042298e3301be035c06e8f811d5e3d7c37684930ef6173c9fa47a3897e127c22580c1137e546c7c38f8b08a601ec2458e3302ca037c06b81591ebe3e047578f130ef60a6c02b81c12199127e22580c1021a3e2406f80d701ba016c25d844d1f023abc7af8f871f1e01d42a987b3093e3e4414d8808893f016c25d80dd1ebe035c75785530f6221243d980450f46127c7c6882f1c563e2a417c0df1f0203747af80d71d5e01d49788f8501821ef47be8295101344340e087c982b23c4a24fc0dd1ebe071424f47bd8d1208a42c0862b26b11e8e244848d1f161e5e1e887bc8aa701143bd848d1f160f442a9477b8a621db60af8ee8893f011406b8eaf00ea03747af80df1f0212ec02d80c10eda3e2c1e8815f02b23ba4789819701ce154c3da87b10f6e1f5c97887f511ba06647c281ef060e127c7c645538c36154a3b6c0d71d5e123406e8f5f02be05647748f13032e00ec29880e70f1d1dae4058f7c8e3306442c28f408cc309f42e3d0391ef916568a18e32810b0214041827d031a4b647be4553882e3644244840f8a623ba20bfce33021a114c8eb8f86811b12ec06784ef10e221543d495e6804b05fc2e389010cc209942ca840f2a0e0b1c0128553161500962078307004a023400e8a368aa7509435b94cd0aa519862ca840f060e0094046801d284a154c33093b31479171e2ca8553011a4e742078307004a0074a1285c727661c622cac553011a4e743b6840f0dd6154c480808d273a0c1c012801d071e05fc16583732a0e099451e82df06970d147d8417f804a449a046d4250aa610140464169a766378a046d4250d66154c2c9834b08fe05fc915808d02d10d2e2079425004a240423f876b223a1db48938595069620bc45189a88ed71db48cf840f284a0094480876b224e0b2c1b987a3069512ce3bb9316881f12cc20745959aba165469e476d98c6165462b4433908226a2012d425004a10ca17cc47f05f100960128e6300b900964948025086705f42a940258b2600948cf8593004a10cc3b68901093204bc462476d941a1db42a9877b07811e2e16488088edb154c2c992710d7205f2330cd3f0b2a357a0b4c169043613121a1c3430cc2017238ccc550b2a3182259cd890aa505fe0bf851129b11016202939c881f302c2ca8c18811b023420784b28e071a9495a939120191bee6de951e8c4f062431346e98312321a370c57b070649f4a62833725ee47440ea46d580861d42347ce632a451a362718b948d0f186c209463585de0e52156c2ef0559154631a85508cd31ea48a144c9832a03a403b805b09920a6c3c546538a46106231fc079238918a648288ee8417082c6c94205840a02fa2bdd27d066e15eca9c45d58baa16222bdd27d04de1ac42fa8d1100ba53141bf80f712b6270a294d0a5177d147602e801c89331a949c24431868a36a2204c15112850f8639f8a6e857317cc32c873f233a26ec05e82b90882390a1efccd9125e33b46738cf119ee17949e943dd94d219b21dbc65d09f90ebe2d6860087471144002431d8ca632b457482c916d10a5e3a7873319d904fe18e82970d6a399c09f87052682134424386d10a3a014492d87770ee2221c4e7858b0a821d2a18ec6b51cce3b9a14bc6b51cce3b9c09f925b0eee0a5c38286b51cce134424386d1268214742c382a90e96156c92b4297827e1c1435a8e6709a2121c368925b0eee4d0428e8587055215843a54005800a01a209fc13f0afe161435a8e67052e3b3c44b42978d6a399c966813f0afe22eca5a8487075e1dd209fc13f0d6a399c39185f526660f7c14b413f87461bec35a8e6709a2121c726890f24ae22ec2bd851d00a2225c01589cf23da04fc444947e827f03d4182831d068a04fa1d1c6b51cce1c041d183af8efe464a1d1c4870bea44bc347805112c24b321c2c6b512550d4e966870285531ca4817810313950966065806e84ab1ad43bb86631d0506ce5d681eb16d1062e1b59016813f027c6c4811b8a42007204fc09f0a0617ec3a3890a813f17ec04f87510da20e14a72818b0b42532c948871f0e0a0954966409f8c0a1bbc88e86d10ea2539432f86af0b6204ac93193550ab6059c374809f0e3e096429440438436010c08d86b70d1a202c6f086650bea1b6208dc04304c6046c405804d00920e8c32f86690c7e10c42d3924720a606e447e816d1b120d4c617959303660aa41a7923713790d4e1d7835303661c64174862909d50ebe8cd8d0d25b610ec1548c490f9231521a9d3fb11b206cc416835106a60d9cac743a38746046c405804d0092491a1d1c21b04e24b346fc41b3836631c2154c75f23363434935843b0eda20c41a882e91845)) (q (ReplayFast.packedGroup 6 0x20c71583968167450c3d3884d0f4a214401a84bb092637348f891550a6213c4059819d033e1a94031426980d600240bf80c101ae38cc0b18f87009609a403480371f1e3ba42308527034109a6004806b1f12035c71980d91ebe11a40b18f8701b63e0425d817f018202c43d287ad0f5e208c43b826909e213d424485cd05aa508447891eb1f0911a62958543085f23b478942d58b9a2144025846102fe1e5c7c58e4f0a5652e2134c851001201ac06b80d902c63e1c7af80db1f0238cc7c484bb00b605fc37586ed1f223e3c230823d1f0a46a4310862b2266148c92c8f8a847b0dc41cd92f10772260a0b1c0d91ebe036c7c080d71c663e2425d805b02fe030405880af0072058c90080690c421e943d787a9109221dc11e86eb0dda3e448d486e31f0a19d40e195ad22b63df43448f8a847b03647af80db1f0212ec02d817f018253547c585851e8201dc0df92f1014a4a947c28f910f7a3df20b1c0d707c6036c0bf846928422bea035c009016201ac7c740c78b9a393a035c53f08b6058c94440098162002402c8f891f1e116c03582d5088e366481b406b88b6151429e8c7680b302b405780b11f1a173c7af89311d5e0374719803501c23e040bf80591f1601ac24484e50926031c7c38f9107a20a6c243823d26fe37b4a0f423d89263e1c7c0827d00fe3df4028821b1016177c30d94210e0a2852035c0591f1602b405780b10b9e3d7c4988eaf01ba38cc0708f81097a01ac13e8f7d2072487c7c8867505361bb447b918510e901ae05680af0162173c7af89311d5e0374719803500aa03847c084bd02fe030446487b50f7621543d488770cf6450427886eb058642642dc9155085e3e1c310861b08c219b202cc5cf1ebe03847c080ad015e02c44988eaf01ba38cc25e83c9091a01647f4823d0f610166246817f018202bc13e8f7d243e19d4238886110921ea44369141059213c2004cf8d097a05fc0358f8900123abc02c8f5f01ba03847198f81006a02147c5848d001a26c415f8dee810b037471980e11f02021425e817f0182031c277886f0f66198446440c781c23e0406e8e33097a05fc0588489092616fc7c38f7d07a2121c33a80c70cd2203a063c27d052a0f4402d82690426272c23280c70396073c7a080fd1e2511963d48ded0cf50dee0a58f1280b301d402d84bd02fe03040e2837b00b2432c436859509de38cc244848d09263e2c7c380451f1e11943cb437b810a12f424f8e3301be3e0414a8f7d06f621bc42f85c71f160f24246846e8b8f02bc81145bf8912124c95d83d11f0d0dee0bf80c109de13d4244848d0dd63e3c1bd8f8a893f071424f40859f2202147c080e11ebe071406f849f1c6516560bf866881331e948a1408580ea016c0bf829b0dda4c2450988711ebe1ea406e8594801301ac7c4805b1f1a05fc06d80d91f023d7c0048f8b00f602147c8829b0dda284a042cf8b079203647af80db1f02035c719805b1f1a05fc35e8099010a3e1a04cc0391512122c438886f0132213c42f82950b7d02167c5807b01b23d7c0e280db1f02035c719805b02fe171c7be82950f32021450945c78096202c207c61b1f1d021631086eb2b55002606c8f5f038a036c7c0805b097a05fc06080090f4a1ebc3d4885110ee4a9420784ef26123df41e1848925763e42004c0d91ebe071406d8f8100b612f40bf80c1010a13bc27a930909121bac7c78f9106f63df4952800910aa103a1bdd2bb06f6261a004c0d91ebe035c719817f001244b2207c17f01b63e049848f91097a030427a86eb01ae38cc46786212b55021606c8f5f01ae38cc0bf80c10b8e000a035cf8d010a103c7c5806b1d5e171e06d8f8105360a542e38f9080d73e3425e817f0d921ed43dd87a910ee01ac7c080df0b291b267c68085081e3e2c1eb86c91c66037c06e8f811ebe0a6c14a8f911efa4aec24485310b4a3ba4a8a821b21511b26051849f897a127c2f0c7a50b7b222c2de449f82fe450a207c4bd02fe127c438886f0f52213c42f87b3081e3e0406d80df0b2a3aba207c17f05360a547c88f7d0bc23abc246821b0dbe3e1c04e80510cf638cc06e86c9081e3d7a364c0b1079e11640188443207e18f4a0b467ba83e45022f0c0d71c663e3c7c8817f013a3e1c01c848b078e16fe8ad867b07e5127e0bf80c109de12342458eaf1f0e036c7c0829b06b102167c684bd00023abc06b80db01b23e040358e331ebe05fc060800380aa21c443687a900b2000c034406b82fe030427a93090dd63e447c786332b5500067c684bd02fe0304058807500023c4c02b81cf113a1f1c436889509de124c7c385bb0a564832000c0751f1a12f40bf80c1016202bc0008f5f01ba573c7198f8100aa00d424f90bf02a63d047c2808500d637bc3d7849310ee3e1c98483599f2202747c7408581fa38cc01a8f8102fe0304a0f91430f4e1ebc3d98877010a4c241ac449f806a05fc06087a510da01ac2779309283e0d662498f91013a3e1a006ce33006a01547c08075097a05fc06080af091a26c4277827d10da3df485f815325963d041ac8f84800301d47c684bd02fe02bc24f852b0b7e212402c80550002003471980df1f0217847c5848d136211c413e8675243e3df22f0c0551c6601c481645bf82fe03043d2886d09de124c2468f871f1640b422c94f11c65127e7c681c500ea) (q (ReplayFast.packedGroup 6 0x223444887a90f6621cc8a08081059213d2038c0131f1a02c4295852f241a3e22023c493278a377201ec0131f1a07142e780c103e2004c7c681c50b9e12f42de87ee8053004c7c684bd001205fc06080d701b603647198f811ebe01542e78029007a3e141dc839b053207cc3f7823d02a615bc4c5403d838a451429585bb112a1fdc0f8402980263e3406c8f5f0b9e036c7c080d71c6605fc06080b11e2623ac3f987ef0fee1ea45418877280a07347c493091f0e475c3198f90802700240bf801303fe3d7c06380291f0e00f4719940500721e943d387df0f66038c7a080471bba437c0c88eae808f01c475781ff1ebe038c7a0818f1dd2011c00480291f0e00f40b18e33280a1e9442486df1f160f5c4be40e380523e1c01e8e33280a1e94424829480e300a47c381ff007a38cca0287a510923d7c38c8282807b00f40ff8f5f001202b406b8eaf01c600a47c380d71d5e00f4004801303fe3d7c0638ddd0f621f7c038914506ae3c4ca7d8f4080e3037c01e81ff02fe01c4081403d80523e1c0ff8f5f02fe063407f8f41043a037c06b8f811d5e3aac01e84931bba3efc3dd887722b23e443148f8507720e6c14c898518e6193c25d845d1f11087607f8f41031a00a47c38009002607fc7af80c702fe38cca0280391b9a1e9486f8eaf0fbe064606d8f8107363e148a2817101de3c4a07fc18d00523e1c004801303fe3d7c06387250e421c9c06080af01fe38cc02a94051b9a1ea475780db1f0250e42c28f7d1f1612e495240ff831a00a47c38009002607fc7af80c702fe030406f80d71f023abc2498ddd0f6e1eec3fa887722b23e4431491571f0900a60ff80291c66035c47781ff1ebe00a471980d71d5e03fc23180df002600240bf80c1015a02bc081914506ae3c4c7a091150aa63e3a081cf811ebe3e141dc913e81ff0024056818d01c7064445e8f40818f070c0e08f85228a3c4a032c8e71e8100a60ff8f5f01fe3c4c0e0806500aa002406089bf1f1212ec07180db1f0208743d492a51efa089c063807b00ee3e2c7a081030051031e004806503fe3d7c4df8f8901c6036c7c0805501fe3c4c0e084bb018208743d492a51efa089c0098727018e3e140528f9104524a1497e421d801205fc0608069006e0c02063c06503fe3d7c4df8f8901c6036c7c084bb01fe3c4c0e0805500260e6c97887ef018e0c7a07fc009002602b407f82ed029107fe0ff8f87016202bc49d8f81015a24c475780dd1c660024390872702fe0aa42468f8b07a216147a0821d11ca065477480f91079087600480af04fa3df410e805112e209c2154c17f001202bc880827d1efa0874177827083ff02c405780ad12623abc06e8e3300121c84393817f0182124c0ff8f411b9a065477480f9009a20f48c683c30c0a0f9a0ffc0ad015e02c44988eaf092624ec7c080dd1c6605fc880806b80121c943908727015e09f40ff40138a56004c7c3806b1c6650143d288510fa621248aa8f890a9e3c4c84b8f41052b1614141c6df1f1501ae035853f1f1101ae0098f8701ae3abc01e84930a564554429885f0f6601aa0ffd4391ef90736719817f2286096475780db2841004e00984bb1f1212fc1ac40138a5600240e6853f0a863e2478980131c6609a46f48f5f2076425c7a081ff06ad004e7c4800902fe030405780df01ba3e047af81c100260a547be822706aa09c20e6c52b00121c94390872702fe02c40578f8505063abc16a8f5f01ba24ec7198f81053202640e481cd1e823c4c2a78f8922861e9442894b905523e2a04cce3300aa01d40bf80c1113a0262180c3011dd10b567c2852b02fe03040e182691c66037c7c082990a7e150c7c480131e250a0e06b80d91c663d7c134c53f08d23e220f7c4571f1d067625c8f8a82e70534789406b81ae3abc06e819d1ebd0026004806b1f1209a4757817303de3e1c249817f05aa3d042c28f8b229e14ac14142d5892603747af847901d21db20f7c17301ba3d7c06f8f8104d23abc03a806b1f1212ec02d80090182011423181ef091212347c583d10b0a10547a08527037e3ba489e84c90fb23e443e185bf1b5d07be0b982691d5e01ac7c4800902fe07bc141c0dd1ebe12ec0bf80c11c9e1734277886f0f661dea0f7c463008a15042a1853b286e433c19890f90e5218548d684171b2214142ac8189089105ce1348eaf00d63e24004817f016238cc0718f5f02e63e3c1418f8703de3e2c6eb852b229d0a0e05880af1ebe24ec7c084bb006a16d40bf80c11b6a0f14141914105aa1ed43dd8855109e21dc8aa83e507e6456427887390bba49d496342d5816202bc49d8f810182232416489d710e221546eb852b22a90a0e01a87a70f5e1ecc42688771192020c1f984f109de0a0c53e41ef87a21184028861b1eee364432984171bae16142a194370a0905ce0588009015e01ac7c4826901c63d7c49d8f811c663abc0bf8489091a124c7c58f8707a21194244800904d23abc2468f8b09263e1c2c28f4129b6160405880af00d63e240718f5f12763e0425d805b1bae15042a187291e261a140e38de71f21038e7578e33006a12ec0bf80c103ce165407187b50fc61fcc4308871057a450c3d2817309de0314246819f9e8216147c5417380ea12ec02d80c11b6617440ce848d092a3e2c2c28f41032206fc0f78173113a0dd4a8f419d8182) (ReplayFast.packedGroup 6 0x244c27485cf09c2030c7af8eaf03564522062c44b205a14ac26680010912128475780c9097a030c789955d014d030e03a80291dd2000407381cf218205dc14987d51b261ecc2988f5e810b38cc059844b205a14ac0148ee9006e3d0406184890942029c75780c91e260654042808281870f443f291b28167112ca8d40a580523ba40ca80e90f4a1e9c3ef87b302e200a477481950002072c0e48f8d1f0a133c4a8893701650236068915680b314bc3e440359f1e44ac2e68f87006a023402c8e32811b06f47c385cd00523ba422e902d1f1601ec25c848b02ca3d7c0ac80d301423c4c75780570ff2063447591890fe21fdc42f887722b613cc33a86c30dd6520c7c840359f0e173401a805900e30594719405983b63e2c027c081205900d67c385cd1ebe013c01a8e32809f117481687c91f0e3e2c24584b900f6034c2e680291dd2000402b81c101423abc3fc818d11d646243f887f70526217c43b80bf22b613cc26a86c31f2100d60ed8f8b0ade40b2014c029011a00d405280711f0e013c29383cf00b2440ca4480f90b561ae4851954b0be634c2038c0a5011a057c7198071097a12e47c6951b1f1500d6000803521250236014815f1c6617347c480a5021a12ec06780711f0e149c0618489011a13bc31088710f523e3c8a18eaf095216ac30d92530cdd030e0388f87019e00d401485cd00024524a448eaf07a2450c7c587af091a57aa052c56f005101c601a80290b9a01c4a02912511e900d60528f87006a3abc0d78f5f035a3d040df80290b9a063406981f10fe61ea4a028e330fe21f84a7d8172814b00d475781af1ebe06b47a081bf00ee063401485cd01a607c43f987f70f5221dc0528f8900b612ec8c4815f1c66043412c80c309ea0b0c4198f8081871224250819d09dd02967c78527225500d6014818d0b9a02947c3815f1c6600d47af806f089604341e787911b2101be061914300de1eac7c687f528b502ce7be908b1f0100d60af80a51f0e013c0c68029035207ec1048f41006a0dea053c547021900d607781c71c66030c02a80751f1e00d43e980a7026612ec25c852b1f123e2c22b902c806b38cc01a80c30f621e94958808322863e2c244844b021a0f4493f902c814f071c3e987df113a4604956829306fa0c1c1a3838d1f0902960af818d1b9a38ca051d1430186473a04cc8510fa610ac00b813280df034c8a187a70f561ecc3fa92b1018a067a01ec1ef1f11000e0e280d310e221cc00187a90fea450c037831f1d5e0b0401e4085a412425a01ed0d51f0100a6014803d1f12020622d8f8e807b00a401e806b88c23e3a023c001014a0a647c889271f0900f60a88f1302ba3d7c0af8e330976034c014844b000236cc6da8f87007250141e292010f4a1e9c3d787a90fa61ecc43b80b31d5e00f47a081ad212500f6476852d0a66070402a80d300ee03bc8c0878905d617bc400884b104e545c187402980d600a402380810079011e0238f8700e3000424486cd09263aba01ec02900ba054478980710ac6336401e8cc512be29ca01ec0471f0e14ac04283c500790216092852b0242057c71980471f0e00e406580690f4e21343d288490052009408483f109f2146c43c8885010a3e248168f8b01323d0450d87dd1f1214ac7c685352516160c39891e9206e207a04cc8490fa646043ee873d0a6902160af8e33008e3e1c01c80cb00d21e944248a831f1a38ac7c5858508f63d04444807701de084c1da402982be38cc03880471f0e06340148dcd1d5d00a6014818d03ce00040d681b11e82021403b81bf19ea057c06980011c66015401c940521be1e943d583990fea07c426f889d05260b141728f80810b4cd420e4071808e3e1c092857502ba057c7af8e3300e21bac0408039019601a43d7887704d223cc7c64071808e3e1c092815f1c6600e40ae8f5f0196054478985750a560094084808100d21e943d387d3109a45fc46a801701e201c430283e707ea122428d888111c21d4c1034081808e00a47c340718ce63e3a023c08109120494038815d1ebe0544789815f1c66032c2ba80471f12043425d88ed0a5e3e3420780a707a60f541e88f8b241e272471581df1092172c43684d709e23e447528908810304943438f8e80e3011c7c4852b02be38cc0ae8151085e3d7a035c15d1ebd011e027812522060f3c20a8489008e3d0402c802b01ca03e407a8f1300d617cc69894170e7e15d2035c1c7079e497c2228443227615247c5852b017a12dc84b87d50fc2217c0ba8473068e09e49944059809e05ec8814047824a013c88180f702f500f67c483c7205a3e2a014c45302be38ca009c2af09a245a2006c0c92afa020a004c1551e2500060048001001a3d040098eaf032a0c02009c009001a3d0400080d91ebe063c180400d801200040c68a7a8003004c7c684bd02fe03040148eaf007a3d7c06e80e11c663e04000800d02aa3c4c02c94fb008e3d0202cc03500aa01d43f187d90f521edc3e19141057e0202023c0e11f020374719817f00d62392006c01300b23e247c680090396073c0e88f411e263e14190928e800300f47af80e101ba00a475780131f1a011c0518001001a3e240428f8a808f03040bf80131f1a12f40148eaf007a3d7c06e8e3301c23e0406b80471f0e00242dd852b00e23c4c8a28f850532026206bc035111e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3d4803f00063e2c0058f890982016c03d80131d5e012c01d8f1301ce0704098889d008e077c0f28f411f0a0df48bd403b9f1a00fc0098eaf0096005c01d8cd900163e240018f8b09820f240148ee9009e38cc01b80cb00d21e94428842d0e721ebc43b87a900b601ec0008db31b6a078c02381bf018e070c7a08f8501fa4a3449383271f22433c311803104261e1407580ed0e3613fa023c0031f1613041e48851085a016c03d8001113a0a4c02380bf1f02135c7c886c500de13c2027c0a5007f000c7c5800b1f1213041e48f87007e21bc3d3804f085a016c03d940501a6535471988090dd6188414986c524c23e42027c853007f000c9da8f8a8077002c7c480031f1600a401d8ee8802f01ac00b403b8a56150ca5c80991e25005e7c380031f163e3c233800d9c6650143d288490dbd002e0f38081005214fc4df84d308820f6400585a90069002e29f84d30882008c014800100e626040b540098cba12ca001c0291dd200247af8003001a3aba001c0091ebe013c7c681c500ca00247af804f1f1a173c25e805701a612942518489007e06340fa83990006005c43684f30dd6157c2b19176800701940048f5f009e3e342e784bd00163e240698489007640b4277845d000638ca027c00b1f1200247af80291dd2546c2c2844b010900fe0048f5f01a63e3402b85cf03e1002e0048f5f00523ba40058f8701423d0403b80e9037e063c01f80a3009e01c40008293017e07947c282a705463e44344869504e5028e01480090142019425181b4807f12ec02d80d3007e3b32050c585009f01940058f87089a12ec0048f5f01a612247c68057038a173c0f884ef031a21c40018855009e38ca038c47700cb00247af800b1f0e00a4774807100ca14ac29f85431f123c4c25d844d2372026681e9496810b11747a088e71c6501960328e33120601c400480290aed019601d807100123d7c0148ee90b0a0192038c0091ebe034c0058f871f1a12f40e285cf00ae07c40c689031c661784a02405780163e1c3f987ef0f52005ca028e3300ae3e2422e902c80af002c7c387f30f52501471988551f1a013e02c91548077002c7c3844b089a40b47c44009807600240278f888013015c004406f89120b9a02bc4bb008a002c7c381651c6650143d287d30f52033c02a800103323e342c283131e820a4c03b81c7219501160148ee901ce002201dc00b1f0e005c3d2940500e1005e295800b1f0e21443e991551f1214fc0598f8c801700a477480991d5e005c0688f89001603240cb81951ebe3d040b28e33021a00143d281551e262a0c061401380523ba4006c19700173e3c0058f8100ae38cc042805100523ba402280e91e82039c789861b001a239413e876a801b0144225810d014e0f3c8958445251a148c4f7400b80ae00a4774804501ce3c4c042800d0016112c08680a7079e47dc220400b80ae38cc042805100523ba402280e91e82039c789800b01ca0034064803b0002028c8a1848d0f523e2c1df858504363e347be84bd00de3d7c00992f51f223e140e8863e80af02940424045819200a4774803b008a38cc02b8f8b0f1e4ac202bc0451c66021406480291dd200ec03e801701a23e2488383a2808b021406480291dd2011423181651ebe056478980d71f1212ec06c8f8b07a2015c0e0803b0142427c24484fa80af003406485cf1f1a133c2c28f4100ae13842728cf480af015c0148ee900760004041864f02de0a4c70a8f8481b3032401d848d0f1e020a06bc08502ca3d7c0ac8f13038200a477489bf01b23e3406885cf1f16123405040859f0e37743da87cd1b9a38cc0148ee90076043c0148ee901ce1f22006c6eb019200a4774803b010a035c29580d91f1200347c38165002e3d7c0ac8f8b1e261234a4b92090105003625d800c81b303240148ee90076117429f85471f1a3c4c05980e70faa1ecc84e8ddd010604447c384890a2601148c840d7810a1bac06480291dd200ec06b8f8908ba40b47c5848d0972020c3d887bb109221dc27980d902ca26fc7af85cf1f19036622e902d1f161b7c7c340d78dd600a4774803b0976035c7c3800d8926113400640d7810a029600084632ab9021637580291dd200ec7198dcd1f0e02148a180a30f4a1ebc24687df10ee3e2c00b80d11f12035c7c685851e8244f40528f5e81af23cc54180091ebd034622a902c810b38cc6e68f870dd60324225810d010a0f3c4df8f8f1f163f9c7c692b1091a1ed43dd87d710ee13cc2e680b327fa1974062c3cf024615d2059c0291dd214ac2a3952d1e25026600084a12179005e03583d10a5600a47748017010a546c2a38f8d1e26073c0bb87d520761ecc3d591431c6601140b28f5f0ab6136c2984017802e38cc2ad8098802f03240598f89097600a4774803b0a5601a43d288510856005c0628f130a863e3403780d11ebd01be0148ee9032e173c03740d18a563e2405980c900523ba401d806909761e94428842b002e0024062cde92076425c0cc8f41018716147c64099a4b23abc05983d11f1212ec2958045082a12240148ee902ca05647af8f130a62070404c87b081670f4429580291dd2112c0868045213605942ad84151d5e3d7c0ac84890a623c4c3da87d7292d0216059844b00023e34061955d0109030e22584cd205a031429580291dd2000425e85471e26) (ReplayFast.packedGroup 6 0x1d3c46c88df102a0e44039c8bf0562462a038c2d10d260b4a037c3f9263501ae23f86b3095a169491f822d041e221c31586e90b1d01a61108a76807b267401e40658cca484a02dc5e70ced01662bd852080af140c920404f8cc64d9a024c6af06a652d2006c00d0af21df420285a5009e0124110847f0efe0bbc9e8808f015e13b2024c00d0b4a01249e8404f809e008401189d2809f0bbc0068579044211fc03485790efe16943be8405001a088423f804708f600c49e8807d00ae013c01287770de6162c0b693390672225c81789430e62042402d8059051a3ad46bb40598eba1d5471388d920620164531405b804a4a8c6c1875500ca4be446c8059a0de1fa40d2404f801a012e09281ec801b15e43be84050efe1ddc1f1800d0a06102c1fd840d0802090c023804f0de60074405828d268a49449108371009601646bb828d2436368c51f86bb03d222a202cc6f5206635ba027c579001a10341fd8503081610041218047006225c43bf87770cde1534027913708ee1bfc382955f00b2016c1ef83390169016e10f90d680b3202c156404f801a15e42d2877d081a10143bf86b700ae156c75f40478056476a006c0510af2013c3be802507c610142d2877f0eee011c767805b136e00bc02c821b043e186c4dc899b23360dc400e800c80b3011c02d804f0af21df4202877f0eee169476789b7005e0f8c10d861b00b101a62c39046808f013c2bc877d0efe1adc03485790efa16943bf805703061adc2029273016245c40c48e4f0a1202bc37b8777005e4e041e783f707aa19bc02387bf1f4901a62d280570306101493980b122e206247278971006201a410d89b880d310142d2927327fe4cf43a485f908c212c202bc47708f616140378068809f0144177804f005e3e0c117404f8d6e15e43bf877d00ae01ac284806f241e0624018807104de013a038c5a50af21df435b877f00ae01ac284806f241e06249229349080a1bfc93986b71e6a245a037c5090b9211fc23d858512e24bbc3a4926480d710147278051011e245c23b847b0b0a01a68f5896080af1694767805700a208644db405780b6169476785790efe015c28493490b1201a44e582ef0042491437f870506920ab2034c05b04361b6202dc5a50d6e11fc0279447030609bc04483b080af015c2bc877d07c610143bf877700a23a04405805993720dc48cd8025001a0194034805b00b2281ca2e40698eaa23644508069206228ac5b481b3268501a64c78bca80cb0e9c6f8405980b600940c580591db24a8c7ea903080b741bc659869f0d521e7c6a74059a5f2062c76c400d851a494432893450096062c00640578b4a3b3c643405593220d72027c6b708fe263426286910c4e061c15083b0809732e46578ca72435011e3a287410cdd011665f8d6903d62ae201fcc0309ca308201ec23b000100eea598625295e216201bd5a3055900d64ce80008053268c7b580512321005e22a8f6a80270b2c1b5839905be36e4381400d96521d7458d939d1de6285a005c341005a00ac4d5400391120c12000c01700063e2c0008f87006e0032000c013079e0004295844123324ff40058f5f008a055400984d31f1a00dc71980cf1f2212dc310802900aa000c7c5807b1e26073c01a8f810dda0a6c26587931f0a0c1c4a18428806b3e4400984d31f1a00dc71980cf0c4201540058f5f00063e2c03d91df1f0a132c37591f6800300a477480371c660154009800b1ebe000c7c5807b00023e3c04e8f91019e00d44df85471f1a3c4c05980e7039e1f5c903951705260a6c7c291dd1f0100d601a80131f1e03142b6912a806b004c7c7803b002615a401a403b8aaa44aa009c013006f002c0b28f5e802738cc009810d00523ba401b80031f163e2406780690f4a212471540138912000c7c58001091a122c75790bd1f0d002e0098eaf007e3e1c000800b091242f2005c0131d5e00f400580550a0d002e00585cf01a6000c7c584c3038a01ec01d9189031a00040098eaf007e0f347c3403b80263abc01f8f87009600f400585cf01a6000c7c584c3038a011c789804f0076015c7c8829b1f0201646e586eb031a13cc9ea81f080773e2401d8159021900ee0018f8b07921ea442a80d300523ba4048803b289638ca02bc3cf227646643a2863d0a96273a027c0131d5e00fc7c3804b0016173c06981c500021fcc49940478526002c2e780d3038a00040238f8100ae1bac02c8f91009e1f5c3f990c703e9013e0148ee901ce00fc7c3803d009e002a02cc29300263abc01f8f87009600041538f8505ce12a425383ad05c5015e0148ee901ce00fc7c3800b0b9e034c0018f8b09860714279887110e61f5c3fa9497026206640fa852b060e3e241cc8379241a10f47c2404780523ba4073803f1f0e00f400585cf01a6000c7c584c3038a01ec3ca8f91008e13cc43887d7009f525c0cc852b1c523e22023c0291dd2039c01f8f870016173c06981c5058a3e3c0fa809d0fe63e243eb8198807f00f40098eaf0016173c0018f8b03b6141a01ec00b0b9e000c7c5803f1f1200f47c381db08ba38ca01ec03d007f112c01f806b1f0d00fe0018f8b0792002c2e780d30986122c0ed84ef1c6621c401d8855012100ee02c800b9f1a002c00b803b002604340208eae807700a47748f8d009e38cc01b80cb00d21ebc43b87a50fbe)) (q (ReplayFast.packedGroup 6 0x2f40588ff081b7036c910401f8432013456e400b803e002a0aac1eb22a100d61a2803480f71a940f5953700f504be1a0803481c70ecc16f40df9b76038a046c15f22c603747ba80df1f7602bc0208ec91dea05549e48dd10f6e1fd40468fd102b23cac0e0920b2b7604ba0aad31d12864b2a099c74526d504be020815f1d924b2447c8ef4819f056c78c40b78ffa0e146bf40a581720e2c975832a80f720fc2f840798d6a06049ce847d009e17d4a348043026501de39791aa80eb0d9c528405986de03e2004c0091c9201ec03b80a50bea01644a385a514aa089415a92cb001a03240358a6080b3205402c807500f20dac0b18286814b279c40a805900ea2564996893c80f720544ac805900ea01e41b5956680ef27ec06789fb001201dc09788b280ef002402c807b00ea01e403b86990cfa1c3c3a788d9102a02944ac407780ee27c405b8a0113ce002402c8399003a17cc32b824f02aa01641cc807b00f242d47d78f471cee04fa0aac00900b20e6400e82f50d9502de500800900b20e6400e807713e21adc05b85e313ce195ca348f83110e271a05bc07713e201ec03c867f0d7a279c35b800900b20e6400e87470be6195c8509469016e0ff456e407780f601e42f5867d0d3e2562033c699261d016602c806700121d4c4b9406780ce01644c98009066e0bb44f3888701a21d3c94a8d5280cf01644c980090a420bb406789fb0e9e421c39a89f11c26275202cc99300122364450887b116205540338a012166279c290921700ee08e4088805880ef002429094c50212537c4d986a701de49e44e0822f13e2140c853406780ee019c500417188fa225a033c05d1ffe028c332877f0312011c0338a4282df0e0c93e91d1067a0eea03bc8d900ee05c44bc805d29be5314115816e82e3236403b881500ea01e402e94df298a08ac0b7895306ce0a3c34f86ab13ea0be44da416f8efe1f0433280f70c223d1a03bc82d102a25fc02e895900ee01d403c836706a20a3c14382e90d560af44b6895d0efe19946e7415592b2236440a86a502aa24f202cc605001201dc03a8079129e0164a6f8337298a202c75c8f45269606b4871415580ea01e414540cf931e497490b400982aa264c4ac893d058e05ec1b6807500f20a1c0048819108643ea004c17b058e0db403a8079050e206c3f5921d019e28140b7834502e22804004803d13e105c603a896512da0e14004817712cd05be1638a05068a055437582df02f605bc03b807b00ea01e46dc8dbb1d7a3edc7a58fa302e23c3c83e859303363bbc2c293812a2a225a067c17b06da28140b7815500ee01d403c874302fe1bac16580a505be2064421839f06e20cec1768f4b065e0cb406791f882ff05ec1b68a0502de01d403c817f165a0b1c143881b0fd615c448e417f940a1d0c0bd836d00ea01e419d82ed24da3cc44f8817f0d5217949d8860a82ff01d403c8935058e0a1c40b8819100a210c12e94c9073d05ee0b7892482ef27c42f2929c82eb1cb46fe41738ef255620b8c36b00ea01e40b8416f940a05540b741718d4a4eb20b7d07b02dd0516177814482df36244bf895913262f4c03b897306e60d34416883f28ca24f20b1c2c7127905565128a0482a728840a8908082633acc3b3832c824f1ae46f18dfa813f04c43538111042e049c0aa86ef02a62de41f5823f175e027c5384153826204440aa84e11705049e377812702a6343a093c1270a6e05543778ccb024e39141f687550e2e2364450860c824f044409386ef1709049e093815502222dda093c6a707d6049a0aac56b02aa1bbc0888c110e9e23645ca918317450556098855702a7054c60c85371815054e35381110e6e1d3c46c8e93174504c637781111729048e1778a84822304440988122826725c41b141318d5204c41f18127824e1d52098c111025607b2091c8af042d044609981310222048c1b58bd31cd2327464c8ca9273a3c042da86828267148430294df101649f40918d8906d104c609882ed0d5213ac2f1933c82631484377812306d632a42908c8b0a6e3262091c0250d52533a088c18d06de1aa430294cf004a27e41b786a9042e533c0128f571d0204443a787311d0d04462cc80250d52236447188a1108e182c2f1812301ae044465040d781ae43ea091c025162a044682989d0821f043c353811102460dbc50e4123821e2aa43538597067d04460878a35042e1a9c2cf94cf10ce14dc45782aa821f2efc5918d5b19622ab40f582c721f604369e7860282070e2461f40ff8d6e1c1a07ed42106122bea07cc5e5046903c64c8835e81df0c3438b80c681db186c4d740eb8bf612bc3448654812f19cc33786d1012d03a66c4801c81c736e480e40e195f633d4164938c81b74b34a9c91d080770a9401d40d986860b7a06bc36b0d522054ab08edc81a71cb489a40498092362c3bf838f027d00a62199464802f428400b802881a30c542fb40cf85da0d744c4894304364bdc0c4804d1be90326247939c811b070c04640c78b36147a052c36b014903163558948818717fc70340b5867a292a008c6db002102ce397894a814f00bc199401b8e5a006a052c6a5244d028e11687c4814301440d0409d80a21b02044c345262900a635a808921420ae41ff802881330cec5344091871e0d2a047c6570e19022632e8f830571021693b8d328103) (q (ReplayFast.packedGroup 6 0x339c67a82cf0e5a01ec1cc809701562e0c16f836b012210c40128702811301ec1cc8097015600540448cf5004a334c5c180e10e5e0dac95a870319b501ee66f8399006a025c0558a810286339c00a80d919ea2e0c070807b068a36e20a1c1eb14f2166457d80970e7e02ac0a1936f108e05d20a1c3b719e900d601a8cec827b1cb4354818a806b188400f8afb17e608ec00f8035012d024604b801f0fda024204bc09700ba4de2092c05d003e007204bc01f19ee147467b8125012e007c4864097824a33dc357801f012d04de432849081ab0a6406a802e826712641588e84824b017463e8cf715f6007c0928cf5070a044c001865701322e0a001c01f00ba1c340014125803e2e0c5f987370101025e6738097013d039e17d943e819f17cc09991910c3d023604682468077365c0b38d9c80070e1400a81130006267401d80cf01ce000c5db8bc5168a28d4993823b03d6059c7b340e786d60262067cafb0076000c1c2801502262c7450c8ad703d61384a118b07001a2b8a01dc003003a44bc2fa86b5096a26740018aed16e632d463e8bed210e4c9c11d87631d12237c1818eed084a201c067816704ba039c7b382bf0075026691b82c70132421c00b88e31492055460c40999aba3b445574017a72a43f484340158132005c00a8f0709ae049200bc015002e14fc7b5412584aa005651280990cc61ddc2b181250d6a005c785856d0cc61ddc2b180170ae6058c0929025215a17d4ab2912f20ca04dc8248149068a005209bc6630bea158c1c284fd0e3e2722098c38f027e50ca092c6630d6a1ddc38541058ada15cc92b4101932e185c26b89f681ff3b3c4db40e583123a5a061c8b90e1102e6457809e8143007c08d86af003e025e9f78216812b1d1c2bd8d11070649f4a9485d9066901b635186ab0d4a3492034cd5b00a304445db40098012542a01dc00911a500be0049130804f0e240ea40238046009c2f9865b018651d47f0802f1c7e196c30e803b1fca1344347403b8cb6112c31094f310ae40ec17b865b252a256c18380e50202041479590b91ea500be32d85f301861d1c358912f05ee256ca0b8304804f008c2f98747086a191c0ca40238be6196c731844b0c0a1d1c7f6864d120e01b421b84351cb612fc22a912f1fb61764243803912c6560c7f24021a812448c4f18b72803f0ce470d801f004208c40138afb00ba008c67b829711be201c12e8b83058e31f2011c003003e086417687470075007e1a48d8900ba0bb4001802700a200bc3a38f430c42008400f8943115e048408b814d02960284011822b070a1b944ff82df01c23edc0348e471f6a3ecc78784c104fe4802011c0030ce641040119558803f0bb4001802700a200bc7a18747065a078402e92b7105248cc1c982bb1b324a543399041012e03fc00f4051a102009c0928574807718bc56e40278e86017401382df0eee3cc4001805d05be1bf485682ed25e604c42048330804f00840138ce700062bec02e830700760d1c4a1804d101608bc8b39221042600041b88a290cda03843108fa30e120a743fd880d04ce09ac4c788a9108e1a0201dc02100ba0254010805d00a21d0c00182ed060e00ec1988f1b0f3a0adc2a886210c760e4ca3b8fbd1f6a06f47dc852f026d00ee01380211d0211d402e8051232a20a43a1800305da0c8c0f091d3000248cc15d8fa3042a02e401d9161107100ee7de83071f6a108401d89cd078a3eca05cc3dd0005025653480e080a3009c3a182ed1c620cb2013c0030e860bb41168192803f0084673872d082201744108afb0156007a011c02100ba208457d80ab0d2e1ad435b86af19ce1cb400fc01f299e29b200fc0211ba61b9c74385550e8e0f7a001c02300060ce417688e880070ce4013821900460bb41828003003d009e011833902a5008e011833905da0c143a187490672008457d805d02be04940a8815d284215d416f87470e861d24010805d070a1df41ef926302c608ca011c0210e921d1c3a1871d1b120ce4176805d00da4bcc97b8329064a4bac91080af0172008c2ba830524d2009c248838507bd009e57d8cf51f760c6c1678c2480470494108816a80430ce40118021004e1402017c66f070a19c2013c2ed02be0c12011c8c700461d0c3a383390272023419c8021048d008e19c82ed0662433c10c89d280430bb402e8023079e24b4010802f004e014419c911906620adc444941280a3009c01183cf125a0bb40a1813d00a21b92013c023004e00841e7892d05da017419c814303a64ff44148f6e805f00841e7892d05da01748b1806d232a055a013c3cf004e00841e7892d00ba20a488c4021879e274c1e7802b00420ce483688970831009e2218441049a0d22011c09507b60f641eb8023005a00bc176805d0672478c50180270e864a2422380b122c60c240c8866f0c322694491409586720252068c57d0be608ba04ac0d122c602c404a844081a30bb402e83090332034481b862d0c76506c4ca81e10a96293c0cb40d183360344337419b925a0bb479884450a8e14f432041998612066433680d181a211120ccc309125a0bb402e90370c5a18eca0d8f4303c2152c3b0819788120e4a0cad0f5112d06463a186370ce1000e39285fd0005060e2d3908482ff32c46708c9882f73c7c84a40db81b60eea0bbc38f27fe00da0b1c447259e) (ReplayFast.packedGroup 6 0x20c01c85cd022228d404180390b9a181408781250eaa238c42388e11136044437580b916e600be2cc844b03d6255c56883a507420b041668377005e174a041cd8902360ebc04f405180a2362401c40518c0a028201cc051024a15943aa88d91142035c01c8a1f01a2263c44c8ef9249e29aa01cc0d70c0a002405c8a350eaa238c42388df100e236440a88a10d52286444c9465135243ec1639393265a0e9c30582910512097401c80cb010617a414f87b90491035e3aa88e3108e2364006812102c6035c0b2896f04a505962ce8b0e82c7058c2ce8ba282c70034516875511b202e4302872b116e1a6c5d18387179647d45d58cff20a1048664c859d16e603463aa88d9001a37fc61c400d8242034410b875511c6211c00680b90c0a0ce445790812a723a0464c8889244209041b88319299e042ca328a0e8243034410b875511c6211c46c88a1001a22bc64c898f15322e7406b8b08814315bc050400d801a03466c481450235003630282170eaa0ce446c90811d02460c0908889101626e41b8800d1db602e4289875511b2058c4508edd0c1e164c0128a0f0c0203420b1c8a1131e181467c8a8d1db900363aa88d91142263c30283a701720904006910b0c1654143878a2f15621e6c53540b98c0a02e40b1875511b222846c4886905563a048c1898f13a6297c12092a282c7027c09fc56f024902e605c856502490346289860502fe03444b5413187f2218c44b40cf80f204c2024c6b11b1652d40248483027e09b4067870082bb158400f403d860e00f46be4157805630f206dc34101b5055614d82a504b904e62b58125803e000a08cc26d00a904164c78d82812b0bd404a410388ea459c3c6851681330bb4a6f833722ce3d0a047c33d02060752035cc071476282c59c4003814201ac001861b009501f67348132800701ac05081250e9a000c89786b100ba15a43c185250ee901ae050812500d608b435885f501321c9c39082ef12fa1214a06406b811e028403e8125045a083c415806b0bea125a07fcb371472310c5fc40d1858e0b3c5c8407d81420494116822b05fe046402e8303006a0264047802101fe1d3c46c88df11ae238c40a880707222214423807d1cd20e7c045826104ba03440398c21272a01ac6bd40d197462d1451a823b06162f140688bab0f3e113c29c408b965a0204568407d8e9a08b411582ff02321d3c471884711b220b440a802106061ac42d98127128a080c03e808b036a05b409c8081020a2b4209ccbcf18420daca8c8911050e0dc49c78c6e823348dc0688c10820b05b42fa83cb01022d14488823b16ba2f1428781791bb103fe8ff8aed020a2dcc65e88d911be1c4440a83910d7a139c09984dd19522f4c28a8e68811f0284092874d0226023c001813904450266050805d006a03fc04c806d009e0e14490875511c6211c0aa81570d5613845db409981fe028402e80350232013c32b83851cd2416442e815501320fa454881579a1e2c1c6218b94813301747348b0f01322e8a0aacc8b09c232a208cc0ff014208ac116812500ba1d3401a867101a2304408c8c8b09c632f208cc74f11b221ec0aa81191a8d0556040868c82332f3c692836b0b8103fe050822d024a1ac42fa805d225e000c92b91e105be01b40108d8b0e62371435e8e95197a2f3c610899f257102863a68043042e027c08c80a10ce61bbc4fe80ff08260554101811d24063de43078833114a3f1446f839d0e9e0ea439b917282ab0b5c01a41198086027c2b4804300ba326408286ef0936322a082c73717d903fe0218569013d0236826918c80870174658805d011a306c39b874f11b2205407f83712b2648845df8263008622fc6ba40ff8e6e1d3c4718847177e5194591408d8012306a02bc08d00ad033e2fa86b128d229743b8912f0efe0e1432180ff031225c4a3c92651e1a172a02bd12f00ae0fe42fa86b128d2402a02bc22b0d62041402b8119019e1dc42fa9469225e0efc39d8613234e163c2ea81df02260ec48cb92d906b64b446c341198d6204142fa912f28d200ac0168119209104162fa86b128d23e0c23f82250436297401894d903120b82046c1050bea1ac4a34806b011a51f444b802b0231023601a85f50d6251a4897919101190416011912f0156115408240ab8d623cfc05541538ace2712082c56f0c2e008c47f83110db644bc36e80cf0ee21e0c082858b14fe054c1058df282a744bc1fc80f7112d041601193a10622363c30b88ff0db6172c8f5817a819f08ac89780cf07f21ac42fa94691355033e35881730ee217d4358815300d6041439f85f50d6201ac02b8d9f28d244bc2c48e210ab2033a0a9c0150bea158c2b68153110e27220a9c6b10bea490492b85d4819f00d4067919107790536280803482970fac2b280348293138c01a414387da00d2063c3ef20be031a019c6650d6a378473184030bea3c24019402f897a00ba097c573003d005e96681d480130c1c10b8cb100120c1c10b8bbf002e2c8a004c737060e085c3a788e3108e237c1c8801d0cea04bc4f29031155a0e7c1d2837903d62efc6ad82391aea462c25f948d001104be183821716460b1c5df40e1847604ba055d4e52a4d025e0f289db13c1024605d80b1148502261c388b680f7057c0b280411d4100d604b8571003e017463e8035012e1cfc1db8afb0112)))) (q (q (ReplayFast.packedGroup 6 0xfc00181250456398c973806b26361dbc1e0406b8016256a030c085003a00fc09f8003024a398c012806b1fea46c4030406b810a007401f813f0006443c0928e630e9e2364012800f014a444403080d31a85000e03580a5273a1d74092809500062f3c1b78ab6812b01ac0529153027e4e743ae8085007e0094731945d013e0dbc55484e5152101ae3ae806b0d32021401f813f024a398c04a802528ba0d9c04fcb9509ca2eda04acc6309ce139401a8e63189501ae3ae806b0007007409f80250006500c0674003810a00fc2f9801d027e000c6f091b1004a5172035c03f003a04fc0128085024a08ac17e875511b221ec0358367179e2e8c4ba8baa80d731bc62b897518b100fe00e813f004a003c042806b1fea00fc04a809f1786032a04ac03f00d6007409f800f010a01c491b809f016a2f2c04a8bce816b3fd491b8025016a31b41b380cfa2a64be205ad237004a1a7c04a945d06ce31ba04fd3c7013d00fe0358ff5003a04fc012800f010a01c44ce803f0d6a000c3bf86651ffe44e405a80cf01a21a7ca2e836717ba08b411d80931efe0a0475b40d1804a3fd491b8c6d06ce316a067cbcb004a2d745ca869d0eaa2364395881326e228d205acbc51fea009405a80cb9cd6517205acbc11a3100fe7fa80250e561d5446c9111116e00fc6318367176d00fe91b8e6b007e02540d18bca807f36044a08c6f0fa200fa035c06b001e007409f802500e24e74052875511b2236c05a87650196033c90840cba73a1d943aa88d90e5603443aa88db273a032a05ac0250e5602d4069c87b004a1ffc38a931881a32adc6b38a0b179d033e5e5872b1d1e2ad2065d2370e5602545e28e8f155d025604a893e814b0074065808480d7007409f8025010a01c43958d330eaa236446f88ad273a01ac05280cb818e000a052d3f70756253445b81411dfe289a00ecd89001e0494042833700461b847fa94c5021208ac116813f003a1d5446c887b004a1cac1b488b72222253428d84f722d616940fe814701ee03d4052814e803b003c04281250016028a007c75511b204fc042872b045a08ac00e86970ee61ad430e861905be033c0108fbb1b8a0c0c45b800f00490076042801d0b26169406891b1019e032a068c5a50b261d5446c88150e56444406788b70b4e1d7464180211796180c69040cf97a64e7473440b5a2a622da00ec085027e02d4092822b003a3c8405140cb824a1d5446c872b116e3fd4063c047014502d63a6917681430ce46dd40958d7e1c42042c1390109022e04a8aac810b0214050808b024a15740068aad004a00346f8872b018e1d5446c88b714a602d481840c7804a00346f882f3012b0dbc5df408b810a003404580950a52031a04aca532062025437040c7801a37c491a945c81430034294408b810a00342c6874f11b637c43958aad1ae22efc69c836f0d3e167445a408581d2020e0be820080e3020c0508071273a1cac5958ad11432282c7244071824a02142fa80a100e2022c59686650efe3ffc0489565132255ec05f408b810a028404180c70116173452c40c7810a020c201808b89ca2c1a038c0c715ae1cdc0428aed01162bb456880850bea1ac405080830e5601e49248de11e1e28641f18b0703d601c403f803a818f2b4404285f50d62028439587550af6236446f8aed102a0e440398b2d00f249243328de11e1e28641f18b070c7201c2061d39d10c605c205cc8970ffe062409d9264814304e40068b2315c6028450c80b906ce2b4205cc96f010617340128ad128ba1a7c35286ab16562cb40b48b0681430634504800d1646020c4b780a1165a06342e6802528ba04940198f1c81430034591808301421bac2e6802528ba1be4731812481432c940418733263e1a94568409f8066000a027c01d0bea000c0278de1019d020e0068b230106027c00e8b1d070a2bb456b87370115027e5198b1c810b00345914083801a2c8c04194c5021227e43aa88d910f60ce4092822b0046490c5198b11004a0212041caed001a2c8c58e8385165a020c7888b2481071ccc3aa88df07222b44045812d165501462b5802480730db4471884711c2226c0f5948507420e9425e81d101a900be2d790e0801b00bc01c800d00a22f2c3578521024a531491881090b2629145d588fb0ad62e8a028c13f022100e63aa8f3d11b100be3aa88d91142263c01c86a1005e0034290875511b2228418386050e9a0494a6f833729c208bc40592c70c1e000410980c31f5619ac3a380511006216c04186bd0205020e7d58fad07ca18cc7d440518eaa236445092c711be0e444038307048a092416181552a6500e6017800d0a4253140848d89146227e45cf859d148a23ec5d4402f807200bc00685210eaa236445083070c0a537c19b94e1045e4b1c4c7800104260a941248803107612fc3674039805e0034290875511b2237c40388a1060e1814a6f8b2d066e5384117898f1352055400082130492200c41d86c6805f0034290875511b20444354887b114200bca628109131e36048908d2513f2031c6a3402f801a04443aa88df072227aca99400d801a04442e68050801b00e400680b90e9a1cac0928a2d0106027c2e6875511b223844718a411136211c5b98b950ad6009406988b7005e1a5c6fd849c813f01445db4083801a2d7201cc00d010600e42e6811116ba) (ReplayFast.packedGroup 6 0x30c406d935b14222642087c1110ad2043a088c0510b3a01aa087c06f0b320142085c05d008904162708034820701bc04288ab00a1040636b8f26807b032c9a94003800600f207fc0031aed03ee0018104816f000c05b40458006011207bc0031af903d600181f681d3000c4f440e58006295a071c0030c890386001828c81af000c16c405f8006017a06ac0030875034e001848081a3000c96d40cf80064752066c00324d5032e0018e748193000ca2a40c3800650f205cc003268902d6001916c8157000c6a640a780063002052c003172502860018c88813f000c69140958006285a049c003151d023e0018b2e8117000c5d0408980062ed2042c003197d020e0018d848103000c693407d800631c2038c0031aad01be0018d6880db000c611406b80063522034c003168501860018ae080a3000c55c404f80062c12024c003159d010e0018ad4807f000c523403380062c3200ec0031539003e0018d44801b000c6c1400b80062f42002c2f50e51000e0218049003a003401f813500160014007800300e235ac6ba8c1b18ce1abc3d083671962421c3bf93c711b2479c01940438086012601f800d177d010e03882c9007e002c0078071001a35ac0218c1a807f00740028003007e181c17c813900920014001803f14b60074027836718c601442728c4a80a30014001803f003a0d9c3038c6e809f0014001803f0c0e2f3c0028003007e296c04f4049800a000c01f8a5b004a181c3aa88df0722236440a801d00e201240998a2d00da5172024c005000600fc303800f001648dc036801d04ea4be201fc049000a00fc2d6800f0006002c02785f50d6200743a68125045a08ac09881dd015e024c02885d70f21014618189448093000c0058005009e007417c403f8e9a002c002804f0f06000c358937080670034395914d0111007600e800500430324061401d803a020c002401d801600140a2800280173624002c003003a002c115812500921594030810b007e00cc00780050d6217d41bf824b00a20b7c6a98f0f0eaa236443d8e6900422e545d58ba325f2412c2498d9a80c3018400780050066000c00e86b10bea08ac125804900a21d5446f839111b2205403e807080c300fc019801d0006003c00286b10bea002c115824b0092014416f81250aca1d5446d872b1182143445a8021014101462bd8337298a1e040ee8389149901260078003000a00cc00e86b10bea092c11580490af653140ee80af017a51cc04740498066007400580031e1e00142fa837f045608b4358875511b60bb4092872b05be00fc734802120b222d456e875f1b7637146cd831714ce186c17880a702a500fe019800b00d9007609f800b00d6003400580050eaa236c09280030e5615ec09a803f0d2e294c45a801d1a1100fe0068005000615ec09a803300161d5446d872b01f6294c45a86311a1100ce019800b007e01ac0028039024900fe00186af000a04942bd92310b2600fc01cc22b0072274a01fc00b0eaa2364006872b14a604d40444039805a028c74040338472000a005c03f087200fc3758125091200143aa844b0006003401989e5155a01a401c8cb129be002c23f880b12d100fe09f81250ad600940078003001a16945308d391aea2efc04590510d4a0f8c4d64009817a0462002c009001e48dc092800300e200fc0028c1d14922fb45a29087058e020446c88e31842205442383850066180c07f4005807e00240079237000601c400283850042010c65a8bc5010235ea021c23b21fe421a002c009007e39a40078003133a17d491b8125089619d4038800d00a2010c11d90870002237c181880704ba097c01080cd0dd649240198665265636dc75b800525f21e9c14284950d59010e734800f00e232d45578bc50fce357201fc009045608b400185f50d62049400580310146256c16d4009801e01c40068c1b1ad60384004401d8aca2a1a007c00f001a00fc021856f003a00fc0078003009201bc0344049801a245436a8009021e2fea023c5fb05de1d146f2403f85da003c0ae801d007e03ec023804905be003418e806080df003468b84e51ae901ae006810f1a2d01860068d890672043c8188d091b764f946824049801e007401f80fb000600342bd81351b1227e448c8a5328b9011e519800f007e003400e80fb000617ec3a3875511b21cac16f831d1b1240c47878e4b150e22dc72a8d9a807f003c001803f0cbe049201fd11d0bf61d1c39485870ea227b4a658989218a54e200ec00304f6003c006875511be0e4400185fb00e217b435e8bbf093235d2007c22d00061ac4092806f045600c44be865b0b6e3c440558887003a47a401f91a70dba1b6c73188631e1e17ec56e800f008e00c44d5830302b651fa023c12501ee06142bf8305017e1dd4071820d0e9a002c3c1403f823e1a240c495530202039200ec1251cc6000c11686b100de08ac018886312fa3c4405585b726360f8c32d8407001e52d430b84590016221c116897d045601c416f9421060602e482b8e652ad655a43cf91b6801f000c35885fb0cae42843a886d1223a51a410d83d1006204947318f110091000e00789f9010a00fc00e800f027e000c0928251045601840358095008e256a04ad39d144e398c787822b0cb6009498d876f06821ffc764827702123eac47d8281174d01ae0308085001e)) (q (ReplayFast.packedGroup 6 0x8ec6d88062802736ec0094053800a48841378989019e0b7c007810f00a6048c946806d264201c4015806300ab05846d54053803e274c19c80231d01013e021836d0056034453a883f00a6013c1b88381001e043c015806300e1013e1b6804e80a70324027d0e7011d010e007810f0056013c397836d01a229d441f8e0f0192439c1d080610086063c08c404f82120db43978033001e043c002800905de250c16f80cf0672048c02787151b62023c005806d00a6026c11d928d030e220c07b8dad061614646df93ff250e3764a5a8769012d013e381800a80670214007805100560014007803300d6013c006875d0e5e043c07188cb114a01640658081011e3a34064801f1cc6015202cc00f021e00140718067118600ac06786f0809f01ac397802b001a1d74007810f01c2027c005403380d6003c015872f001a1d74087808501c20144019807d009e002a02ac0fb01fd013e3ae82cb04ca1362019c0850e5e002c16584d904c61cbc9cd92b4801f3624007802100f9003e042806d00aa01640128365068e0324002811d26e605b4488882d107e0e7c027859b001e04940194059868e0e3c06480050056033c16f86fa80ab0014067800b011e04c46d2950701ee003413185fb044900b6068801d00e1001601684390016016405c8085005a015435b8025005601ac047872f116e062c41f90fb008a00140504059805a09ec047800b004a0214016805501ee016407f80f91d36034403c804480b301ac00580250d6e00ac02c883f01660f8c82740599bc60194047810b21f50156070807901a900b601680e1011e00ac0408085001601ac028807f1e1e01541c2804521f620fc01d950480ab020403f8085058e01ac01580ff01d2288c9d7881d0e2601da016c08f0102002c035859b005a03fc042807901a2028409e402b80561aac005402d8226218c051402b810200ac07f86a9001500ae0168059003a01cc2fa802a805b01549e3802c80ab015402d8059024e02d42b0812080b30164039c0950019016e1c2808280b30154041838500ca15d2015c50900550156375802c80933c3c05340478272396a00ec021003a0024370808f00da00fe1a0800280130024041810f0012007407080cf05be00fc024872f00aa00b4023405581ee023c6e2866b01ca048c079806c8093156c035404781ee043c07088cb072220640058059010a01cc07f403f817202d406584231b8e232c1c8808300161264047401d85de142c004810f0ab603fc8cd805f008e003405c801d01c2232c452898e803b0bbc9e687450a121ca42ff88890ffd0026177805500121d1488e85a10bf61d44394801f29ca03aa004c055001201542ad808b003a002c01f85a511f900fe07f80f7011e02140228e9a803b03dc07f810f1e1e3a0420d801d01260144005808101d2171200ecf0f01c2012400e86e100b60fbc1a08ec3000600fa049c0cd01fe17948cd9054811708e402a405b814a0dbc049401d803a0dbc04540558ab601541c28439016e157407f810f00ba035c070805680ab01542ad8561001a023c02d80958d3e002a02dc0e10172042c035805100160214a82938a80ab02e402e80c701fe015402c80f680ab01743bf80c702de015478780da80ab017432f877f05de1adc6e78101025a474402a4057801a02e402d403f80ae00fa024c095009102fe75a800c812b0dbc04a4059821e002c02c8050814f01fc16f80cf1b363822050cd89019100860108090807b008c01e407980f2024204dc2cb108e207404d409fa732023a048c0050ee6024204dd283117d02460c082ef08da0d8a029c2cb06c60d7c131837122f900160c085a70eea0014050809101ce10fc04d87270a220d7c1b180310566014a04dc5a7087e039c2c585db013d02462d38091228e163a048c0050142501c2d38775228e162c83085db036e1f6c0538363012225c4057809a814f276482d847b12722582050c5a70b86162c4ef87270906411a002c5a7273a0284002848313be163c26b87ca814352fc1b183610e4a54c2002c5a7273a10fc0738005013f1f6c08a8030800b169c00289df03b245c2002d39d013e169c21f80e7014202b40dc89a712e200c49ff91c121561444345800513ed028605f831303ae52ac2c5409f83f2081204bc0e901fd02461b1836103ca4a02034c4e500dd013e04f80a1059e013a02bc06900fe029a016c00b0d4a020a015c47f0b4a0b842c78589005653aa004c22d00ae19942fa8509000a0024057802d090a01749ff8989031200c41378634805b015c1c280151b161994082866680130bbc048802d001203c40c380be81231b4c48f402d8bea00b40488187026d02462848363043609b401880bf090a51e42c8402d8bea14240028189005a00ac4c489e11112041a02bc5f50a12001435a94690c3e015c20183f912e2028c0c4896106c602449ff843d02ee025c2c8858b2576385a048c77f025a024407840058e92001202bc015070a015c082c5a5013b01bc082808080af1ad42fa855b0a120bbc394861f0eea015c18187cf013a15042c44035889a00d209cc451006904d622980348267109c01a413186ca41da096c77f1cad04961b286488237166408d4009815e002206cc01501b1048600a811282370db40d341198ebe2342069c07d01a609941a78111803e032206dc77f00ba) (q (ReplayFast.packedGroup 6 0xc004856d000215cc0038005071e394c09a81391f9600347e84001800628940004009944a000a000c001025e000a000c003001e510c005801300021cfc1f080d90cb217cc3b7822b045a508430f8f3f13560f3c32540018006002c00a82df001e510c00580130022002400b899d0002096c30d81351f65005e4ce94208027000c2b980048013000c0058015001e510c16f958f0012391a005c0030ada003cac980112ad6050c009956900160094825887f114a2264ac740138ac6000a008c5730005003e0018573000d00368958fcc80130b249f84005800a0104004818322c500268b180030ac6000c06e80c1015a02bc004875702be15c4727800d060a057c00f815900820174003838f0e4e22f49a8800f1d4600444088f2f098e28640008f4f1e4608dc4f94011803e2922007c00700ba007c03d91b6801b000c7278757016202b481688390e4e22f42c84009800615c42b1815f00121c9c390875b0ee2458c0568e4f117a162a004d0710005001e00183451286057c00183450012001c0238fe0801715c4001400980060d14001856300060bbc4a1804d000e017400f812300121cfc22393fd0162458c01b80fc8013478c33c8839233202ec8218ffc800f000c177805d003e1d643ab8943009a158c08b800710721b9405e821b0729001e00187591286057c1778757029a149c0764005868a000e00280030ad6001c1c2809d000a02a400140078006001405480030ad602040a48082800b000c2b58003000a4f640254005800a002c08780030b5e03fc281800701c23a0423a904d0062090405f400781fe1cb4005800501a2004c003800d0d3600440014007800615ac00b80130b5e001c002855b0d6600240079075095619bc7f7400b800615ac2d7855b0a06007c9aa8475011a1d2c00e800a800f001c00540138ad2000a003c0030ab6001c07b801300e1001e001800726aa16c420f8019003e006c23a801d0e3e1c8c18886730cce1adc32a90ef22cd007607f8003012216c40028129119a4374405878d07c6422491291cb02da00346d1889f21b6034a00dc00326aa156c2b4812b0b62059c0dd88371c9e021c2818157119a463c1df9136803315ac0014013800615ac09940118022040a003c0070026002c00280ff0e5a014402480808027004c00380cd000a038408780ff000602140408051001601fc00e8057003203dc2f28f170c124ebc23588a70736168c281801a803b0144005808100fe001404280ff0e5a000c0a58045003a3824163808e803b000c2d185030f0e00ea009c007019a0014070810f01fe000c009808501020144005807f003a0f8c0a5806f008a4b0441f81ed0fd2042408d401d800a021407f8057003203dc014808e80371fac607858e803301fc88e875108d6098c43580c48027001c00280e1010a0204028808300160b2c086839e800f043c00280e1000e004c0058005000615ac07f808501060b2c1cf8035108e006a009c00b0026003400c80ff0bce0014070810f0469004e07f801d001609ec4d480f6800f004c003401d9146006400280e1021e03fc3968e190015001e001856b006a0014070810f01fe156c90d800d003a2284461808501ea020c005847f000e462a00ec05f0c1e03fa00cc0030ad6156c05c827b01e9004e001856b0026005e002811080270dc435b80032442202c83e802e802315ac088400f802216bc2ad850308fe3884004c47f226d00164fc8003801201ac397808f0016003c00180050a5600740168018800b0024035872f011e002c0078003000a01c427c8499118621ec28d81090ffe009a004c003000a017400980091cc60204519806880130024036808f007e0012009c00900da023c005800301fe004c3c580f6802703fc005800f002e0084028836f017e002c00b802100a20dbc07f86bd011e000c16485fb00464a8400980810e26117a011c2dd0009005e07f806b0e5e023c001800b0592003c01580d100fa0d9c12b800d0bf620d4009c0ff0d7a003c01592a101d240ca004c08f00d61cbc001800b0592001401594c529be042400986bd002e03fc405822f24fa087c068807d06ce095c00692a10012020200bc6bd000a0cdca62805d00061bac011822b0dc2032c35885f5296a092c0ee82b3002d004e002833700ba000c375801323ee00cc011822b0dc24084a358fad296a030a019c003000a537c035872f011e002c007880b24fa009e068801880270014a6f8337011e01ac397800300160b240078fbd1f7636ec2a88013101649f400cc07500f9004e0028337011e000c00582c9298a01743758023045600f4370811f004e0062007c00514660092004c59b119622d4452887d01dd000e04780830012003c009803300da00143bf8013104a01740018a111f8d00ce0098033000601b2019c0050efe004c412805d1422197c4bb86110ea2030c7d5401380260014a628109004a010c6998089015600cc27c80ff0072146a021c06b00260014a628109001601c40198d8d01fe00e643f88a5135203dc0a880988067001401c805c80272914002400f94660012004c341000b0014041806b001e0144042872f001e043c002802b06da010c027800905be033c009808f1d1a015406f401386e2023c019922104de001406782df05de0db4007810f005601c4005805301ee2994009833900da) (ReplayFast.packedGroup 0 0xc1a28003025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36341 : (runProg 6 (evenMask 217) (s36341,get4 s36341 0) p36341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z796 76),(R (R Z4727 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R Z6754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3713,Z268,Z268⟩,⟨Z1084,(R (R Z5001 u63 63) u127 127),Z1084,Z1084⟩,⟨Z1909,Z5601,Z1909,Z1909⟩,⟨Z2748,Z6884,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),Z3927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5144 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 Z2112 121),Z5715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u104 104),Z7157,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u109 Z635 109),Z4422,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1577 u63 63),(R Z5256 u86 86),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u109 Z2332 109),(R (R Z5870 u63 63) u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 Z3306 126),(R Z7578 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4925 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R (R Z5507 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2613,(R Z6783 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3776,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R u62 Z2783 62),(R Z6922 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4117 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1379,(R Z5180 u84 84),Z1379,Z1379⟩,⟨(R Z2162 u44 44),(R (R Z5749 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2957 121),(R Z7246 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z675,Z4494,Z675,Z675⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5275 u86 86),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6071,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z4960,Z938,Z938⟩,⟨Z1813,Z5536,Z1813,Z1813⟩,⟨Z2655,Z6817,Z2655,Z2655⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨Z1187,(R (R Z5061 u84 84) u86 86),Z1187,Z1187⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,(R Z6992 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z526 76),(R Z4195 u86 86),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5219 u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u108 Z2221 108),Z5784,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3047 121),(R Z7322 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4575,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),(R Z5303 u86 86),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u109 Z2428 109),Z6507,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3385,(R Z7703 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4981,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u108 Z1858 108),Z5570,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2700,Z6849,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5113 u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u40 Z2041 40),Z5694,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2873 u127 127),(R Z7072 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4334,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5236 u86 86),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5848,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u62 Z3181 62),Z7416,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4670 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5432,Z1706,Z1706⟩,⟨(R Z2504 u104 104),Z6731,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3443,(R (R Z7752 u28 28) u52 52),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3515,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R Z4907 u84 84),Z800,Z800⟩,⟨Z1754,Z5470,Z1754,Z1754⟩,⟨(R Z2581 u52 52),Z6761,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,⟨(R Z1098 u18 18),Z5007,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2761,Z6889,Z2761,Z2761⟩⟩,⟨⟨Z440,Z3947,Z440,Z440⟩,⟨Z1355,(R Z5153 u84 84),Z1355,Z1355⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5732,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2929 u104 104),Z7189,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u109 Z644 109),Z4442,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1584,(R Z5261 u86 86),Z1584,Z1584⟩,⟨(R (R u109 Z2342 109) u125 125),Z6003,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3319,(R Z7590 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4930 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z5511,Z1779,Z1779⟩,⟨(R Z2637 u52 52),Z6790,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3783,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5041 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,(R (R Z5637 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z6936 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z484,(R Z4134 u84 84),Z484,Z484⟩,⟨Z1387,(R Z5188 u84 84),Z1387,Z1387⟩,⟨(R Z2187 u122 122),Z5768,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7254 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨Z1638,(R Z5282 u86 86),Z1638,Z1638⟩,⟨(R u126 Z2386 126),Z6099,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z7645 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3620,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z943,(R (R Z4965 u63 63) u127 127),Z943,Z943⟩,⟨Z1817,Z5540,Z1817,Z1817⟩,⟨Z2659,Z6831,Z2659,Z2659⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3830,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1195,(R (R Z5067 u84 84) u86 86),Z1195,Z1195⟩,⟨(R u7 Z1996 7),Z5661,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,(R (R Z6999 u28 28) u52 52),Z2848,Z2848⟩⟩,⟨⟨Z545,(R Z4217 u86 86),Z545,Z545⟩,⟨Z1461,(R Z5223 u86 86),Z1461,Z1461⟩,⟨(R u108 Z2225 108),(R (R Z5788 u63 63) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3060 121),Z7342,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4594,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5308 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2440 109),Z6713,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3412,(R Z7716 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,Z4986,Z1046,Z1046⟩,⟨(R Z1867 u104 104),Z5579,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2709,Z6857,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5121 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 Z2048 40),Z5698,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2877 u127 127),(R Z7097 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4350,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u62 Z1510 62),(R Z5241 u86 86),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5852 u63 63) u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u62 Z3192 62),Z7427,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z768,Z4694,Z768,Z768⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R u57 Z2516 57),Z6737,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3452,(R (R Z7766 u28 28) u52 52),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3522,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,(R Z4911 u84 84),Z808,Z808⟩,⟨Z1758,(R (R Z5480 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2589,Z6766,Z2589,Z2589⟩⟩,⟨⟨(R Z295 u69 69),Z3754,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1102 u18 18),(R (R Z5011 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u40 Z1936 40),Z5611,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2769 u125 125),Z6893,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4082,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5158 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5739,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2940 57),Z7216,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,(R (R Z4466 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1602 u127 127),(R Z5265 u86 86),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6031,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,(R Z4934 u86 86),Z917,Z917⟩,⟨Z1791,Z5516,Z1791,Z1791⟩,⟨Z2644,Z6807,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5051,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2803 126),Z6963,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4154 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z5208 u86 86),Z1391,Z1391⟩,⟨Z2208,Z5772,Z2208,Z2208⟩,⟨Z3018,Z7265,Z3018,Z3018⟩⟩,⟨⟨Z696,Z4534,Z696,Z696⟩,⟨Z1649,(R Z5294 u86 86),Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z6407,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3642,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z964 u84 84),Z4972,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1825 40),Z5547,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2663,Z6838,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z342 7),Z3839,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),Z1203,Z1203⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z7019,Z2852,Z2852⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4242 u86 86),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1472,(R Z5228 u86 86),Z1472,Z1472⟩,⟨Z2234,(R (R Z5806 u63 63) u127 127),Z2234,Z2234⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7355 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4614,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5312 u63 63) u86 86) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2469 40),Z6720,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3420,(R (R Z7739 u28 28) u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3691,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1070 u69 69) u86 86),(R (R Z4990 u63 63) u127 127),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z1894,(R (R Z5586 u63 63) u127 127),Z1894,Z1894⟩,⟨(R Z2717 u84 84),Z6863,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u1 Z402 1),Z3877,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5128 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u40 Z2053 40),(R (R Z5704 u63 63) u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7121,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4366 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1553,(R Z5245 u86 86),Z1553,Z1553⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5859 u63 63) u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 Z3202 126),(R Z7445 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4707 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,Z5450,Z1734,Z1734⟩,⟨(R u57 Z2524 57),Z6741,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3470,Z7800,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1762,(R (R Z5493 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u82 Z2599 82),Z6772,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u7 Z304 7),Z3760,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5017,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1943,(R (R Z5616 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u62 Z2774 62),(R Z6899 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4095,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R Z5175 u84 84),Z1375,Z1375⟩,⟨(R Z2157 u44 44),Z5743,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2946 57),(R Z7225 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z664,Z4477,Z664,Z664⟩,⟨Z1606,(R Z5271 u86 86),Z1606,Z1606⟩,⟨(R u62 Z2364 62),Z6051,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,Z7609,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4955,Z924,Z924⟩,⟨Z1799,(R (R Z5520 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2648,Z6811,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z330 71),Z3820,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5648,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 Z2815 126),(R Z6972 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,(R Z4182 u84 84),Z519,Z519⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5212 u86 86),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2213 u44 44),(R (R Z5778 u63 63) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3032 57),Z7294,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4554,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5299 u86 86),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2408,(R Z6493 u28 28),Z2408,Z2408⟩,⟨Z3378,(R Z7694 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4977,Z969,Z969⟩,⟨Z1848,(R (R Z5558 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2694,(R Z6845 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R Z5102 u84 84),Z1217,Z1217⟩,⟨(R Z2024 u104 104),(R (R Z5679 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2858,Z7046,Z2858,Z2858⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z4251 u63 63) u86 86) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1487,(R Z5232 u86 86),Z1487,Z1487⟩,⟨(R u108 Z2271 108),Z5839,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),Z7377,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z740 71),Z4654,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5424,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2487 108),Z6725,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3427,(R Z7745 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3707,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u69 69),Z4996,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1900,Z5594,Z1900,Z1900⟩,⟨Z2735,(R Z6872 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z3899,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5136 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5710,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z7138,Z2911,Z2911⟩⟩,⟨⟨Z628,Z4411,Z628,Z628⟩,⟨Z1558,(R Z5251 u86 86),Z1558,Z1558⟩,⟨(R u109 Z2325 109),Z5863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3302 126),(R Z7466 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z787,(R (R Z4718 u63 63) u127 127),Z787,Z787⟩,⟨Z1741,Z5457,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6747,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R (R Z4730 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1750,(R (R Z5463 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u121 Z2551 121),Z6756,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨Z1090,Z5002,Z1090,Z1090⟩,⟨(R u109 Z1911 109),Z5603,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),Z3931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5145 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5716 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2926,Z7175,Z2926,Z2926⟩⟩,⟨⟨Z637,Z4423,Z637,Z637⟩,⟨Z1580,(R (R (R Z5257 u63 63) u86 86) u127 127),Z1580,Z1580⟩,⟨(R u109 Z2334 109),(R (R Z5871 u63 63) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3315 u127 127),Z7581,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4926 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R (R Z5508 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2625,Z6785,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z314 7),Z3778,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5037,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z5634,Z1959,Z1959⟩,⟨(R u62 Z2786 62),Z6923,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4118 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨(R u108 Z2164 108),Z5750,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z676,Z4502,Z676,Z676⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5276 u63 63) u86 86) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6073,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3341,(R Z7633 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3617,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z940,Z4961,Z940,Z940⟩,⟨Z1814,Z5537,Z1814,Z1814⟩,⟨Z2656,Z6821,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1189,(R (R Z5062 u84 84) u86 86),Z1189,Z1189⟩,⟨(R u7 Z1992 7),Z5654,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,(R Z6993 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z529 76),(R Z4206 u86 86),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 Z1433 90),(R Z5220 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2222 108),(R (R Z5785 u63 63) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3048 121),Z7325,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4578,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5304 u86 86),Z1659,Z1659⟩,⟨(R u109 Z2429 109),Z6511,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3386,Z7705,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z4982,Z1023,Z1023⟩,⟨(R u108 Z1859 108),(R (R Z5571 u63 63) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2703,Z6853,Z2703,Z2703⟩⟩,⟨⟨(R Z386 u104 104),Z3864,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1232 u86 86),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u40 Z2042 40),Z5695,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2874,Z7073,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z589 76),Z4342,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5237 u86 86),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5849 u63 63) u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u62 Z3182 62),Z7417,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4682,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,⟨Z3445,(R Z7753 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z801 76),(R Z4908 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1755,(R (R Z5472 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6762 u52 52),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩⟩,⟨⟨Z288,Z3750,Z288,Z288⟩,⟨(R Z1099 u18 18),Z5008,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u40 Z1925 40),(R (R Z5607 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨Z447,Z3963,Z447,Z447⟩,⟨Z1358,(R Z5154 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z5734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u104 104),Z7191,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z646 u69 69),Z4443,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1585,(R Z5262 u86 86),Z1585,Z1585⟩,⟨(R (R u109 Z2344 109) u125 125),Z6005,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3320,(R Z7591 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4931 u86 86),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1787,Z5512,Z1787,Z1787⟩,⟨Z2640,(R Z6791 u52 52),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),Z3784,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5043,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u104 104),Z5639,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2792 62),Z6937,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4142 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1388,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1388,Z1388⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7255 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z680,Z4518,Z680,Z680⟩,⟨Z1640,(R (R (R Z5284 u63 63) u86 86) u127 127),Z1640,Z1640⟩,⟨(R u126 Z2388 126),Z6127,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,(R (R Z7650 u28 28) u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3627,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z4966,Z954,Z954⟩,⟨Z1818,(R (R Z5541 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2660,Z6832,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5069 u84 84) u86 86),Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u63 63),(R Z7000 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4218 u86 86),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1469,(R Z5224 u86 86),Z1469,Z1469⟩,⟨Z2230,Z5798,Z2230,Z2230⟩,⟨(R Z3069 u127 127),(R Z7343 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4598,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5309 u63 63) u86 86) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u127 127),Z6715,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3413,(R Z7733 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z164,Z3679,Z164,Z164⟩,⟨Z1049,Z4987,Z1049,Z1049⟩,⟨Z1871,(R (R Z5580 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2714 u84 84),Z6860,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z395 1),Z3874,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5125 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u40 Z2049 40),Z5700,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2878,Z7100,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z593 76),Z4358,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 Z1515 62),(R Z5242 u86 86),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5856 u63 63) u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u62 Z3193 62),(R Z7434 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z774,Z4698,Z774,Z774⟩,⟨Z1724,Z5438,Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z6738 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z7767 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z4917 u84 84),Z811,Z811⟩,⟨Z1759,Z5488,Z1759,Z1759⟩,⟨(R u82 Z2590 82),Z6768,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3756,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u40 Z1937 40),Z5612,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2770 u125 125),Z6894,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4086,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1369,(R Z5172 u84 84),Z1369,Z1369⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨(R u57 Z2942 57),(R Z7217 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z656,(R (R Z4467 u63 63) u127 127),Z656,Z656⟩,⟨(R Z1603 u127 127),(R Z5266 u86 86),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2348,Z6035,Z2348,Z2348⟩,⟨Z3324,(R Z7603 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨Z919,(R Z4935 u86 86),Z919,Z919⟩,⟨Z1792,Z5517,Z1792,Z1792⟩,⟨Z2645,(R Z6808 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3805,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z5052,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,Z5643,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z6964,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4162 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R Z5209 u86 86),Z1392,Z1392⟩,⟨Z2209,(R (R Z5773 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u57 Z3020 57),(R Z7270 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4539,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1650,(R Z5295 u86 86),Z1650,Z1650⟩,⟨(R u126 Z2394 126),(R Z6409 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,(R Z7689 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R Z966 u84 84),Z4973,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1831 40),Z5548,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2664,(R Z6839 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3840,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1205,(R Z5096 u84 84),Z1205,Z1205⟩,⟨(R u71 Z2021 71),(R (R Z5671 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,(R Z7020 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z578 76),(R Z4243 u86 86),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1473,(R Z5229 u86 86),Z1473,Z1473⟩,⟨Z2241,(R (R Z5810 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7360 u28 28) u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4618 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5418,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6721 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3692,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1072 u69 69) u86 86),Z4991,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R Z1895 u45 45),Z5587,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2718 u84 84),Z6866,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z405 1),Z3878,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5133 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u40 Z2054 40),Z5705,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2905,(R Z7130 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4367 u63 63) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1554,(R (R (R Z5246 u63 63) u86 86) u127 127),Z1554,Z1554⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5860,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u126 Z3207 126),(R Z7446 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z782,Z4710,Z782,Z782⟩,⟨Z1735,(R (R Z5453 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,(R Z7801 u52 52),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4922 u86 86),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1763,(R (R Z5498 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u82 Z2602 82),(R Z6777 u52 52),(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z305 7),Z3762,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,Z5618,Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z6900,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4098,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1376,(R Z5176 u84 84),Z1376,Z1376⟩,⟨(R Z2159 u44 44),(R (R Z5746 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2948 57),(R Z7238 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,Z4478,Z665,Z665⟩,⟨Z1614,(R Z5272 u86 86),Z1614,Z1614⟩,⟨(R u62 Z2365 62),Z6059,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,Z7612,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4956,Z926,Z926⟩,⟨Z1802,Z5522,Z1802,Z1802⟩,⟨Z2649,Z6812,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5058 u84 84) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5649 u63 63) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2821 u86 86),Z6975,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 Z1424 90),(R Z5213 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2216 108),Z5779,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3033 57),(R Z7297 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4562,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1654 u94 94),(R Z5300 u86 86),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2423 u45 45),(R Z6495 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3380,(R (R Z7695 u28 28) u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z4978 u63 63) u127 127),Z976,Z976⟩,⟨(R u108 Z1852 108),Z5566,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2695,(R (R Z6846 u28 28) u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R Z5104 u84 84),Z1228,Z1228⟩,⟨(R u40 Z2031 40),Z5687,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2863,(R Z7058 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4322,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1490,(R Z5233 u86 86),Z1490,Z1490⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5842 u63 63) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3119 u122 122),(R Z7381 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4662,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5425,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,Z6728,Z2490,Z2490⟩,⟨Z3428,(R (R Z7746 u28 28) u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3708,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z4998,Z1078,Z1078⟩,⟨(R u109 Z1902 109),Z5596,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2741,Z6873,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z422 65),(R Z3903 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5711,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2913,Z7145,Z2913,Z2913⟩⟩,⟨⟨(R u109 Z629 109),Z4414,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1559,(R Z5252 u86 86),Z1559,Z1559⟩,⟨(R u109 Z2326 109),(R (R Z5867 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3303 126),Z7471,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z788,(R (R Z4719 u63 63) u127 127),Z788,Z788⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6749,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R (R Z4731 u63 63) u127 127),Z798,Z798⟩,⟨Z1751,Z5466,Z1751,Z1751⟩,⟨Z2560,Z6757,Z2560,Z2560⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨Z1092,Z5005,Z1092,Z1092⟩,⟨(R u109 Z1914 109),Z5604,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z3935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5146 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z5719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u104 104),(R Z7178 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u109 Z638 109),Z4425,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1581,(R Z5258 u86 86),Z1581,Z1581⟩,⟨(R u109 Z2336 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4927 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5509,Z1771,Z1771⟩,⟨Z2632,Z6786,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z3780,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5038,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,Z5635,Z1960,Z1960⟩,⟨(R u62 Z2787 62),Z6925,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4119 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1385,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1385,Z1385⟩,⟨(R u108 Z2173 108),(R (R Z5751 u63 63) u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z2962 121),(R Z7249 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z677,Z4506,Z677,Z677⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5278 u86 86),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6075,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3351,Z7636,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z4963,Z941,Z941⟩,⟨Z1815,Z5538,Z1815,Z1815⟩,⟨Z2657,Z6822,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R (R Z5063 u84 84) u86 86),Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z5656,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,(R Z6994 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z532,(R Z4209 u86 86),Z532,Z532⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u108 Z2223 108),Z5786,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3058 121),(R Z7333 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5306 u63 63) u86 86) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2431 109),(R Z6527 u52 52),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3388,(R Z7710 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1032,Z4984,Z1032,Z1032⟩,⟨Z1860,Z5573,Z1860,Z1860⟩,⟨Z2704,(R Z6854 u52 52),Z2704,Z2704⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R Z1233 u84 84),(R Z5117 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u40 Z2044 40),Z5696,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2875 u127 127),Z7075,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4343,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u62 Z1504 62),(R Z5238 u86 86),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2279 108),Z5850,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 Z3183 62),Z7420,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4689 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,Z5434,Z1714,Z1714⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R (R Z7757 u28 28) u52 52),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z802 76),(R Z4909 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1756,Z5474,Z1756,Z1756⟩,⟨(R (R Z2584 u18 18) u52 52),Z6763,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩⟩,⟨⟨Z291,Z3752,Z291,Z291⟩,⟨Z1100,Z5009,Z1100,Z1100⟩,⟨(R u40 Z1928 40),Z5608,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2766 u125 125),(R Z6891 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z458,Z3967,Z458,Z458⟩,⟨Z1361,(R Z5155 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),(R Z7192 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z652,Z4450,Z652,Z652⟩,⟨Z1600,(R Z5263 u86 86),Z1600,Z1600⟩,⟨(R (R u109 Z2345 109) u125 125),Z6007,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4932 u86 86),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨Z2642,Z6792,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u104 104),Z5640,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2795,Z6939,Z2795,Z2795⟩⟩,⟨⟨Z509,(R Z4146 u84 84),Z509,Z509⟩,⟨Z1389,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1389,Z1389⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z683,Z4526,Z683,Z683⟩,⟨Z1641,(R Z5292 u86 86),Z1641,Z1641⟩,⟨(R u126 Z2390 126),Z6191,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7651 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3633,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z958,Z4967,Z958,Z958⟩,⟨(R u40 Z1819 40),Z5544,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2661,Z6833,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1199,(R (R Z5070 u84 84) u86 86),Z1199,Z1199⟩,⟨(R u71 Z2016 71),Z5666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z7002,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4234 u86 86),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1470,(R Z5225 u86 86),Z1470,Z1470⟩,⟨Z2232,Z5800,Z2232,Z2232⟩,⟨Z3071,Z7346,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4602,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,(R Z5310 u86 86),Z1680,Z1680⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3415,(R Z7734 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3689,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1064,Z4988,Z1064,Z1064⟩,⟨Z1883,(R (R Z5583 u63 63) u127 127),Z1883,Z1883⟩,⟨(R Z2715 u84 84),(R Z6861 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u40 Z2050 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2888 40),(R Z7105 u52 52),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z599,Z4359,Z599,Z599⟩,⟨(R u62 Z1516 62),(R Z5243 u86 86),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5857,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7437,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z778,Z4702,Z778,Z778⟩,⟨Z1726,(R (R Z5442 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6739,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3458,(R (R Z7768 u28 28) u52 52),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4918 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨(R u82 Z2596 82),(R Z6769 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3757,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z1940 40),Z5613,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4093,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,(R Z5173 u84 84),Z1372,Z1372⟩,⟨Z2141,Z5741,Z2141,Z2141⟩,⟨(R u57 Z2943 57),Z7219,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z657,Z4470,Z657,Z657⟩,⟨(R Z1604 u127 127),(R (R (R Z5267 u63 63) u86 86) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),Z6039,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,Z7605,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R (R (R Z4936 u63 63) u86 86) u127 127),Z921,Z921⟩,⟨Z1794,Z5518,Z1794,Z1794⟩,⟨Z2646,Z6809,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3811,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5053 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u104 104),(R (R Z5646 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4167 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R Z5210 u86 86),Z1393,Z1393⟩,⟨(R Z2210 u44 44),Z5775,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3021 57),Z7275,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4543,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1651,(R Z5296 u86 86),Z1651,Z1651⟩,⟨Z2401,(R Z6411 u28 28),Z2401,Z2401⟩,⟨Z3375,(R Z7690 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4975,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1846 108),Z5549,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2665,(R Z6840 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3854,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1206,(R Z5100 u84 84),Z1206,Z1206⟩,⟨(R u71 Z2022 71),Z5674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z7040,Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4246 u86 86),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1484,(R Z5230 u86 86),Z1484,Z1484⟩,⟨(R u108 Z2269 108),Z5811,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7361 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4619 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5419,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2481 108),Z6723,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3694,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u69 69) u86 86),Z4992,(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨(R Z1897 u45 45),Z5588,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2719,(R Z6867 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5134 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u40 Z2055 40),(R (R Z5706 u63 63) u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2908,(R (R Z7135 u28 28) u52 52),Z2908,Z2908⟩⟩,⟨⟨(R Z625 u45 45),Z4382,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1555,(R Z5247 u86 86),Z1555,Z1555⟩,⟨(R u108 Z2289 108),(R (R Z5861 u63 63) u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7451 u28 28) u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4711,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1736,Z5454,Z1736,Z1736⟩,⟨(R u121 Z2538 121),Z6745,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,Z7820,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4923 u86 86),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1764,(R (R Z5502 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u82 Z2605 82),Z6780,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 Z306 7),Z3763,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,(R (R Z5624 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u62 Z2780 62),(R Z6907 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4111,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1377,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨(R Z2160 u44 44),Z5747,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2955 121),Z7240,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z666,Z4486,Z666,Z666⟩,⟨Z1620,(R Z5273 u86 86),Z1620,Z1620⟩,⟨(R u62 Z2367 62),(R Z6063 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z4957,Z928,Z928⟩,⟨Z1805,Z5526,Z1805,Z1805⟩,⟨Z2651,Z6815,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5059 u84 84) u86 86),Z1182,Z1182⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5651 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5215 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2217 108),(R (R Z5782 u63 63) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3034 57),Z7298,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4566,Z705,Z705⟩,⟨(R Z1655 u94 94),(R Z5301 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6497,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4979,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u108 Z1853 108),Z5568,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2697,(R Z6847 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5105 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u40 Z2035 40),Z5691,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2864,Z7059,Z2864,Z2864⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4327,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5234 u63 63) u86 86) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2273 108),(R (R Z5846 u63 63) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7412,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4663,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5430 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2493 108),(R Z6729 u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3430,(R Z7748 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1079,Z4999,Z1079,Z1079⟩,⟨Z1903,(R (R Z5597 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2744,(R Z6881 u52 52),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z424 65),Z3915,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5138 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),Z5713,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2917,Z7155,Z2917,Z2917⟩⟩,⟨⟨Z631,(R (R Z4418 u63 63) u127 127),Z631,Z631⟩,⟨Z1564,(R Z5254 u86 86),Z1564,Z1564⟩,⟨(R u109 Z2328 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u126 Z3304 126),(R Z7568 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z790 76),Z4722,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1744,Z5459,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z4904 u84 84) u86 86),Z799,Z799⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨Z2566,Z6758,Z2566,Z2566⟩⟩,⟨⟨Z284,Z3718,Z284,Z284⟩,⟨(R Z1097 u18 18),Z5006,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z1920 u69 69),Z5605,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2758,Z6888,Z2758,Z2758⟩⟩,⟨⟨Z436,Z3939,Z436,Z436⟩,⟨Z1341,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u104 104),Z7181,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u109 Z641 109),Z4430,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1582,(R Z5259 u86 86),Z1582,Z1582⟩,⟨(R u109 Z2339 109),Z6001,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4928 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5510,Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6787,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3782,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5039,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1968,Z5636,Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6933,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4122 u84 84) u86 86),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1386,(R Z5187 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2177 108),(R (R Z5752 u63 63) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2963 121),(R Z7250 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z678,(R (R Z4510 u63 63) u127 127),Z678,Z678⟩,⟨Z1637,(R Z5281 u86 86),Z1637,Z1637⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6095 u52 52),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3352,(R Z7644 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,Z4964,Z942,Z942⟩,⟨Z1816,Z5539,Z1816,Z1816⟩,⟨Z2658,(R Z6829 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5066 u84 84) u86 86),Z1193,Z1193⟩,⟨(R u7 Z1995 7),Z5659,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2847 u63 63),(R Z6995 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z535,(R Z4211 u86 86),Z535,Z535⟩,⟨Z1447,(R Z5222 u86 86),Z1447,Z1447⟩,⟨(R u108 Z2224 108),(R (R Z5787 u63 63) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3059 121),(R Z7341 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4586 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5307 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2438 109),Z6529,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3390,Z7715,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,Z4985,Z1044,Z1044⟩,⟨(R u108 Z1864 108),(R (R Z5576 u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2706,Z6856,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5120 u84 84),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u40 Z2047 40),(R (R Z5697 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2876 u127 127),Z7096,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4347,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u62 Z1509 62),(R Z5240 u86 86),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2280 108),(R (R Z5851 u63 63) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3191 62),(R Z7421 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,(R (R Z4691 u63 63) u127 127),Z758,Z758⟩,⟨Z1720,Z5436,Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z6735,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,(R Z7758 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R Z4910 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨(R (R Z2586 u18 18) u52 52),Z6764,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3753,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R Z1101 u18 18),Z5010,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1934,Z5610,Z1934,Z1934⟩,⟨(R Z2767 u125 125),Z6892,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4074,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1363 u28 28),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5737 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2939 57),Z7195,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4462,Z653,Z653⟩,⟨(R Z1601 u127 127),(R Z5264 u86 86),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6029,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3322,(R (R Z7595 u28 28) u52 52),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R Z4933 u86 86),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1790,Z5515,Z1790,Z1790⟩,⟨Z2643,Z6806,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u104 104),Z5641,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2800 126),(R Z6961 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z512,(R Z4150 u84 84),Z512,Z512⟩,⟨Z1390,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7258,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z689,Z4530,Z689,Z689⟩,⟨Z1642,(R Z5293 u86 86),Z1642,Z1642⟩,⟨(R u126 Z2391 126),Z6299,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,(R Z7676 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z4969,Z961,Z961⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨Z2662,Z6836,Z2662,Z2662⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3837,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1200,(R (R Z5071 u84 84) u86 86),Z1200,Z1200⟩,⟨(R u71 Z2018 71),Z5668,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7009,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4239 u86 86),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1471,(R Z5226 u86 86),Z1471,Z1471⟩,⟨Z2233,Z5803,Z2233,Z2233⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7353 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4610,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5311 u63 63) u86 86) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u40 Z2463 40),Z6718,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3417,(R Z7738 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3690,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1067,Z4989,Z1067,Z1067⟩,⟨(R Z1893 u45 45),(R (R Z5585 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2716 u84 84),Z6862,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5127 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u40 Z2052 40),Z5702,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2894 40),(R Z7118 u28 28),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨Z620,(R (R Z4365 u63 63) u127 127),Z620,Z620⟩,⟨(R u62 Z1520 62),(R Z5244 u86 86),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5858,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u126 Z3201 126),Z7441,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4706 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z5448,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6740,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3469,(R Z7780 u52 52),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z4919 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z5491,Z1761,Z1761⟩,⟨Z2598,Z6771,Z2598,Z2598⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3759,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1942,Z5614,Z1942,Z1942⟩,⟨Z2772,Z6898,Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4094,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1374,(R Z5174 u84 84),Z1374,Z1374⟩,⟨Z2145,(R (R Z5742 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z2945 57),Z7220,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,Z4474,Z663,Z663⟩,⟨(R Z1605 u127 127),(R Z5270 u86 86),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2362 62),Z6043,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3327,Z7606,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z4953,Z922,Z922⟩,⟨Z1797,Z5519,Z1797,Z1797⟩,⟨Z2647,Z6810,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z3818,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5055 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5647,Z1977,Z1977⟩,⟨(R u126 Z2812 126),(R Z6969 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4178 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1421 90),(R Z5211 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2212 u44 44),Z5777,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3022 57),(R Z7276 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4550 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1652,(R (R (R Z5297 u63 63) u86 86) u127 127),Z1652,Z1652⟩,⟨Z2406,(R Z6443 u52 52),Z2406,Z2406⟩,⟨Z3376,(R Z7691 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4976,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1847,(R (R Z5550 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2693,(R Z6841 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1207,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1207,Z1207⟩,⟨(R u71 Z2023 71),Z5676,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,Z7042,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4249 u63 63) u86 86) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1485,(R Z5231 u86 86),Z1485,Z1485⟩,⟨(R u108 Z2270 108),(R (R Z5816 u63 63) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3105 108),Z7370,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5421,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2486 108),Z6724,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3425,(R Z7742 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u86 86),Z4995,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u109 Z1899 109),Z5592,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2726,Z6871,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5135 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R (R Z5707 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2909,(R Z7136 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z626,Z4386,Z626,Z626⟩,⟨Z1556,(R Z5248 u86 86),Z1556,Z1556⟩,⟨(R u109 Z2323 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3301 126),Z7454,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4717 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1739,Z5455,Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R Z6746 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3475,(R Z7830 u52 52),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4924 u86 86),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1765,(R (R Z5505 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6782,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z3775,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,Z5632,Z1956,Z1956⟩,⟨(R u62 Z2781 62),Z6910,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4114,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1378,(R Z5179 u84 84),Z1378,Z1378⟩,⟨Z2161,Z5748,Z2161,Z2161⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z667,Z4490,Z667,Z667⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5274 u86 86),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z6067,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3337,(R Z7616 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z4959,Z932,Z932⟩,⟨Z1808,(R (R Z5531 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2652,(R Z6816 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3824,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1183,(R (R Z5060 u84 84) u86 86),Z1183,Z1183⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5652 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2826,Z6985,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z523 76),(R Z4193 u86 86),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1427,(R Z5216 u86 86),Z1427,Z1427⟩,⟨(R u108 Z2220 108),Z5783,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3046 121),Z7300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),(R (R (R Z5302 u63 63) u86 86) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2426 u63 63),Z6499,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3384,Z7698,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z4980,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1854,Z5569,Z1854,Z1854⟩,⟨Z2698,Z6848,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z366 71),Z3862,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5111 u84 84),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u40 Z2038 40),(R (R Z5692 u63 63) u127 127),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2872 u127 127),Z7069,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4330,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5235 u86 86),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5847,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5431,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2499 108),Z6730,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3441,(R Z7751 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z267,Z3712,Z267,Z267⟩,⟨Z1080,Z5000,Z1080,Z1080⟩,⟨(R u109 Z1905 109),Z5598,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2745,Z6882,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z427 65),Z3923,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5141 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u57 Z2099 57),Z5714,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2922,(R Z7156 u52 52),Z2922,Z2922⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4419 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1574,(R Z5255 u86 86),Z1574,Z1574⟩,⟨(R u109 Z2330 109),Z5869,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u126 Z3305 126),(R Z7576 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4726 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,Z5461,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36341 ok36341)
