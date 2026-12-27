import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162479) (lf 7674737355146901635140) (lf 90117)) (node (lf 15369281669) (lf 1053928081825431576) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 1026943871886327904) (lf 13490512069) (lf 13490512069)) (node (lf 130307900137643) (lf 7674593206973476683784) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9195012228) (lf 819740903416971292) (lf 9195012228) (lf 9195012228)) (node (lf 4228243499) (lf 1053965465221333016) (lf 4228243499) (lf 4228243499)) (node (lf 7583965257) (lf 8265042167208377647162) (lf 7583965257) (lf 7583965257)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 837769595309211702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 8265123215508996046876) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 1053952271081701448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1035937872303685643) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 1080983764853276712) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 9150639028225121796196) (lf 15504023779) (lf 15504023779)) (node (lf 3178813) (lf 882806693040783396) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 102266124582936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7181393995) (lf 837769591886659638) (lf 7181393995) (lf 7181393995)) (node (lf 16175177963) (lf 999900281473581064) (lf 16175177963) (lf 16175177963))) (node (node (lf 94567463469188) (lf 1116978478823964700) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 1080949679992406044) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 9150566947541339553850) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 7453205263087864905748) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 1116992772475125814) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638710399019) (lf 109962706092072) (lf 34638710399019) (lf 34638710399019)) (node (lf 123160135155868) (lf 8855464086054305038408) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326231) (lf 828750302701420570) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 131950455947348) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 100067101540406) (lf 13624713411) (lf 13624713411)) (node (lf 15906676963) (lf 936856482887630916) (lf 15906676963) (lf 15906676963)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 1035927976698888216) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124504285802479684) (lf 1026920777310175286) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 132507192090855) (lf 7231790286609372577804) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 927837191354269830) (lf 131950724382760) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1080969475564880044) (lf 8264961085922410414108) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509764628) (lf 8043681241621995257920) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 892989) (lf 7674737328758622568468) (lf 892989) (lf 892989))) (node (node (lf 120407194837147) (lf 1116994971229945914) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454618) (lf 1080963973643681832) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827035) (lf 1117015860944044116) (lf 1827035) (lf 1827035)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 87046200935750735069642768) (lf 1080987064931844192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6778691653) (lf 1080966176693944378) (lf 6778691653) (lf 6778691653)) (node (lf 15504007335) (lf 8781316786604770230280) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 7674737340853250474026) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 105562176487448) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 1080969471201902616) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 8855464076158700388406) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510795824) (lf 6272613637970259607564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570224147) (lf 119858311258202) (lf 5570224147) (lf 5570224147)) (node (lf 12416606357) (lf 8486367050803601473564) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278171) (lf 8412724209487914467392) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 6125057705276382412822) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1080969473014235200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575599) (lf 1026926274868150312) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 8855464095949909688410) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 891813892027105312) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 1053952275511066696) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16711983305) (lf 6125039683181291503624) (lf 16711983305) (lf 16711983305)) (node (lf 3539297) (lf 891817192172601406) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 8191291225207982391364) (lf 155659)) (node (lf 30239724216359) (lf 102258474024984) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646791) (lf 1117015864433901664) (lf 1646791) (lf 1646791)) (node (lf 1071986469458690250) (lf 7231889363602151653384) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1138699) (lf 85770967351324) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1053967664244621336) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 8855337977568157040698) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007667) (lf 7305586274501646270484) (lf 1007667) (lf 1007667))) (node (node (lf 10537312403) (lf 100064618512438) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 8634085118581622439964) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 8412697192288196706376) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7453367393773962166294) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1080973871060746312) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 1080987063388209192) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 9150666053121420951658) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7674728330355460833316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 119858310889496) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 8633913996089433210934) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 7453367386077380771848) (lf 16175177901) (lf 16175177901))) (node (node (lf 647185) (lf 105562176487464) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 864785696924631068) (lf 62126769446953) (lf 62126769446953)) (node (lf 12470404363979179180050) (lf 8855446063959214129210) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 206716307161204) (lf 7674584206371291693076) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261025489527685140) (lf 981886982408585274) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638576050203) (lf 126455380754472) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 8855491107652069310536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 1008926172358901850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 1035927981396901942) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 7674476113383164837896) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 7305766428382346068006) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 109960223064075) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 900822184887795736) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 1116992771199762486) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6124994649384040972300) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 100067101294603) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 9150404801462079504412) (lf 3959873587) (lf 3959873587)) (node (lf 1827015) (lf 8633977051981774651456) (lf 1827015) (lf 1827015)) (node (lf 1933532) (lf 6125012669280108625942) (lf 1933532) (lf 1933532))) (node (node (lf 120409073868947) (lf 105562445086784) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124061) (lf 102260219002920) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 1117018059967332436) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454623) (lf 1035953265466703883) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 981890283426496576) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 6493929528659879837704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 936849889374634032) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 123154362794008) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1026930672914726936) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 9150620988537844842550) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107217) (lf 7674566187574735667212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 125355869429860) (lf 12013707411) (lf 12013707411)) (node (lf 12349489300) (lf 900805693018800156) (lf 12349489300) (lf 12349489300)) (node (lf 104576584825608357357961242) (lf 9150593972437638709312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7231871356900223533078) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 109960223162440) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325103) (lf 981894675969933352) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 9150666044325327929434) (lf 15101304993) (lf 15101304993)) (node (lf 3211569) (lf 1071957877122252832) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 1117021359777448042) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 123156845822036) (lf 15503794375) (lf 15503794375)) (node (lf 131956832239816) (lf 7231844327605877866504) (lf 131956832239816) (lf 131956832239816)) (node (lf 3457381) (lf 936856486981271620) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 8781587036667273412678) (lf 548883)) (node (lf 88858040197222780681601030) (lf 119852807553048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 1053968768185483366) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 7305703361494888349704) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 1026906483658555403) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1117021358502264856) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 1026922976333430842) (lf 132506252353743) (lf 132506252353743)) (node (lf 111830139851395718072385586) (lf 7010456383720266088468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 30238650343447) (lf 1026920779659116598) (lf 30238650343447) (lf 30238650343447)) (node (lf 855785096552431766) (lf 8855464061865049227292) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 794717) (lf 9150566955237920948296) (lf 794717) (lf 794717)) (node (lf 3195157) (lf 7674737329858134196246) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 123154362794068) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1080989262411497512) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 101165808132128) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 828755801064947750) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 131952938975256) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634058124478159274122) (lf 8412580088802280210486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7674737322161552801800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 119855827861544) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795094032) (lf 1026915283510263836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 8855464078357723643962) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 7674593213570546450452) (lf 2039993) (lf 2039993))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 837769590141796392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321435) (lf 1026940568519524436) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 7674701303260138422298) (lf 3391773) (lf 3391773))) (node (node (lf 53328528793625) (lf 1080983766396960858) (lf 53328528793625) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 864793394579767354) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 6124985639985762959368) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342675) (lf 7674737338654227218470) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 1053944574500093976) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 7305586270103599759372) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 105564660097088) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 8412553052910864777244) (lf 1466531) (lf 1466531)) (node (lf 14967005335) (lf 1008911876090396736) (lf 14967005335) (lf 14967005335)) (node (lf 1818814) (lf 7674539171474529533974) (lf 1818814) (lf 1818814))) (node (node (lf 8043618171440365453450) (lf 1026926274868150279) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1035930175722176552) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332555735073) (lf 1080992560946430036) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309863) (lf 7305676353091263610912) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079196) (lf 1053967666459263076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 1053947877464555584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175128805) (lf 7305586267904576503816) (lf 16175128805) (lf 16175128805)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134925950981) (lf 126450682494987) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062944631225090188) (lf 123151745450008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 7379562422871689527354) (lf 16040845519) (lf 16040845519)) (node (lf 16175177937) (lf 882806691430170636) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013756563) (lf 128654404042759) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8633977032190565351452) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 9150611986836148224064) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 7305676347593705472022) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682637) (lf 981894679258415176) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 1080973869248479272) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 8191237162221244547104) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 94568469200920) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 131952938975316) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 828752500516749320) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 1071965575314260038) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 128649974317080) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712329) (lf 1117021361992040554) (lf 1712329) (lf 1712329)) (node (lf 893035) (lf 882806691161735176) (lf 893035) (lf 893035))) (node (node (lf 1663115) (lf 1053928084040663068) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 900805692213231644) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670280) (lf 8265123232001670463546) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 15168323762) (lf 828750302298767380) (lf 15168323762) (lf 15168323762))) (node (node (lf 100615985488019) (lf 1053942377691824182) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 9150666010240467468316) (lf 136902151184567) (lf 136902151184567)) (node (lf 761885) (lf 8855446071655795523656) (lf 761885) (lf 761885)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 126452897726548) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1117024657037197352) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 101166210834470) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211591) (lf 8781442903887011250214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 100061195714584) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5033730061) (lf 8412616117599299239990) (lf 5033730061) (lf 5033730061)) (node (lf 62129856897071) (lf 5534689831825006821388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 1116987276057837596) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 8855491099955487916090) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007725) (lf 936849887495585812) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 1008906378532012072) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 1026943867054456916) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 6125057710773940551712) (lf 3522845) (lf 3522845))) (node (node (lf 35736342700049) (lf 1026943869671735392) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021443) (lf 1008908582655885370) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427854647335) (lf 7231790284410349322248) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 828759099868315690) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 11543830552) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 105558753935384) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8855446061760190873654) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 6125012663782550487052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 109962706640968) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7379562406379015110684) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 1080969471202066496) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 7231844335302459260950) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 900825483422728232) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457250336) (lf 8855446081551400173658) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 7453277327278972731424) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 981894681473007688) (lf 1630279) (lf 1630279)) (node (lf 16175128777) (lf 6125012661583527231496) (lf 16175128777) (lf 16175128777)) (node (lf 3440993) (lf 7674737344151785357360) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 136348770959384) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 1008926169741606936) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 8855301948771138011194) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919390896) (lf 7305793435686459179020) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46730922074131) (lf 131952939163760) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578662) (lf 1026906483659014172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 981894675970031688) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 1026930675263766600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187619047702576) (lf 131948912214056) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 9150666047623862812768) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 900805692213133336) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 1035947772606201946) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 8781388844198808289288) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 7305793463174249873470) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8191246189211708604484) (lf 155653)) (node (lf 1026915284114751620) (lf 1080949679992307736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1035951071141085280) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 8191102041038283653128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 109960357789828) (lf 837755301658050588) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468971) (lf 1080987063388209176) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 8412616119798322495546) (lf 7584096337) (lf 7584096337)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 837769595577647158) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 8412697168098940895260) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 1080973869248577608) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 1071957876451164182) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1053952273028038728) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1117012562409111592) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 9150666049822886068324) (lf 15772459235) (lf 15772459235)) (node (lf 3195197) (lf 891813892295540772) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 105564659515416) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8043618185729653817398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1071957875511640072) (lf 15906726117) (lf 15906726117))) (node (node (lf 94568470126730) (lf 11543863336) (lf 94568470126730) (lf 94568470126730)) (node (lf 35737416622121) (lf 1116978477548240924) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 8412724206189379584058) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 900822189115768890) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399003) (lf 11543412776) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 9150611991234194735176) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7010483408616565243930) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 131950724382804) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 981884785868357686) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 5903588682303826657288) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 936849888703545382) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 9059893259) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 1053942375476805656) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285802479628) (lf 1035927976699134006) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194347) (lf 7453151215494289850380) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 136348502523944) (lf 1140957193) (lf 1140957193)) (node (lf 131954281685166) (lf 8412535038512355262492) (lf 131954281685166) (lf 131954281685166)) (node (lf 1827027) (lf 8265042170506912530496) (lf 1827027) (lf 1827027)) (node (lf 761917) (lf 8191246162823429537812) (lf 761917) (lf 761917))) (node (node (lf 102814874558611) (lf 1116994971498381370) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 1116992771199516712) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070879) (lf 1035953265466703956) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 6494001599448057430048) (lf 3178789) (lf 3178789))) (node (node (lf 87046201075363972919787536) (lf 1117015861950873696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5704818693) (lf 1116994973712973882) (lf 5704818693) (lf 5704818693)) (node (lf 16040911047) (lf 5682272789415183171592) (lf 16040911047) (lf 16040911047)) (node (lf 3440987) (lf 882806693846089776) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 109960223064088) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1116998268757737496) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 9150611981338590085174) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 7010483400919983849484) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570256915) (lf 119858311290970) (lf 5570256915) (lf 5570256915)) (node (lf 12013838485) (lf 8633941003393546321948) (lf 12013838485) (lf 12013838485)) (node (lf 52232909905995) (lf 8486511185782886891584) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 828752501456273430) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 1116998269764829248) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 1035933474257109032) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 9150612001129799385178) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 909828290536620064) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 1080992562489983082) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 1080973873275338824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081609) (lf 6493974564656153624584) (lf 16712081609) (lf 16712081609)) (node (lf 3375461) (lf 936853188446388286) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 7674755370644922777670) (lf 286731)) (node (lf 56628003282983) (lf 105557411561496) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 1053967668673855588) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458690218) (lf 7305676339897124077576) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 106507) (lf 85771235786780) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1080989262411497496) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 9150485882748046737466) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 100064886947894) (lf 10537312389) (lf 10537312389)) (node (lf 855785096552530086) (lf 8855446047466539712540) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 761947) (lf 8486484168583169130568) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 7674728322658879438870) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1117002667811340360) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 1117015860944044072) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 666607519493423112) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7674737337554715590692) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 123156845821976) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1053955576127045770) (lf 9150422830154240180278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 109960223064104) (lf 385055) (lf 385055)) (node (lf 62125695639569) (lf 900814493943660572) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794259) (lf 9150593969139103825978) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 828753600833699860) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261021641035644936) (lf 1008908580172857402) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 128654404042792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312652513787934) (lf 9150639012831959007304) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244315) (lf 7674593216869081333786) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1008926172627337306) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1053942379906416694) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 5534689829625983565832) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 7305793449980110340134) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 9060384779) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 102260219002904) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 8265123229802647207990) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 6272568601973985820684) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731785) (lf 100067101990966) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 7379535384781250838556) (lf 3691405347) (lf 3691405347)) (node (lf 1826967) (lf 8855337980866691924032) (lf 1826967) (lf 1826967)) (node (lf 16040845503) (lf 7010456384819777716246) (lf 16040845503) (lf 16040845503))) (node (node (lf 6862900449933387776138) (lf 981890280943468608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575901) (lf 981886979388424232) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1053968763756265556) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 7674593220167616217120) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454621) (lf 1053967664244621319) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 1008911881190768704) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 828744803935240200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 999900284157935664) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 123154631229464) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 1035937872303685656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 8855491097756464660534) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 828753600296828940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 126455380754439) (lf 14161191059) (lf 14161191059)) (node (lf 101167016476820) (lf 8265042150715703230492) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357895706) (lf 8486529200181396406336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 109956800512011) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 1008916274136809512) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 8486529217773582450784) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 7305766425083811184672) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 1117024658043895920) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 125355869110356) (lf 15503777987) (lf 15503777987)) (node (lf 136354878750920) (lf 7305631303900850290696) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506533) (lf 1071964475802632260) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3506545) (lf 8191291228506517274698) (lf 548899)) (node (lf 88859811084653856798556166) (lf 123151745089560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 1080990365949755494) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 7453277314084833198088) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 1026906486276390940) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751240) (lf 1053944574500307002) (lf 123159329751240) (lf 123159329751240)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 1026920779927552054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855784546461073558) (lf 9150611967044938924060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 8412724213885960978504) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 123151745449995) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1117018059967332392) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 101165808181280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 7674611237864660615206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 136350985551896) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 8633941017687197483062) (lf 5436432453) (lf 5436432453)) (node (lf 62129856929871) (lf 8191246156226359771144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695883) (lf 123154362794024) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 1035922482765021212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 9150611983537613340730) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 8191102047635353419796) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 900819985864507432) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195679) (lf 1053962166686400596) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7305793443383040573466) (lf 3440925) (lf 3440925))) (node (node (lf 35736342732825) (lf 1117012563415990362) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 900822191598796858) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8191246172719034187814) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1080966172666970136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 8412724203990356328502) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 7453160222693544607756) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 105564659515403) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 8633913981795782049820) (lf 1466515) (lf 1466515)) (node (lf 122059885166742) (lf 1026926274868314176) (lf 122059885166742) (lf 122059885166742)) (node (lf 15973728446) (lf 6125039690877872898070) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618172539877081226) (lf 1026926277217255488) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 1053944574500093992) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 1117021358502264916) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375401) (lf 828759099197227040) (lf 3375401) (lf 3375401))) (node (node (lf 123158188531870) (lf 1080989263955099748) (lf 123158188531870) (lf 123158188531870)) (node (lf 1026930679425286276) (lf 1080969475228827712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999717) (lf 7674521149379438624776) (lf 16711999717) (lf 16711999717)) (node (lf 3342687) (lf 7453367408067613327408) (lf 3342687) (lf 3342687)))) (node (node (node (lf 22541666230281) (lf 128651921014808) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693858444) (lf 125351037141016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 864793388674187322) (lf 1712209) (lf 1712209)) (node (lf 16175177905) (lf 909828289194442764) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 128654404280426) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 8855337961075482624028) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 9150620994035402981440) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 8781415873493153955862) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 1008916276754251848) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 123151745450024) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7674737335355692335136) (lf 3424567) (lf 3424567))) (node (node (lf 55528088969251) (lf 819740897712504856) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453701) (lf 136350985551956) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7231862342004387381256) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 936859785516154954) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 131948911853592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399305) (lf 1117024660526923888) (lf 14027399305) (lf 14027399305)) (node (lf 7584194661) (lf 891813890416492552) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887580933094851559428) (lf 1080949681536499740) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 1008892084880736284) (lf 16040452263) (lf 16040452263)) (node (lf 131956429430984) (lf 8412697184591615311930) (lf 131956429430984) (lf 131956429430984)) (node (lf 991349) (lf 7010483405318030360596) (lf 991349) (lf 991349))) (node (node (lf 12282159251) (lf 1080963975187660854) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 100067101294632) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 9150593976835685220424) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 8781587010278994346006) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 126450682986507) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 837769597792239670) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 936839990213214246) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 855785095410728998) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 981884780365135896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241787973) (lf 8633977046484216512566) (lf 6241787973) (lf 6241787973)) (node (lf 110620845065368920025317422) (lf 5903624713299868942348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 6863008536317934354460) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879316) (lf 9150639005135377612858) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007709) (lf 7305793440084505690132) (lf 1007709) (lf 1007709))) (node (node (lf 85232590831888008332066826) (lf 1053944576715079738) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1026920777309929512) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 1035951066443415636) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 6493992592248802672672) (lf 3178785) (lf 3178785))) (node (node (lf 53328528744465) (lf 1035951068658057312) (lf 53328528744465) (lf 53328528744465)) (node (lf 5704851525) (lf 1026922981165400122) (lf 5704851525) (lf 5704851525)) (node (lf 13208400242012121219110) (lf 7305577260705321746440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 7305703380186586021930) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 11543863320) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 1008911876090232856) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 9150593966940080570422) (lf 7449731143) (lf 7449731143)) (node (lf 62129722499121) (lf 6272586616372495335436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 11543412743) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 864776895999770652) (lf 12550824099) (lf 12550824099)) (node (lf 16711950537) (lf 1116998268757901376) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 105558753935400) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401323032608) (lf 9150593986731289870426) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522857) (lf 7674638256163890004000) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 1053968763756265483) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 1008916279237279816) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711999689) (lf 7010456377123196321800) (lf 16711999689) (lf 16711999689)) (node (lf 3473761) (lf 8191246178216592326704) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79790579942186610048679940) (lf 85770966990876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1026940568519524376) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 9150449853951027707962) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 7674737324360576057356) (lf 958515) (lf 958515))) (node (node (lf 46731190509587) (lf 131952939196528) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 1053928081825890332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 1008916274136907848) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 1026930672914726923) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702560) (lf 136347495596072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913024035) (lf 8855473108646722584676) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 828759099465662500) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 85767544340504) (lf 15369281699) (lf 15369281699)) (node (lf 1477224663142154308) (lf 1053962171115716698) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288167125515646877738) (lf 828753600028393480) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 8191237178713918963774) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 8781541999571487998020) (lf 286725)) (node (lf 1368103) (lf 11543052312) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1053965469650600032) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962027) (lf 6494019600652427411464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 109960357789828) (lf 837755301926486044) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 1117015860944044056) (lf 4228243495) (lf 4228243495)) (node (lf 7583965201) (lf 8486403096093294919738) (lf 7583965201) (lf 7583965201)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046450943836164) (lf 864791193073483830) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1117002666804412488) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7305766419586253045782) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1053952273296474184) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1026943867054456872) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 936849888569327652) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 109962706092056) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 8264979114614571089974) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726061) (lf 7305766411889671651336) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 100064618266664) (lf 253969) (lf 253969)) (node (lf 62125695688745) (lf 819749700650844188) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586627) (lf 8486511182484352008250) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 8191075026037589147668) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 900822189384204346) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064487963) (lf 119858310889512) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690034767) (lf 8634112164368642523208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 7305631313796454940698) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 136348502523988) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1008906383632629814) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 7231754255613330292744) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 9060024331) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 1080963973643681816) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124504285399777292) (lf 1053942375477051446) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175194343) (lf 5682272791614206427148) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 136348770959400) (lf 2214731789) (lf 2214731789)) (node (lf 131954281685164) (lf 8633895967397272535068) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728711) (lf 8412616123096857378880) (lf 1728711) (lf 1728711)) (node (lf 14020074998952721350716) (lf 5903651740395191353366) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 120407060603027) (lf 900825487650652224) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 864793387331960872) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070927) (lf 1053967664244621396) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 828753601639006240) (lf 3195173) (lf 3195173))) (node (node (lf 106113677910173) (lf 1117015862219309152) (lf 106113677910173) (lf 106113677910173)) (node (lf 6778560517) (lf 900825490133680192) (lf 6778560517) (lf 6778560517)) (node (lf 16040911015) (lf 5903633718300100444168) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 891813893100847152) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 9060384792) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 109956800512024) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 8634112154473037873206) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792527724592) (lf 7305631306099873546252) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10134659219) (lf 123156846174304) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 8855301932278463594524) (lf 12416491669) (lf 12416491669)) (node (lf 52232909840411) (lf 8634085138372831739968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1116998270033264704) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 1080969471201902632) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 936849888300892192) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 1080992562758418538) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 1117002670294368328) (lf 13490512067) (lf 13490512067)) (node (lf 1117024664420122824) (lf 828750301493461000) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391845) (lf 891820490707484740) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 8191264204709729747014) (lf 548875)) (node (lf 56628540153895) (lf 109955994943512) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1080989266438127716) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458493610) (lf 828759097586614280) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 221195) (lf 981870489734168604) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1117018059967332376) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 981886979388637242) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059))) (node (node (lf 85771907383428) (lf 981884783385329718) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096552530070) (lf 9150593952646429409308) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6241869853) (lf 8634058121173113978952) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 8191237156723686408214) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 119855827861588) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 1035953265466703912) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 666607519896076296) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 8191246171619522560036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 125355869110296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1053962173398212746) (lf 864791189650931766) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080994218402152620) (lf 8191237149027105013768) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 94568469659676) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 8486529196882861523002) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 7231871355800711905300) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261025489527685128) (lf 1008908580441292858) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 94905178124558541550665770) (lf 131952938975272) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576312102422429726) (lf 9150666034429723279432) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083))) (node (node (lf 53328528793629) (lf 1035947770123173978) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 1080963977670688822) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 5903624711100845686792) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 7674728331454972461094) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 119855827861515) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 1008908577555300376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 8412697182392592056374) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 828744804203675660) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 102266125246522) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 837755298235498524) (lf 1499315) (lf 1499315)) (node (lf 1630359) (lf 9150485886046581620800) (lf 1630359) (lf 1630359)) (node (lf 1949918) (lf 7305604289999667413014) (lf 1949918) (lf 1949918))) (node (node (lf 8043492070650799079562) (lf 1008911878707740736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1423172670715281436) (lf 1008908577555300392) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1843297) (lf 1080990361923141716) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191102054232423186464) (lf 3227943) (lf 3227943))) (node (node (lf 105563922088092) (lf 1053967666190827620) (lf 105563922088092) (lf 105563922088092)) (node (lf 125357748953282) (lf 1026926279700283456) (lf 125357748953282) (lf 125357748953282)) (node (lf 127008828350631) (lf 7010438362724686807048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211615) (lf 1071957878195994672) (lf 3211615) (lf 3211615)))) (node (node (node (lf 22541666164741) (lf 125353386082328) (lf 22541666164741) (lf 22541666164741)) (node (lf 1062946280693907620) (lf 1053952271081603096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 9150639002936354357302) (lf 14966972615) (lf 14966972615)) (node (lf 16175194321) (lf 7231916387398939181068) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 126455381024870) (lf 10403111059) (lf 10403111059)) (node (lf 11946721428) (lf 8412616103305648078876) (lf 11946721428) (lf 11946721428)) (node (lf 104576584816600607743361050) (lf 8634103152771341254720) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 109960491597896) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 1026930672914726952) (lf 12819292335) (lf 12819292335)) (node (lf 15101206689) (lf 8634103170363527299168) (lf 15101206689) (lf 15101206689)) (node (lf 3309873) (lf 7305793446681575456800) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 1117024658312331376) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 126455380754516) (lf 15503843527) (lf 15503843527)) (node (lf 136355549855944) (lf 7674566185375712411656) (lf 136355549855944) (lf 136355549855944)) (node (lf 3539301) (lf 936857586492899398) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 125351036780568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 1117019162968784998) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 7674638242969750470664) (lf 7584194667) (lf 7584194667))) (node (node (lf 1269899) (lf 1035913685262712860) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 94568469299228) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773448) (lf 1080966172667183162) (lf 131955422773448) (lf 131955422773448)) (node (lf 1859763) (lf 6125039689778361270292) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 1035927978913873974) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526455) (lf 8855491083462813499420) (lf 12953526455) (lf 12953526455)) (node (lf 761941) (lf 8486511190180933402696) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 7674755344256643710998) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 123154631229524) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 1117019159478976552) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 891800695404544032) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 864791188308672536) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436432397) (lf 9150449851752004452406) (lf 5436432397) (lf 5436432397)) (node (lf 62129856929839) (lf 8781541966586139164680) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302663) (lf 123154631229480) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 1053936881274535964) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995625029) (lf 8855473085556978401338) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 7231916391796985692180) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 1026922978950807610) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 100061195714600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321423) (lf 1080983764853276756) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 7674728324857902694426) (lf 3473693) (lf 3473693))) (node (node (lf 53328528777241) (lf 1117012563684425818) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512387) (lf 102266124795962) (lf 4899512387) (lf 4899512387)) (node (lf 56631493189671) (lf 828743704423596040) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 7674755353052736733222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 85770966892568) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1116994970222805016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 7674521151578461880332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 105564660129856) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8855274910680699322396) (lf 12550856883) (lf 12550856883)) (node (lf 1843401) (lf 1035933474257272896) (lf 1843401) (lf 1843401)) (node (lf 15973728446) (lf 6493974572352735019030) (lf 15973728446) (lf 15973728446))) (node (node (lf 1286173) (lf 1026926274868150283) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 1080966172666970152) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348640) (lf 1117024657037197396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408169) (lf 7231916398394055458848) (lf 3408169) (lf 3408169))) (node (node (lf 123158188531868) (lf 1080989264223535204) (lf 123158188531868) (lf 123158188531868)) (node (lf 125357547602052) (lf 1116998272247857216) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504023753) (lf 8191029983444245594120) (lf 15504023753) (lf 15504023753)) (node (lf 3375457) (lf 7674728336952530599984) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 131950455947288) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 128649974677528) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 8265006138411358617658) (lf 5436465225) (lf 5436465225)) (node (lf 132507057660081) (lf 936849886958714892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 128654404042763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 981870486714220572) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 9150639008433912496192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 828759098526138390) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 1008916277022687304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 125351037141032) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8855491120846208843872) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7674755349754201849888) (lf 3522871) (lf 3522871))) (node (node (lf 55528088969221) (lf 837755296490422296) (lf 55528088969221) (lf 55528088969221)) (node (lf 40136939708425) (lf 1008926174841929818) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 7305649318299359805448) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 999913478834339920) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 136347495235608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646729) (lf 7084387493895012302902) (lf 1646729) (lf 1646729)) (node (lf 925805) (lf 909828288926007304) (lf 925805) (lf 925805))) (node (node (lf 774704907278172292) (lf 1080949681804935196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 1026906483658653724) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8634058113476532584506) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 7231844334202947633172) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 1080963975456096310) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 102266124582952) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 8486529204579442917448) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 6125039693076896153626) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 128651921014868) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 864791195556511798) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 101166881923120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 882806693175001126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1008906378532012056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315529797) (lf 8855337975369133785142) (lf 7315529797) (lf 7315529797)) (node (lf 13503521126143398363182) (lf 6272559594774731063308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695903) (lf 128651921014824) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 7084369465202851627036) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308434414017740820) (lf 9150666026733141884986) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007677) (lf 7674728321559367811092) (lf 1007677) (lf 1007677))) (node (node (lf 87421711769747) (lf 1080966174210916410) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816351084699) (lf 1035927976698888232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321375) (lf 1053965465221333076) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 828752502127362080) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 1035951066443415563) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778593349) (lf 1035930180420157498) (lf 6778593349) (lf 6778593349)) (node (lf 16040911075) (lf 7674512142180183867400) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 936849888971980842) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 100064618266648) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1026926274868150296) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 8486529194683838267446) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171728) (lf 7010456379322219577356) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 11543830612) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8265006121918684200988) (lf 12550824083) (lf 12550824083)) (node (lf 16644833480) (lf 8412697187890150195264) (lf 16644833480) (lf 16644833480)) (node (lf 3227907) (lf 7674566193072293806102) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1053947874981527616) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 981890277923356712) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321437) (lf 8486529214475047567450) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 855785095008075808) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 1080990363466727526) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 1026930677746794568) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712081637) (lf 7305604282303086018568) (lf 16712081637) (lf 16712081637)) (node (lf 3490145) (lf 8781541988576371720240) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 94568470110236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1026943867054456856) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 900822185693216826) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007735) (lf 5682272796012252938260) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 136350985674872) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 1080949679992766492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 1026930672914825288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 882806692101259286) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 1026930675532202056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1441187619047604256) (lf 1008926169741606952) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459523) (lf 9150621013826612281444) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 7305703376888051138596) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 1008892084880637976) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154248) (lf 1080983768879988826) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245323) (lf 7231871349203642138632) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 7674737351848366751806) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 7674755369545411149892) (lf 548869)) (node (lf 30239321546787) (lf 100059182333976) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614601) (lf 1080987067414872160) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 828755799051681800) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13422895238) (lf 900805696441352220) (lf 13422895238) (lf 13422895238)) (node (lf 7449468967) (lf 1035953265466703896) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 8633977048683239768122) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007699) (lf 7231799298206673846292) (lf 1007699) (lf 1007699))) (node (node (lf 10182981046451145187332) (lf 900819990092513334) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015642841255) (lf 8412724189696705167388) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 8265123239698251857992) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1080973870792310856) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 1035951066443415592) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 11543412760) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 8412553067204515938358) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177957) (lf 7305793433487435923464) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 102263909990440) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 837764099160358940) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 8634085135074296856634) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 102263641767994) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064422427) (lf 123156845821992) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034719) (lf 8855473093253559795784) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 7674566195271317061658) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 136348770959444) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1026920782142144566) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681093) (lf 7305541231908302716936) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 100064618266635) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 864793387331960856) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124504285802430476) (lf 1080963973643927606) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194319) (lf 5903633720499123699724) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 100067101958198) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 8486403099391829803072) (lf 1728663) (lf 1728663)) (node (lf 1941725) (lf 6051225692985136201750) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 105562176651328) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575931) (lf 900822184887795752) (lf 4362575931) (lf 4362575931)) (node (lf 14967070879) (lf 1080989262411497556) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 7231871362397781671968) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954589) (lf 1035953267681312868) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021381) (lf 105564659679296) (lf 55531042021381) (lf 55531042021381)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 909828291610361904) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 119855827861528) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1008916274136809496) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8855473083357955145782) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 7453205258689818394636) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 125355869397092) (lf 10403094675) (lf 10403094675)) (node (lf 12349489316) (lf 9150449837458353291292) (lf 12349489316) (lf 12349489316)) (node (lf 104576584825608357357961290) (lf 8855446067257749012544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 109956800512007) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 109956800512040) (lf 12819325111) (lf 12819325111)) (node (lf 15101305041) (lf 9150639022727563657306) (lf 15101305041) (lf 15101305041)) (node (lf 3178801) (lf 999900283084193824) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 1117021359509012586) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 119858310889556) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355549855972) (lf 7010483398720960593928) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424613) (lf 909834889216999492) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 8191291226307494019142) (lf 286739)) (node (lf 56628540137507) (lf 5637472280) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 1117018063457157220) (lf 14027399365) (lf 14027399365)) (node (lf 1062978719843958954) (lf 7231916385199915925512) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 1026906486007955484) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1080992560946429976) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595529) (lf 1008908577555513402) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 6272586620770541846548) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1008906381149601846) (lf 30238247673875) (lf 30238247673875)) (node (lf 828762948696850582) (lf 8634103132980131954716) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321749) (lf 8855419050058031251528) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 7453376400973216923670) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 119856096297044) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 1053967664244621352) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442819) (lf 720650715424620552) (lf 15772442819) (lf 15772442819)) (node (lf 3473729) (lf 8191291207615796346916) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 128654404042776) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1053962173196812426) (lf 8265006136212335362102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 8781532959386884407304) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 9060384808) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 1008900885000749084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 8634103149472806371386) (lf 1728659) (lf 1728659)) (node (lf 25233924212) (lf 7305658332095684329492) (lf 25233924212) (lf 25233924212))) (node (node (lf 1261025489527668744) (lf 1026922976333217799) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 94905178124558541550665754) (lf 136350985551912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321435) (lf 1008926169741606996) (lf 15101321435) (lf 15101321435)) (node (lf 3293467) (lf 936849887898239002) (lf 3293467) (lf 3293467))) (node (node (lf 35736342749209) (lf 1035947767908483083) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 1116992774689718326) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 6051198663690790535176) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342673) (lf 8191237165519779430438) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1026922976333217816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 8634058111277509328950) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 7231799293808627335180) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 105564659515399) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 8264979100320919928860) (lf 1532083) (lf 1532083)) (node (lf 14967005383) (lf 981890277923520576) (lf 14967005383) (lf 14967005383)) (node (lf 1949886) (lf 7453178242589612261398) (lf 1949886) (lf 1949886))) (node (node (lf 8043618172539944263818) (lf 1008911878976176192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1026922976333217832) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1117019159478976596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 828755800662294560) (lf 3260711) (lf 3260711))) (node (node (lf 123156108132508) (lf 1053967664244621323) (lf 123156108132508) (lf 123156108132508)) (node (lf 109964384813188) (lf 1035933478955040832) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071983720075411622) (lf 7231799291609604079624) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 7305766433879904206896) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 126452897726488) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693907596) (lf 1080973869248479256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9150666024534118629430) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 7674638245168773726220) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 126455380754443) (lf 12013723795) (lf 12013723795)) (node (lf 12349374612) (lf 8486403079600620503068) (lf 12349374612) (lf 12349374612)) (node (lf 122610379350227) (lf 8855464081656258527296) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 8191102048734865047574) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 981894678989979720) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292319) (lf 1053952271081603112) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714698912) (lf 8855464099248444571744) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 7674728328156437577760) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 85764591550488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 128654404042836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355549839560) (lf 8191075019440519381000) (lf 136355549839560) (lf 136355549839560)) (node (lf 3359079) (lf 999907981276201030) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 126450682626072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1080992564973011050) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 855785093397463048) (lf 7315742821) (lf 7315742821))) (node (node (lf 1400971) (lf 1035913683047514123) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 864776894657396764) (lf 16040452267) (lf 16040452267)) (node (lf 131956429430990) (lf 1116994970223018042) (lf 131956429430990) (lf 131956429430990)) (node (lf 1728691) (lf 6272613642368306118676) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 1053942377423388726) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 9150638988642703196188) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 8634085142770878251080) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8191264178321450680342) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 125353386082388) (lf 10805829783) (lf 10805829783)) (node (lf 6644342851) (lf 1117021358502264872) (lf 6644342851) (lf 6644342851)) (node (lf 13134604257418382426180) (lf 936836691275677728) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162439) (lf 7305703377987562766374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 900819985864507416) (lf 58827831861283) (lf 58827831861283)) (node (lf 7315480645) (lf 8043681236124437119030) (lf 7315480645) (lf 7315480645)) (node (lf 62129856897103) (lf 8191291192222633558024) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433735) (lf 125353386082344) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 1080958479038808092) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 9150620990736868098106) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 7305703368091958116372) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 1035930177937129530) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 981884780365135912) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 1117012562409111636) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 7674737332057157451802) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 1026943869403299936) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778560579) (lf 981886984891613242) (lf 6778560579) (lf 6778560579)) (node (lf 61029808136231) (lf 7010429355525432049672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 8191291208715307974694) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 9060024344) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 900825483422728216) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8634085132875273601078) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 8781325796003048243212) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 109962706608200) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1053947873035190336) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 828750302432985110) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1026926277485690944) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 1116994970222805032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600452128) (lf 8412724223781565628506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424553) (lf 7305703374689027883040) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 125357748953220) (lf 109962706190408) (lf 125357748953220) (lf 125357748953220)) (node (lf 16712081639) (lf 8781325793804024987656) (lf 16712081639) (lf 16712081639)) (node (lf 3408225) (lf 8191237171017337569328) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 136348502523928) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 136347495596056) (lf 3288719403) (lf 3288719403)) (node (lf 7583965263) (lf 8412580091001303466042) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 7453340366678639755276) (lf 16174948529) (lf 16174948529))) (node (node (lf 1220629) (lf 128654404313194) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1008892084881096732) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 9150666030031676768320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 1026930672914726919) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221944865) (lf 128649974677544) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806339) (lf 9150639026026098540640) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035))) (node (node (lf 1315073083908046852) (lf 864776894657298456) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535120453641) (lf 1026940573351444570) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 7453223270889304653832) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 1071971072872398928) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 100067101294616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7379535399074901999670) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 936849886690279432) (lf 893029) (lf 893029))) (node (node (lf 85771370446980) (lf 1116978478555529244) (lf 85771370446980) (lf 85771370446980)) (node (lf 8781505959783715651750) (lf 1053928081825529884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 8855419042361449857082) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 7305631310497920057364) (lf 958549) (lf 958549))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 105564659515432) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8634103157169387765832) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 128652189450324) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 900819992575541302) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 936856482484977732) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1026920777309929496) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436383245) (lf 1008906378532257846) (lf 5436383245) (lf 5436383245)) (node (lf 13503516619794991923246) (lf 7010429357724455305228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 131950455947304) (lf 1695919) (lf 1695919)) (node (lf 131953275027628) (lf 819740899725983772) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726246480931749908) (lf 900825484228100160) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 8191237155624174780436) (lf 893021) (lf 893021))) (node (node (lf 102815008792731) (lf 1080966174479351866) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 1053942375476805672) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967070927) (lf 1080987063388209236) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7231862355198526914592) (lf 3244321) (lf 3244321))) (node (node (lf 87045020344130017658339344) (lf 1053965467167572064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 1053944578929672250) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 8191020976244990836744) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 7305793452179133595690) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 102263641554968) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 1053947873035026456) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 8634103147273783115830) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171696) (lf 7305604284502109274124) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3422740499) (lf 11543863380) (lf 3422740499) (lf 3422740499)) (node (lf 12416606373) (lf 8412580074508629049372) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 9150566950839874437184) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 8191075027137100775446) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 1080969472745799744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575607) (lf 1008911876090232872) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 8634103167064992415834) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 882806692772347936) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 1080990361923141643) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1035937877001551944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175112393) (lf 6051252706886319079432) (lf 16175112393) (lf 16175112393)) (node (lf 3514795) (lf 7674755358550294872112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 819740903148535836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1035951066443415576) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 8043681238323460374586) (lf 6510223433) (lf 6510223433)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 46730922074117) (lf 136350985707640) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091763) (lf 1116978477548601372) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 1035937872303784008) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1035937874518523976) (lf 1302559) (lf 1302559)) (node (lf 1441187618913386528) (lf 1026940568519524392) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181459491) (lf 8855491123045232099428) (lf 7181459491) (lf 7181459491)) (node (lf 3522875) (lf 7453277329477995986980) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 1026906483658555416) (lf 15369347237) (lf 15369347237)) (node (lf 1477224663142137864) (lf 1117012565899018330) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407546245291) (lf 7305658325498614562824) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 7453376426261984362564) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p33522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264217421f80ce087a10ec06704390886033822084ab025c12a424d812e0932127c097049d094604b8250a053025c8144253812e094a1f7c06907dd047e032811e810f018c043409d81260272051c0930145407604a901c829b02540a6414b812a052a0a8c09502a1105e0258416a207065c857c065215d435604680db02ae04e2750c58f0065399e01b80cd22064352721c04d013d1e9e06690d4813f024c04f476980ca065c08f47638ec605640ab8e428ec7399c0ad8ea08ebf08ec3af876310621f443b48701055e026c1b987a6810301140328080a1f7062c02f82f521f544c62d683d0a25f15b424c512d8ad21b22895c19b0ac6073a894c1d703ed449e2558502a24b189413751238c861b4a3c2c7d10f091c9e4178726a1c3022c063803f013540ae0ee8202847b438411e4085812e40aa024c06300920212384c045208502b638480aca243118c060471590061c5288fc375037d44763cb86ec8f4f05540e6479b90621e9a383c09705160302216c09908591c0e05687030e0e20bc40f86ed0f3601f400383dc88630264218511b8316023488d475185ea1d4288dc0dd05ea430a88cc6f10ec1445e05687070de201fa386c70d0159445602d8125022943d609290f4a2271c0c05650a1a142084a40cc83710321a42863c677058542b602d8225007201ea3b5c6f10ed51d4602d90c70fa21d44108800f000a42b2863c05b0dea1c7c86351118cee0afa887c71b0e5542de00a80ad216e1b6a886c7d10ec5442e337903ca213039487247a18f0e1e82883c3810cde0b0a3a4c74901591c1638280aca1730ca405690b90271441601b805b0196055c03e91038e220402880d0ef06fd43fe02d80c3013601f487ec6f10df943ee06e811284730ca411c509580ce425287cc08f047143de115875910511de641b8778a1eb016c0658183037e044c38d873ea1e70b9413850f18ec61f4438050d38126098c86950ef904a1e32876c1f105d943ae146821a8d571aac3628823106e20d23acc8110eb1426e056909b00f91ab634d849f0a121ab2374c6e90f75425614690948f8320dc3e0478985520de23bbc77710821e22412c82710491c2e38580aca1d303dc17447b5906e1ed2873c1cb07191c4638888310ddd439603281a30606047a871c23b21c302b485b875e8ebb20bc3ae50df8092410a3a6c81f0e99437639f86f1903e1bc286ac05f044e4352861c05d015a430c08b50db90821dda86cc56d03a5435e023903ea1ab00dc03d46fb90621bea3b3c767056140b634886c5205a205a852c691214a1f8a869c04f01394326047805f03b6432411d874b21a320c43af50bf83960e3a3a4c703105e1be2372c045008e05ea370c7a1015a1b9438646d98e921d4436c86e10dda1e7c85f50cf8e0e02b285fd0bf00fd433605683df0e0e432e40f879aa193076c10950c780f6000c08950c58132117c06050c1a18202b238dc81f0e35430e38d881f0e0d4306384871d02251db6370876ca17f001c1ef5099812605b484c4717905e1c5a858c05d216142f603d80ad2137426c376472d90061cb285dc18902251ca641887288f2f20bc3cb50b98e5242de4188704a16b1cec0e050b381a206fc056909b0e75053e04a814ea163037436fc0ad0e0e1b7c38d8114a15f039408f50ad822601ec38b882f0dd942ae0df90a982021cf4853c8310e2142964208816a13f025c84f50a38dc21d423fcc8370ff142863a880ad0dc21c2a84fc29504a1054e04a80ed02a542761578767815a1d9c84dc82f0e054266026809ca12f019c14c909583ba086a849c0670532077410e480f8cbe1b9e373880e8823012c2085091812a054a3bac6450d9d1bae375877483d3079c0f48698a11f081417c46ad89761eec35686e98dd220aa846c513036a15523c4c78906f5422e35086a8a11304cc0af506fa0de1dda843c2cd05d141e6362855720f220d2842c7dd0dd21e441bd5083a08e00ca840c1df009e080a83fc37b05f641f63c4876f90821dba83dc7b520f320dc3eb507787d60ec240dc81b0d2141d639987b7904e1eda391c6e90e4541ce3e387df0ef941c63d987bf90821efa837c841104141b61a0834305b6093a835d0690d310ae615c80c0a0d300b40178592a0cf07b414b824ea0cb0a541265063855a06e41bf50618526093a82fc6a90aa6417641288270fb1416e00d802f079d41661a08345012e077c14a824ea0af0d6c1a0503b874e40ea82ac09908ce0e9c2185053817a073a828c79d0e3b200c38e504f87de16fc34c504d859e0b9a825c0b3017200ca824c6c50fce209c41c504783c2078c34c50458d621372041c0630836020a821c06301011f2e41787caa0830394086503f80c6021220bc063082e021281ec387058540ee04c8467085115ae2b586c8a07302641d090388823018c2088082a073117c2145037895a12bc34b903305cd40d63628379106a20dc3c55033840207ec01950318a161ad42108619205f139c36287bf205b2104419502b852e0942814c1e50499409e35a8619084217e2812c69b0d561664811c8230fcb20dc3f250218d6a142c21084eca03f141c274501d81e60532357c69b0d5d31e634d86a30d592b5663c834706962b5263ccae5069231e280dc34b17a5406635b82c906a20d1c19650178c3a14442205015841a08aa354c69b0d51) (ReplayFast.packedGroup 6 0xd3c198835b12711116198893886670234048808b0666225c28e91fb133626bc4ef91d70f8a1eac221898108890cce199895b23c61cd43d591e58122022c4cd91e5088611144ef898188fe0f044c085df13910cce19991f992720d6c8fc51fb811a024428e899b135e475c8f287ab0f8947e647791f7848e47d6167833e866747ac046809101160ccc1a488ef112e14744cd89af23ae1f143d591e50886277c23986430cf70aec33c43338d6e023404791f306620ccc1a7867b0d9e1ec432187ab23ca277a8f9c77f0d8a47c634f899aa3d7024404586130a2247ac4ef91dd0c4e1ffc4e487ad088a0f044cd51eba3d647c28f2c091011647928f8d1f1139218ac47751f18c2647b44ed91ef8c4a23ba8f6c091011e476a8f5c5110c26024404587ff0f5a47928f4c2cf06b61b44367833f052e11c432a51e78d5220943fd51e58906110a8f1c08d01160d2c0db8160a3c31f0c8efc8250d514776048808f0c4e18844e489db23b715d42fd51d988d619528ebc49f09d91e7e02f879f2196428c867800b0425475604980c0a3a7014404f51d1819e030c0668e6e87bf0f7c88e807ea39f057404d51cd8b1218228e5c51f02f9472688e807ca38f0a3c1c090c6a38b12ac27d51c3833a03b40a5501d89ee40728b1c09b22c607028e0c0f1059e052a8dfc4cb098e13ea8dec19d023d46ee0c782f5022546e62d6841307a146de255851b0a5e13ea8dac20305a20ba28aec62322b946ce0a5814f01e613ea8d8c2bf017e12528d7c0510141404e0cb838503a53a8626586d08b231644750500da01a113c22c900aa01b404c226900ca35b172434c51ab8c3a197a8d4c5930d31469e049817aa34b106c04343a987560ea434c5149a292426211ec08f050208f438680130f420f7285cc08f050242e211ec08f05020ca411e51a3874a0f3a8d0c1710d91467e23083eea33b099c050519b90021f0c273514984ce45228ccc6470d99465e16682e68817102c81f5195883a021a8c9c56503a5464629b86d0a31f069408f518da0fa0de28c5c04d0141462632686cca30f183c44c518588a21c128a4c04d22921b228c1c017013d42d638b90b4a30318848bfc6430c1945f6148866f057d45ee3b0871b21f545e6022809e8ceb19d436451778506433a8bac0bf092545ce14886cea2e3069c1b8516b809e45aa8b7c329031604e28b6c62904e145ae13180a0a2d3043407482e6a2cf1624307516587260f728b1c6fb0e7945861d283d2a2bf0c2434c515d8b06183a8add0dd0381450e8a18100907f20fc03d515981b604028abc7610e3604528aac7bf0faa154a8a9c5ad226d45468a68494a29f1184249514d8ce21b228a5c2690d9145260b9809ea28b1f7c38686ed0f4245128a3d0470405451603f800707b9450e38b870e8107011404151418fbe42d2854d0a90381443e08a910f027544fe16783448ebf033413b808f006a1d7a195c32b205903be077811ea27b0dc414e86cca1930c0c864513b87260f7a89cc1a3215d44de1cf840307a503be07782e8a26b1efc27351338e2e207288dc54d09b94456362879306f50e961d283a30d31444e0c687dea20b013c13480a0a1ff1ac418e50c9a1ca03bc1a290a186e20a74827c5370d99407e0239042a03720cc3ee8552a02f1eb4419483d907a1c12420c3bb097120fe377883d8df6026a3a7c74f0e3a045a41dc6b10bd920e6026816d013d20de02780a0906b017c850483180d2413a36cc0610db108e60478238905f0a1488d482781b6441240fc08b21fd20760c19114903709fc864407f80b601fa03dc05b00f501f602d807c8bf31acc2fc45fb8d6617ea2fbc6b30bed17d635985f489d71ad427544e78d6a139a2cdc69d0b35167634e859c8273023409c421180be084211dc08f047504ee046813a87bf01841ef409b8116026a1eec06107b90f8e03083e287c301841f0421580be085210bc05f042d084e02f8212822f017408b411580ba0452089c05d022520462419016897b1a7c25e44c18d3e130225fc69f097d12ee34f84ba88470244211432d8d6e0cb2276c6b509d913a635a84e8900f1ad480f43358d6e0cd2199c6b706650cc635b8330865f1adc19744b98d3e12e2402d01b156d167e34e859e8b2f1a742cb45998d3a1662400c82710351fce41387f28ee7209c3b94757904e1d5a3f3c8270fcd1ff641b881c8f5320dc3d44731906e1cc236ec81f0db91d1e40f87468e27207c38947df905e444a36bc82f0dad1e5641788008f271e543c9477f8f2a1dfa3adc7950eb51ce63ca87388e4b1e5439247dd8fbe1f723e3c7df0f8d1eee3ef87ba8f5b1f7c3d647378fbe1cda3fbc8110ff91fd640887f48f5720443d547a590221e923f4c8110fd11e0642087808fdf21043fb478790821fba254c7870951200e3c388068fa71e1c3e947af8f0e1eba3e8c7d110091f3e40187ce8e83200c3a046e390621b8a36dc8310db51d1641887448d8b20fc3624833907a1b1240ec8350d89205e41986c48f6320ec362478390721b12348c81d0d211e0640b869089531ec4254434d8f020d32371c7830699005637180148dbb1b7400a46db8db6005236bc6d7002942ee06e805d217543560c090d4a1d7019c8755067812e419a830c09720c1419604b90648853026421440a18126028210dc067043510ae04c842a885f)) (q (ReplayFast.packedGroup 6 0x3b1c43c81cf01fa06d43b18e3b086a137420c8ea29d97250c93d88c51d8a2284099927f13693b1e013801902193b167628ddb0126025c04a86c711fe09bc1c382e502e93b166ec88fe93db127c25d48c5918a228449080b30162024c04b8029012a086c47f8dd91bb61b1c28f929104de27144f684970702120c7988f2b05ea3b426edc093012a0b940bd4dd98126025c04a826b04e20e1c6e1c6c702f123161a48921059223fc6ed88ff124202c40498019012e00a404a88791d8a09ac1c39043043623146e18f1d1bb204947644dc385ea370c1128ec69d8b02c4014821b069e05544908093012a0b9476583871d1b3a3417a8e7d1d8a05747224ecb815e0e348c881ce9bb7024c00c8097012a0cbc3bd87e710f2376c137826b0c2618ac31281f113b24a244f44ddb87020e1c76590431e4604946ed529f8b7a1a62746c093012a3c74746815d1cb14a763d886e70cb94a6e31286c8a53318a4137480f901e1ec278fc7b11d1f1fa42cb4e5b8126025c04a8e5b1e3e057474752978fee17da94ac26f01620b0a949c1ff04e14a463638093012e0aec137528f8132025493846eb8d460b24375517f8132025c8bf528da2ba183c101869505d94a2e47b861511f54a262ba8598a50f4a1c30d861713c94a1e4e8861513a93a6e3c68e91904a1aba71fc093012a38fc7484e638d461baa71fce3f1d36056c73152858ef21dc2748ce911e454a0e13282be8dd70bec35486eb10594a060ed86d6a4ff026404a84ab0a0149f637484baa4f7009c057811ea4f302c415f495b92b61e0a93bd1fb097149d634d86a9104649ce3f287fd0d0a1662748ce9102ba397271fc15702b238fa938c4ab0a82140a937c29303ca0872936c1dd21d60a3410182bd057e189c1c282cd0d920ba4186816f208149ae146925aa4d32dd41de8b66a4cf205c86d832ca4cb07ac0f68698a4c71a640f68344a4c31f0492fc7d70aa9497604782770e15496e0ee821c87470e8c1ea85d5079d49662db83e0a4af024422a87dea4ab0a140c990cea25308948945253809a494a73bc433087e39da929c259014149460cf833b0295493e0cc80c0a49b066c060524b8516095c924c1df049948a60cc9228a48f0e1c1c18fcea48b00bc08652438aea4092920c59f247f408c35449bd895626f291ec5750b3948ee02b9160a473488c0608095068948de1e083bb12f148be917831ca46b197c919c6e7105147268e483dca46310a4308471182021c4403e522f8332135c0e945c988de1b321d5c4c907561b342e483eea45b026c87890f8a457062406e8138a4530a3c1b852278fba20ca912c0cf08961b7a911c097052a0302910c5412121487e0789090a43b1b6c37746df80ba1b7a88cd11921f1486e0ed90f8a433015c01952178b161a62900c4672401485626a83cea4270e2c0b786c8a4232b341a58c72a41f15cc2cc520d8f0e1f8a905c4ab09f94826073814aa40f0c5c186520586360e3a901c6210d9148061d383ee87af1f9c3fd43cd879a007c1eb51ff8f621b9c33251fd8d2a16c28fdc7bb106547e62838554a3db185c8f651f38f6a1f942cb868b097147c60ff82eca3df0b3c17651eb8f621fdc2fd51e5859a0baa8f1c247068947763db877aa3af160c30450ef83960e2a4efc51d1379276e3eb8552937b051c27e49afa0ba1aa24cdc7bb10561aa24adc7b7097523be41186a890a31f5c3ec87b5104a12ec34086a8888706f42ad43358906187422143318b0e161401941618a26478a044c161137a02244d7853106621f143fb88ef066a277c36691ef0c5e21444ed48ef82c226f404489af112f146c36440898112058482789bc811302244ef86b506621f143fb87bf02c226f4317885113b6187428588ef0a3e225c4cd869f102e0d2c1a491f912b523be19887c50fee02244ef862f10a2276c8f786c890a3024404786150bf1022619887c50fee43bc044455f856e0302044d1d711de05844de853b0a7a0cc43e287f7066a2144044855f0cf21b3c14780c0a3af0cc43e287f70d9a43be047862f0c86409c4ed4f2d8a12475a323c6490c8e03024e4c649018124e63548333a1de0dea0e3c1c701810cc61998161137a0cc4477c6c90c5223ba3ffc82518f10cd630991dc86670ccc28a899a866705844de8331066626bc8db8161137a14c43ff83350d9921c631186c88fff1b3423587c98caa1ce614e86d0888b184c36443358bfa1b22199c08d01220cca198c08d0122141428d833482c30cc435f91fd088a1df43e38739112e1b040458737011a058239cc08d0122147419a44458e72272419886c123d60234047861d0c32277c4ed88ef0b06190c367860b069e091c222416182c206d443847398c3e0cc239ac2470c150cc68f58331066f14143644331a3d61b2419887ff0f5a479219ac9af0667475c4cd433186620ccc4ed91eb011a024404785f90bf647b431785710d1a272436686cf0a460d3c19b89af09d61f243bf833512720d6c4ad834b11de225c0ff82cf23f60bb42d889df0216177c8d14337811a0244047851d09de13cc27888970d323cb41a4833712710cc619989db0d660234048808f23fa47cc8f886c51066205c39c87c70fde17e42fd862f0d161b3c2768331135e256c28e8734a3fb47ac36449818d8a19f43544735a3c6225a199d1eb06661b22198c08d011e) (ReplayFast.packedGroup 6 0x3fdc14385b708b64884797808d031242c41c28fc9019a089c3cf883500260f8a858c0651e02062404680631c3e4ae47b280cb21614b0e0318e1f00ce3e8c05b80b503a60b0c95c8fc92583089c42b52bf8c5607fc8fe82e6a57b019c03292bb859a0c3a95cc06500c63c0470f81251ec94ade03480631c36089c7e249db8b3a276a722c0b91c894ad6033806506be0c42959c6f30f3a0fdc1ee800700f91e7e13c879ea56309e441a52af8db2084a83fc189031641fa956d07d06f54aae28e817ca553011481f446f88de0fba953c5890c214a9605e81d2a5470e84214522186b64882916c1e904351bfe19486ff0272000c007922c8dff1cbc396910d0dfe08e4002809aa45b09dc916510f895a0ebc34c481b80aa0f523b2c18901ba055c090910e8c7701842db80910be6076c40d823b0eca43444018705055618ea950c1bd25270ccc357529182f2472c0739090a51b11ac30183af0855462e2c486830d024734305841f0466139c839832ca30f071c798517f8f621fdc2fa51678fee1f12879c99701fa223a80dc8230fca165a80bc6450d993c7630f8f1c9fe30efc7f5c5750b2d3cc628f856e9e570d7c3684f23895613ec90084d29e3b0ef42cb459d8c36143c1df91f2896f1a2c25b859c9da31b1c0bc918b02ed1eb63d687ea9d97144480b88109cef18c42bc85f49cab0f241e580329bb7026404b916693b303dc17749ab9fd6388c1fa8ff092771d8c481893b0ec624fc76349759bf63e741fa8f9e92771d8c49f89030bcd23de7c88fa10be63e9a472c7e71019238e48189d891bf1acc48e893a91b31a6c28986aa90b710cc7ce4763919a1d8c26b885b11fd1d8e42d88ff088a02cc049802b00321d8c94784d909260f3c46c899512ea26ac284849f077612e473887b30f7e139c21a8fe891b3111426c802b00320f3c059849311be376c46c4763a51e1114472876311c523962228e771caa23dc47180b3092e026447288fb090610847f94e559caa111429180190052177410186cd0cde0e3c0b782ee9cef3954363927b0132025c307852301661a4c26c83ab09a539562918099012e1b2473b8e5522ba1b343258ec789b217a274bc4810cb93a362b9869d205939de33386cc9cab1b2405980b11caa19543664e558ba618b2727c099012a147427f4e479c8e39542198e4e9c8f10d421c8f0a9c8b19b424c4e3f8906406a71ec2bf071d38ee91385549bb711fc6ecc3bb1fd1279629189358c5e1b4a48ec62122fd244e1e085968d231a44485c7bb097123a631386c8918b208c63c48a18ffa227641186ae912716243258610910318bc43ec34f0d9d216e22288cb11be216c43e851706921a8c35b869b1189216e3518e5911ca216c24f890b0a3a238a42dc50f0132024c354882310561ed43ee889d097206ac2ad843f086639ca3b1c87d026621f442d80af012a23940e781b51e41111693d831b11421d8c44088cb112621f4474844511be0d2428b86a30d6e396a485c099012a127424f850111c523a643e83490d461adc34d8505118b1aac442c099012e2212453c52310a21552449c8cb0d461adc34d8e5911ca237c28786a9104620ac3da87c10fba22740d583830aaa156c2918893118a229c3fe48938a1e0264049809502f613fc44948c5913a026404986c702de147471d88e311ee127c81084b9064639da453c6130d9205bc71d861911ed2276049809502f205d428e889381ee27b447148858c3e1864474915d11ed22060498097110a0a841c0889d1126229c35b89130c3637644408349118a145c48548c58d361ff4405865f113318bc3674893910a2274058802904360e1c1c082a11206376435186b70d362314309862511260d2428c86aa91271a8c35b80990126025444988990d5215d441188290fca1b9c2cb8665087610fc73b8e5b06463912462c6a30132024c04b827103e20b9435488230fca2314449861b0b324a242b891869207024c04b88a78c564a4a44ec0b10052086c1c38381127e024c04b891d113a229c31590f2914f24fc1c08387113a024c04b89d505ca229c138489d812602540ba889d118b38f471f83291d19229e49f83870d6e024c04a86130d8e18940bc89e5113a15d41a48519114e1fa42cb83c11345229e34d87b0910b024c04b826f04d6184c36386250c5607c435b869b1bb6221433f86a3122622042cc83490a324122442c6b70d52208c3f288a72512221444948a78d6e2264442c3491d2d1d8e18d88a112061a8c47788cd1d8e49ec18d88a11206376444286a30162024c04b8029012a1f9410d88a70d5220a43ac86e70ec607c449a826f05420e041c3822b1c7e3a3417a88c502ae056c723493f8126025c15d9298926b184c312862b12764a2449a47639bb2221404c8093012e09ac13882a107020e1c15d86130c4a38f4746893f12761d8c2f9865e9d8f23347638dd99bb20b940498097012a05d40bd83871cbb1b1c1374e59812602547654e459c8a396417a8e5c9d1b024c04a8e8d1c7d381611282231c093a5e28c8e5a9cc31a8c72dc69b0d5538f604b8e5b1c7a05640ad8e969c7b396c04980971c7a055c7304ecb8a3e072c0bc4ec58aaa39f629186d09c77026400c809700524a3271cc4210be9231673e8e3902b239fa450d27b015e02640498943118a3b144508133136a3b2c28d89c5134e))) (q (q (ReplayFast.packedGroup 6 0x36c66d583f107ee36c4753c5671b813a267fd91c71fad370605c91509b6f009400b83ce9b63032c03380650042005c8048f191f6e060c792810d1f1e05546d7d15b215936ae1f88025002e0f3c03480651b560fdc8018f070ac63fe26d5cdab20123c2c2b181251edd36ae2b0856d1e1a04947b84d8b8c521b221cec2251f090bde17a8ffc85e70bdc179806900c636ec9858d8a85ef0bcc03480631b760bdc7608ec300ca3a242b18e9f024a01a40318dbb1b72019c75783f1004a005c1e885ad25f23a9a17bc06905e63b0c2b0930b05e6018c0348dbb00ce3abc1f880b9093219dc6c68eb685e70bcc98583f105ee4b341ce4d8d844e22ca1cec3f107ea0fdc1ce8ebc9b1721a403c88b2873b009400b839d22623aa21cec0671d62089445942f787e20bcc1fa83f7004a005c17b92151d7d0bde01280170ac20f3c75e42f385e6135c08742f3a616018c6df806307e2130c179855d0ac24bba179c0631b1a019c6d880651b56362c6da83f100b2213c4e1930d1b7a36e4226839d1b6e0bcc6e082f70b664bac6d9806300ce36c445985eb044616b46d752eb8cde17b217bc84f05ee26ea6dbc0b500c6034c06a8dad1b660e1c0e9439d80ca018c6d580b5031e060c6db92eb1b590bde0318db5073a36340338db100ca36ac6c5805905e60bdc6e082c7253d441e27c92a2873b018c0338db1016e0a1c14282791b8236dc8838db285ef433c86583e300220e741cd90c305ee4c3a179c5b7050e433c86583e300220e741cd90c305ee0bcc987c6a90f022082977cdbd1b724bbc364530d87e24b32985c54d021e15341f884dc8b7315d430b85988b6b17bc2f685810b61084605b86730bde18ac15f40df84f20164382870b25621b6c85185b90b6a037c07082110f024bdc41086a910ed4c262b98596a60f02d40e953059dfa04947af53039fda4c061fa8fe89e4b009400b91309cbf397c792815b1cc9397e0ae81571cbd4bfe35785750c2e406a7fcc1251ed93cce7fc882f1e654bf603480651db6048c74f52fb908a1f7a97cc22510ad4bd62d985eca5d70e0c0e952e587e2043c26e52b7804a005c31383d0909302e401288488c7b16dc31e5221816a074c72648498c4210aa3cfc28704f2388c3378e0c821f1e7c08786b110924b941f880b700d2019c0318025002e488470d8f9f25e20f4c2ee92df05864ada910c3f1016e019c0318025002e0fdc1f98dfb1c320f4c2ee92df0b5a0b0c91052e58d62018c1f880b5004a005c0e9886925860fdc1f992e1879e386292cd2f11c35212642489dd021e218c7b3c6b1016e019c2f185db10c2215c43a82c3259e0aa47ca484993ba136405a810f03a61ac43cf806900ce0194031805910924b444838f611e8a379476b8f67089a0bd406781111eba1b2c7b482870dc249621efc50f0aa9004e83d84c0800b004c00283de821f0c6c08752d985760e3a41ac3f91e0d043e41a810f0f3e21a496c85e3090621d296cc069004a005c43183f707f24b942ee83d31fc920d608788350bb6019c0318dfb256a4b3a41ac10f10c61e7c0338063004a005c96c8dfb1c320f4c95a8834a5b31e7c034806325b1043e4ee810ea5b30fcc70d525f80c638626dcc0691b720fdc1fc8eba9b7301a40318dbb07e636e2726c06500c64b62087c6b10f3e018c012801725d620d472684d907a6043c4b9899124be26da087c4d9004a005c3cf883507a61ac408788ab00c622bc92f88b6821f20d497085b30bae043c48384871235043e012801707a601a4032806300b2081c6e58e191c36043c226839307e60f84424896912f21e641e386daa5c3009400b83d300d2018c77189c725c2083470c8e1b07e625fa970c063120e497e1df8e189dc74b844574e4d8f3e4bac41a86b1004a005c26c83d325ea25cc4b48979120e212406780b700ca0164455820d0412081c0368227044a25fc2eb898708fa186c92f83b925ee3bd477182bf04c610fc72652f78222043c85b525f8a1e3bf48f9812524bd4bd603492f187ee0fe47f24835906a4b7c45952eb8d621e7c26c92f125d6019c0128017079e3e72975c0b500ce0194773812502464baa979c6ed0f2e0f72978c06700c637ea977c025002e4bb62d483d2a5d73d1475581cf02da4ba621f8e6aa5cf18ac36452e590d2121c43a52df8bc217744558487117d277618b92bc906b174c2ee883525be121c48d820d13b94b8e034806700c637fc7bccf7904523e5a41ac5d30bc220d24e3c911041a271a970c999041a242296fc90f041a26ea96ec90f1376083445952cf90ae4b3c42e52d99d0a4b646da806500c64b6e0908dcaa5b3019474280631bc93a1696c8125024e3a1296cce9902463b5a3a7c74f042d4b5e0918f00a5ab01940318dd51bde04846df52d38a3a051c0bb52d192e6218c0de89448f3f1ac43cf52cf841a21ba966c0b909254b2e1ad838ca593147436452c780ce01941b392c585aa0c4a3cfc4d90f3d4b0e034806500c63bfc70d81251ec148866f882231c1942c603380631bf63e541148f769ef7089c1128f7a8f3f02e40128017257a1e7c2eb85dd07a6124c034806700c63fb47d18e1f1fd20fd44558835920e08344bf479f8172019c032806309323fd47808fa31c3e4b0c3cf8fe305ea21744528079120d1e7e0318e1f00ce3e8c0348fed00ca3c0405a80210d96) (ReplayFast.packedGroup 6 0x37441c18e25031e019c6ff83871c2209e417a81170e3e1e141ac4dbb80d2018c2b680651ba2158c71981911c62113c06c8dbb0396147c0338dff016e373c6ee808d1c1e385470880d5105e430c71282f1245d385679a86c89c1f018c03480671bfe02dc13c82871c22442c71a4dcf80c601a471883f102ca369c6db843f1c4d36ee033806900c637fc0328dd1016a008489581cd039e38cc1c383830ada06447088e251c6209e406a82f5089e20bc8618ddd108e4b140a542f390521aa2037c2f3261a01bc801806900c636ec70d8e1907e6387a6ddc2f31b730fc48224da980d2018c6f48ded07e637aa6d2c3f31c0116866d483f31b490fee70783f31c290bce037900305e601a403183fb1d763c342d08e271bd636ec2b68e31107210fc6d345a19d6a0fc403280631b72373c6f481910ada1b2471584d70b4136e66dc856d1d6a0fc46e04db987e6116475a854d016e018c02c8db91d5e37b40c886c9107236a479a8e151f0f403c7994f358ce640f2799c08b04f2031c3864f0d9d7601bc801806900c6386c70c8de507e615b470f4ec380c601a470d8459201d37062918dc10add3b0605c84949b5702e46d584949d770bcc29181ab200601bc75a86c907e212f275ac021002e159c28f810d1b713abe03280631b9e0fcc6e94e8787e23f5a6dcc0631b7236f225ec6c71e1a15ba1fdc06f20060fc4034806700c637fc6fe83f31d4e3802037c3f100d2019c03783fb07f212f47cf8eaf1f621ac475a8dc0897b12f47438ebb1d7b159c3644ebb81723a1c1f884929d0f12f41fd83f900de01a47f68ec105ca3e2c1128e869d6b008400b810d1d5b147c26e4e8780ca01a47888857024a3dcc3afc6c90ad23fe225ec3fb07f201bc1f880690ebe3a1c25e81d71e1a3e3a743c0691e1a3b023afc3fb07f2400c1f880b900d23b0c98144bd87f60fe403782f30a460fc405c806900ca009435882111e1a3c447ec8e870322033411384bd0ebe21142f785b32562188c22a842b20193a1e36385230ade1372720c56d259912f605b80b500d2005c01186710c4218a4333884909791d7e05c80b7016a01a4012801700461794311862b092a10ac32a84bd849e028480590111f821d7c73d43fb80de400c17983f100d201947f28ebb1e0e06441fd9001019e113c3588e41097a3db42b486c91d6a01a40338fab04223f4411382791d5a3a1c97a82129d6b01a40338fab03ae0b947c34ead80d2019c7d5827900b21d3485190cf24ba022c7df8e7904c24262743c06900ce3eac05b80b5002e008c33986210c52199c4248fd1049e02848028fff1f7e39e40ed875f8be61d7a25ec0692002113c0328f07024a12f2720c0692002113c06780651e0e3904754854f024a21a2720c06900ce3eac0328f07016a074c0e7838302c63cca1fdc069200601bc7f283f1208a400c037806900ca3c1c2b68f6d024a11cc7f283fb0d621e9443b8db190521aba25ec1910a9a135c43b88650d5e208c3da84bd0946127c6cfc11507b714a43e9872080df0fdc1fa900305e60fc403784590172019c03280591d7a3a1c75692cd092a06442b685670cee36ac74e8eb51c8204940458fb680df0fdc1fa900307e236c47f486b109ba0bcc1fb83f520060194785819100ce3eb47f484590a46016401080170a9a04340aa82e51f1208940eb92e100de3dbc0928f8c80df0bcc1fb83f52006019478581911fd21ac40338fad1b3e368422c80b702c605b481e8f3523a23f54046806f07b64ac2970c2250a3e195c2b786c902c605b43398f3523a23f5404682790ecd36c605c8db10925083e2b3914c81bf0194031818703223712037c279044e033402c8fb7219e01bc86580df07c6003c10790c2a42b059404f515b8dd21aba8a8c06900ca1a4c269500f8fa614aa801c3f11b6d3fee34b84d29ff302d40b781ce9f6f033411382790fbe1b7c376800300f538be05c92b7092938a6150822725c536ae00b8d8b014118ee11192b085e74b941f88ea71b560fc40318025002e3edc1798e3707e60f3c71642f3a5ca36ac7db83f10ac6157417983f300c6009400b8e290c764b82714c06700c6009400b83cf1bf918ee03280630d9236dc6e78de903061ac42d0c44d00c61684704827f1ff23fec2f78667109219cc7178e290c76383a7fdc0b900c6009400b862b014210ac6d284351c51168605b80230b42093c7fcc6210c4617ba2d0c62b0c5217ba179cdab00c60bcc9728e1f00c615741f886c905c2130c6db86991c5616847ebd237077a265a7dbcdab00c601a497285371c6536be28489ec9b574b94179930b1b5e36aa7c7c2e51f153c3605c8ec38ce212526d7c3f507f20ecc1f880b91b5e36c62b391509b5f01a403380650042005c981900f1f623c442b1810d1ee60b940aa80cb024a060c6d78f8a9b574b9498582f31b6215841f88069004a005c6d583cf25e23fa26d5c2f325ca4c2c6d885610ac63b0c6d580cb07e201a403380650042005c08682e502aa36dc7c683f71e0e3eac7868f869f1b032c03380651e163eb47c48f0d830636ba761c3f100d2009400b83cf1d513afe7b283f71ec13aa67b683f71edd36c61f88025002e36c475483f7079e3ade804856d1ee13aa60348025002e0f3c8014db19b5601a403380650042005c0658db11fde3ecc7898183021a0b940aa8daf1f19)) (q (ReplayFast.packedGroup 6 0xb02089d00302250b0605c8e2f1d7a124a09cc1910229044e376871700ea0fdc1fa806f00ca3fa477e80d9022615b440e8f5e822701d41fa80671f3a0fdc7f486f50eda0fc405c806900c6126472286570cee26ac7e1827d044e0ac203ac3f1017201a41ac82f700ea044c97884bd1fd9044e037806500d201d477f83590246019c7cf82f707e239047f680cf02261bb41ab411380ea0d64037806500d23bfc09180d907e20bdc7208fed019e044c2b18fef0322113c09c856907a23f141c282c10d910f4603480671f3e0164113827925f5044e03a835900de01940348eff024603640898fef032204541ac807500d20fc403782f700ca3bfc0918e411fda033c0338f9f0e3a1bcc1abd0ad1e4a3e0a09cc06500d23bfc0338f9f00b20c447f0828505ea211c860411380ea01a41f882f700ca3bfc7208fed00ce3e7c291810f08fe270c0898139069e0bd4188890e827301a47e281ab1fc20e144a68e9b06f9044e1ac806900ea0fc417b8e411fda11fc0338d8d1f3d01d61f8876100de0d6417b83d100d201947208f251b9e044c09180751e223bdc77284751e0a0d5c72891830272059406d8ecc86af0194034806702463bac01b805901160d5c0aa912b22523c4c3a3844f24a90d5e04d86fd0e8e44a209cc06500d2019c775827907e2390478880592306059409c8ecd0e5e1cb4046818b0eda02b423d82b08273019403480671dd609e405c80b700b2008c0aa81651d9a02340c5916f027604e477884df063e4a8c1268f0f04c2112c84e837306ad11d6012801707064bb41ab411386b201bc17b83d107e201a43b08f251b9e00dc07b80650f0a033c03d86ed0e2e11d49608ef701b246ec9238fcf260e20d42b182f11fb60644089447587e201a479283d1006e03dc03380651dd63e5c06c806500d2019c77580cf108601646e7807b0dda1c5c6d38fa904f6063c23a87de9b4f019403480671dd60e0c41a930705e2158c08981911f6520d605b80b5070647bc1b8478586b20bdc1f880691c820f440338fb125823f623b0c3f1208a0bdc2b486c905ee0d6403787610d621e140918877106a2192439c2f121fd20d635788230fca2164309862b0c4a21b47f888728f0b01a403288351e211d861f88e40897b15b424943d1897a02dc79a42c1816e009400b92b7058218ac1e844bd870e0d5e896930685ef0d64037806900ce0bdc7b08f49097a3d5c1ab83b504ce098c7a08225002e027c03483f101721b2428f8493116611fc7b943b5802e02821abc069006e39940618357076a1d4637e809a876b01a473280c300ca3b6c06c80671e9203dc97e83f10de21c6c85691bb1e823dac79291c71eda0fe47b9435780d2399406180651db603640338f4901ee4bf401b80b7016a00840aa8e5f02960c7c3b08f6b031e0a1417a91bb0ea21c7c11287851e820d5c1b982bd04ae0ed23b0c021016a052c18f806924a20ed67a8806700d23d240ed827f0186022c1f88059004a005c87c87610de21b748568f41076a44c47b644bd80de01a403282f71db603640338f4901ee0d6497e80b500421e9c13c86ed0eba1c5c8dd8f6b097a05546d38e5f24a2052c7a8831f2435369e037835905ee369c25ec06900ca3b6c06c80f725fa019c7338f4885ef0d641f8806900ca12f46ee82f71c2a060c78883f91c1538561ac806f024e01a403380651c2a3ec47888fd91bff37fc3d34e1586b201bc09380cb006e0fc4034806707f211fc0e0873f0de201ec6e78e150f4e3c947d54e1580d23c947e842f785ee11fc1ac83f91bba01bc09380cb006e0fc470a80d9030642a270ac06900ca382e0128017079e3c1a17bce0b1bba12f41ac806f00d2019c0328fed1f623c4406c8e1506e60e0417b90f49c2b0fc405b82bd058618a43588e0f9d5a1b22705cddd06b201bc09388549bff036489986ec9bbb12f41ac806f024e032c05a806900ce0194010801702aa05740ab8dff1f623c4473d8f37030602740a5831f1bba434c12c8f8b1f8242b40eb827f2231377601080b502960c7c03280691e22019c7d88fd91bba1e9c11387510dda3ff43ae925124363f026ffc06f02aa0d641fc815d00d20fc48c18db71cf13776034802104f20a1413f8fcf24a23eea25ec3f1017212f42494dcf9c5201a49718dab844a3df225ec4bd07e2159c6d544bd86b201bc09380f72396215405a8155004201a40378da71cbe053428d83f10d92158425e4da782aa460a1acc06900c601bc1f880651c36374406c83591bd604840c181150e361cfc6e78ddd1c62159c6ff80c51b4d37fe2b3854d00c601a40328dd1030604840e0815d1b4f36ac6d34ddd8a9a018c03480651ba2060c06c8121022a1c6c39f801701a607040aa815d013e369a6e7c06300d201946e8806f1c360d646f5818301b2048408a871b0e7e0fc49668e3101a611fc0e0815502ba369c069806300d201946e8818301b2048408a871f0eda1c740338dff00b2005c04e8ddd1c16373c12c848708f63844427827901593776069806300d201946e8818301b2048408a871b0e7e1c6486880671bfe02d4010808f04fe076c36f90f908f20c7c0e0814b02ae37726e7c017013a019c03480631bfe373c12c8df51c22088c13c80d10561373e00b825d013936ee04781db0db50d66034806300ca374406c8dbb260e0dcc031806900ca) (q (ReplayFast.packedGroup 6 0x40a623586cca03b08cc7c750119fca1faa560c50f1581403e3c38820a01b15cc3509024a0171a7c93b47258f7a1c9409750098c5e45fa802c6cd0c5e17d204ec04f0139377628e8ddca007175c2f18d1ca003187c6054fff8a2a14642888af69ffb013c04f4ff98a322bfa56dc51915b53fc60db91149fdf0a841364fe58f7613027f0c3c11fb7187c03b4fd786ce1b4275ac6191d69119e8fd84c0874f0e9c233842a9fab127c7c44fcf80de25ca7e5c6b30aea185c82485989f831acc2ba861722fd3efe0db81b314f93c961548f249d373a6c56f4a01836e28027ddc9af0aa93ede3fd87e71fd53ece1a883329f6301bc4c5494580de25127d7c06f13053eb605e811e9f570a2c12a4fa9895a00ca7cbd1010d513e3e30b91da9f1b1fbc4044f8b88e619727c4c6b30af21a849874f878b02173a7c0c7bb0fd53df623582971ef93dfe3df81331e593df612a803108613de635091e71c293dc61868f6d833a03b40a64f6b83e216c27b3c36704353d561d984be9ea315cc30d8f1e9e6f121c31e4f358ff23cce405865c9d6b15e475a4f259f923d4c2a78fca9e1f00cc16e8f0d895e1a62783c49f1e5a41c425c4f05895e046c2694efd8c2e33823eac7bf0fa93bc607e86ac9dcb008c05b82549d87156c75ed05d0d5d3aee0ef85b09d6f11cc33c4333866631e275ac6b323d53abe3bc90189d5306dc31e4ea78c2a360a74dc1b514b9221e03788869d1301bc4b44e778d3a39da73dc1b702bd39e60db8cf69cef1acc30b857523d5278e6c4861b1b0127364e686150c2e274a4e6c9cd0c36278a736c2f11ecd399e28f92908dff09ec37f4e6580ae46e272fc0c522c539060c590b89c6f033c95947d38c2e1f4a3a3c3490e8d0b0631282c09c6b017c7994dbb80be36ea717c6171fe138b601c91289c570a3c9274e29807a473a11cc2810471209e0938826903f00d440f4df38a3a37ca713c2912215389630b923c9c2b185473b49bd8a3a26f2709c0ed2379382e31191d691bf1adc46f4e09834240726ffc60520cd37f614990289bef180413080a1003a007c12780bf085537ce0a384fe9bbb051c27e86970689373e018842a9b8337046fb82271efd370611182251c2536e624185529b6f072c7984dab85aa0c2a6d4c67f0bf5369e1af86ce8e07202c32f400d8fca1d52000c703000200348e44da583ba087a6cfc61b0b2d363633292330d5d20fe066883e93b31a5c18749ab859e0d02423c46b052e181c32a483f800a4aba41ad211068e0d2456d47d3878248f23e8c61d0c32187c6bf479f868a095c82c47858782353a2f2c0350bc91d8655883c115591d2e0ef82028e8f1434844458d8b1a00ca237c5c308dd18ee0f290608bcb030c41f45a19ef2089c6d543fb81da43921e8c1cd03a60af416183598a3e362a1abc037019a01ea160c24704d9084630f859680ef1a842b9901b0d5101d630f902480df01bc108807507e24c3403b421187e23a9c1f8807500de01de6db80651d5e0fd41fb8f0a80df01d4034900307a20fd41fb82c106ae01bc75485631d6e06441fd406f86ae01dc03a83d107ea0fdc80182c10d620fc40338fad00de048c0c18dff07f63f5480482110aba1b221abcdb900ed0b061f88e4107e202e4249806f07a2048c421807507ea400c06c807707e202dc033854d0ac20d5c0c180cb07f63ebc6ff82c106b10fee2a6806f07a2048c03a83f501b2116409c872109ae21943e988770a5218ec357435780ce01647b88f47032211641ab8fb71ea90f46037807707e2018c3a381211b720f442b685610ace1d2a1e8c06300ea400c03780770e8e04846dc8da90ac60f4471683f31c6d0f46037807720061d1c0908db91b5215a4364807508b2064403787470242400c6d483d100ee36e42a686b1016e018c02c8f3507f617947c385a08bcb0fc40318017014218ac130862904d23a1c2f28e2b1c1237cc2d980d5011e075a3a5cdc11bdd1d1e03b83f1208a1d1c26b88768e8f400c03780d900ea219435788230f6a1d1c1f9844d0e5e153403188670a5e38b40c88d9e8e8f1abc41487a507fe0eec432472f8a12127c25c471f893a134a31dc82305ef142424f82f683af075c31d42138e96084a31ed2270ab511d60c180d10dbd112e87c910d24b90f4603380631b4a37f21abc0b90d6219dc108835686b3060c06c83590e361cfc0e081c302ba0dcc8638e6c858315340c180cb002e0b041ac871b0e7e07040aa809e86b304e48dd8e8885ef1ed425c411386fe156c3ee879080ef01bc07b80771c9a018c03a83f100ca044c6e583f71c824b5a089c06f00ee048c089806300de03dc03b8e4d00ea0fc492f83f31c82387a089c06f13b2005c1f88025226101de031807707e2044c70f807507e636dc70c411380c6019403b8dcb2006044c38f87210e3a1f4417b8de51086060c1ac854d0ac23b0c710435980c601946e5818300ea019c6fd83f1017201a402c84991c8a1e7c33b89ab1c1a116c06880ac85ef01d403180671bf60fc405c80690ada126472286570f3e26ac22d863c82270fc405c84bd00c601dc03780651b9603646f28183022901de089807710ad044e03a83f707e201a4033811305ee4c0c7d190ad1e4a3e1217bc06f022601d41fa83f1017202dc03382f71f3a42b43d38f811f86444433b826506af3af424c42f787e2) (ReplayFast.packedGroup 6 0x1fdc80e8344a45f0b3c17b86b105ce0ba482c810b02d2080c36490470c5a199c26186cca30718648004fcb8f721fa47f54f598d3a3f2a7aac3c10e5e3e042cf4ebb878242626d4c48108810bde95b82f698971a6c4504be58dce1e3a514c509093e0bb42d880f71ea918ee05e849285ef0bdc60282f717d218ec1678da911d205a417682f702864c7c93b8a29135248bc991903294534b041678da90262177460492ef0f8620945148c79046645fc5d248e186b63d648fa42f791c22fbc4708bfb11c218ec2ee863b1832177c3578be110460eec17b48e18c7623845f385dd08422fcc97e82cf1b5204c42e885df0d5e2fb45eb88230af211fc3fc85f511324952470c6190c762f942ee82cf0c764c7c93b92e111c22ffc91785df0d5e2f6441183bb0f6a4cb425c4be58c760b3c6d481310bba4b842ef92ef0f8620949858be518f228a48c18c4a9b53189c2ef8eba913318bc403c5230d9918ee167863b20da0d6c8fa91eb049e077c1768163057e0e3231dc63b180a18ec5f4863b17ea108444c863b180e0b3c8988bcb164e0aa49928bdb0baa3de460147c5895a40ca31dc899059e49dc89892e10c7641b41ad813123ea08cc8f5824f004607b40ef82ed02c60e3415086cf0c5e476c34c8523093a36a45f388070f8a4c84373865f1aa14c863e187c5104a1fdc354867f0bed36a68ad93289453127c6d4463b913244c431d8c1717a2120c97c8b2a8c772264898863b14524c82996c49d0d314c862418bc925f22c92514c63b113244c45148483178e2c8c97cc2a91b1928a631d889925c2108424f848322aa148c7eb82cf263e49dc51488d1173a48bc63c86e9265128a624186a7059e4be4167931f24ee0c7442c922f14514be635381bd063a156c17480f710a118ee44c82cf24ee4c7c47c922f0d4e4be431d869909a23f5a97cc2cf063a28a681b8698913328a4996906d06b64c8409891f51aee356c97c82330f8a1fdc44c9026a65b28a46048c0517ea497c2108c07058a2f2c59382a909b2126c5ed84811fbd28a61678a2920da0d6c8fa932d247e0e32996c16305da07ec7acd1eb049d28a67ac8a2925c244c45fe848317924cb45924f59a5c23d64997932118314cbe60b8483145e44c45e88b2b265b06f4154855b0fb61f84373879326571984440837c9eb344c47ac906d06b604c48fa823326424cac83681310842120c9819254a65710849958d5522ce4bba995c8990bf13d66995932f178e497c2108a27058a2c8c0de82a91eb24cb40e980bd092d4cbe89892e1265e28cc98584d914494cbe99582cf263e49dc970932f17aa23f40de8483245e156c3eb87b526514cbe89892e124be4cbc98584d916414cbe26c82c509364c2c99682a917894cb621084831fbd4cae9708bf1183644c498584d917c5261e0378986a46748cc33253298d32127425784ad097640cc07b82eca2ab141c8aa84e6a64f11a42165325893e14243578d8d104620a43da875909761cbc07b83f905da07c41185323895a1a62990c2cf06360b9c17490590b5605a4364531f82160804176531d8fba204a98dc48308fe340a98cc34f0da14086210902109d61a2c98bc52320094c561dd900a90131e1c404506d86b641b2989c46908553aee1a28341052a3aea6d4c42120421f0c3e291df0fee36a2988ce7d09d14bae31d92eb22fd4b8628a92e0a61b148c273530b893e10841dd847f261612e2625c49f173e2eac1dd847f0842312c985c4410f561ee2981c52323b5266e4cd872ea5fb18645f752fb893e201a97cd2911ab640846bb52f5814205ea977c49f20413aee75d824f25db007401883cea5d70d9c16a8fd70d9e37fc2688698a5cb0eec66052e18a22142c69752d78d02402a966c5810d314b162888cfaa5831864602522f8b0e161491752b78a8226f2959cbef0c2a2fc2625c72f0972143c62552b18d6a1acc69952af8d461a8462152919ab6127c6a0486380de218a783c5091e0d49de04a80292215497e216925d88d240a292ac5070aa61f542755247833205da91fc28b057d0d0e1a08343012e0b6a91ec095012e0d0a917c2db0066050c88542db85b60b7401951a7812a469a912c0912449489e0e98178a0db0d0c04b906ca0ab02fc15f4fada0aa10b47d684d2a4370d6c1c552118d6a1acc6274981905a26028fdc28b049d41b61ad906d068647ae14b86ce8c770b541b3863b0625479e19f8dff0d31476e1ad86d0a3af205c3df90209c7f144471f51318c3244c28e8c48308fe343a8e7cbfd0c2a2fea8e3cc190c2a306a8dec619183146e616a83670681460e119917f85aa0d9c19f50458d6a41128b1c7fd0f160dfa899c6a10d463192898c61d182d44b660b861b181544ae08f84d29cf7144c73d51298a1614446ad5119904a422a888c079025d18ee31d833ea2170d141a08295049d440623f8552a1ff185c5e6436585aa0d9419f50f98a32144458641d781a2075a860c511218143d6288851915b9434628c8a9aa18314645834ebb9d76093a33dc6290cf542e685c85070a1a2bda85ccd2f0a262bd2856c62f054219e2854c617247e3faa838c50920e1428e1df90999fd6242e48587eaa113147c0a683449603145c580507187823c1a833c21b0b9d3aee2c38ebaa0c3187c1e0900aa0bb0efc25c4b018a12143c5805045893e402a81ec3c123e5))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa60e58ac506b630a448b891927c614ec52181c903561b342358569236613fc6278c4520eb143424f80fd097641d43a353e787124f96148924ca7c70d8c1b080c0a7c30d84367829121cd4f7e298856ea7bb06dc2898554a7b7186430e8d88a7b309cc13882b504a9012e025903ea7af37f42e75227812a024c91353d585ae3c329e9c35106f14f462858515199d1bfe06386fe9b93049c0908dc8a79f1ca437751cb8396472a962c51525894f360ca9090a79712b41d853a184e209cc15b8254a5b708049d05217859a485a742c52f241536d67428de525b636d29e4c6410c154f1e28a85111a81489e0579226a78b42440bc53b581324ed29e1c1a706814dbe0a2936ea78312ac34c53bf81760af29dec2cf05d14eee1c189aaa773124c33c53b7833e42429dac3a100654ece5b9820d1a754ec606c8114a75f0a5412a53ad875a10a29d5c6930b611f168258f0d0f894ea614c821ca74f42440bb53a5859a0c2a825c2cd0d313afe75f8de48a7f147425981450a7e14749ba84fd0856051482553a3828213f29d0d03305b24e729cfc2d90d314e7608482e8a73700dc03e537d873e0b627bdd37d1be23dec7bb53998986411a7eac2c90d363f529cbc10900650b6616882d300650b5e16b82d8a72b131c34c4f898d363e229c3c4ab26e94df69c3937c85b30b64019539388c6124a9c8c06f11554e3e14d821ca71b06f49c5c51108fe156a9c4c2ef05da0b3418e530b8c324c2a9c3c229044637ea9c2c351068e0cca9c1c4af05b21a629c0c1ff04e54dfe34b830aa6fb3e547bd8e0c80030184000537b80aa0f3c9bcc2cd07494dde08e84d281d303a40758698a6eb147427d537383a605d29b8c6b11fd14db6240936ca6df12cc27e536d8c3a47fa9b5c61d1cb54da614882c2a6cf120c1068fa2a6cb07fc2d84df393be37cc9b1c4b108554d7e2ba8f1ca4c701bc46b5239828e1402248c491247141162ba85f49e0f0d6c19f499b859e266a513c5152089266e513926326be4d944cd8f0717460f049b1536585964d7c5f78575174231e441187e51e3a13545eb53638d4642a29b0c31d05cd4d7e165935d86ce4642513c2cf144d4d661ad838d0cd61b3a9abc537202d289e9ab8c1926ae289c9ac535b86b64642513c2cb137a289a9acd35717e526f629789bca6af135c16553558cce413a712ce250e5d4d4e16593518a3e1b229a7c31b07154d2e28585151a6d04fe1b5813f06814d0e1b493418c921b3a996c6470d994c9e1b491eb067d4bee26983e909b94bae8f386d49f5b4c9c7d651d78d66142c8eb52778d3216362c5858ca45f051c1a046d38a461b4a876c0310405408e6d88598a003185c9214be7883e139a29fc53f085614023e9c3c120221f4a271c4ad242d0bde30b8c1885970b2c17b934088974cb425d42f789c60b2c17b8beb05ee4bac1678c0b0a1e2e9c63c88230f6a1f0495b8bf7093e12ec07b82ed08964162271c2cb05ee48bc607444b82624bba165cbe709c60b2c95b8c0517ea185c284849f20022e941b391b922fe04c4119844aa003138c1658c050c2e4adc5fa82cf17ce1a8c876444b889622725f3c2cb17d1138e165922f18110b2e16582cf09c60d6c8ed86cf0986479a271d2b7245e0bdc5f3927709c62fec800902289c72f9c917927723ea08cc30b86cf0c5e0f042715023935604c48fa849f204607c40ef824f052e1b5429192fb0f861f9c8ef867f0b3149de95b836724ee266e5fd899b175549de95b83670c2e49da944c13125f549de93b849f204607c446d4db18fd236c293bcba30d46490c0f8934493371a8c1e0899aa0db1aa481e8822a0470b3c28782ed01ee3ede93e86ae97cf0b3c95b922f1832289e7838bfe9393152436648e189061992165c2f7059e49dc165906d06b6476c09f86cf23ea1524470802303be272417681690c5a1b22271cfb726690b2e95b92e126964adc944922f05960d9c8dc917f026208cc5f78be7178e289c0de84e30d5d236e81186ae85974a2495b82cb135647d4098823317de2f9c5e38ba1144e06f463c84e3904620ac3fc844b0fba3e3c271855488971f043fc84e913ca4cd2165d2b725624a2418f834f17ce2fbc46d8bc7174215d43518a27037a31e49a18821105620b43b787dd0f26156c2aa837d0a4a0354165868f05f60be408884e30bf6076c22542cb8d462f1c2ba88db0d3a0c7c0de8c792686208c415882d10321f743c982cb0ab615541be85270a4a035422584211f1d112e13b844aa69b035432c827d0ecd4d2e9178bf2a513185c5f75023a0464a22876cc050aea1ab48769024a693208c9a3c7e50f6a4a2487684baa68b0c7482653438ff6209463c8bf29f031eec3974e259f02389289ad1350fc54d0617b8c00a67f0ef467d47ed8fda1f943c9880b06f2220432f52638956051c931533d826205da7c6cf8d266943b607b90eca057014c815533b890618f299cd07b0e5d4cde154865ea4c3498497d512da25a185430b8c0ca66b15d42fb5263859e498c88553338d6641247f5400d801a08c25f2cbe506f1276e24389da9e67167479952978f6215d494b53318552305a997c5790d4a18c4994c20d0b754c96367932188e21b4297ec46b221e10c2796cf2d22cf459c2fa52c186d21b3c14b91f49f973f2c25f501da56e357a783c42107821cbc78387b90262) (ReplayFast.packedGroup 6 0x37029fdc0dd02294fe6932824ca20f11a4883476ba4ca4192157c76b055d4fde114807aa7eb096c15f53f3806a01f2741c0bd09293726164832e9b673a0c6e48db2a69b11449a6509d811e09dc84e53c983ca0a4c10d536f859a0c5402982e89077104c41d533588ba11442a94f6b8c463daa6ddc05d00be0bf2109cdbb04254c6628d853109f90a6e14d8220a627384c26945018d2613f428083af26251c9639284c0a5ef1b342a092dd88d210a296ac4330cb94a5e1a78205061549f618a9086a4e70d243fe5243862a465a070c5750fd21fdc070859891431a6c28c834b11413cd679a85f4a483015c9da52398a824e1a839d07309d148763fe8e3b0f16148c98c837aa41f1a7494b463d8d6e06d41a4863c907f09e441f51ab8c3e3602124c249047e0b2a8c2c1950295445e02d91169b9f26ac14b860708d6373c12a50dd83d2087a84dc03701b6055c065813b279e01f27eec45307320f727ecc0db030204ea0f6c251049a07b430441178322045a7e8c41b1f9f15849c94f9988be027c00f84289d07049c0928e829ed7160c3054f578c86182a799c4870c363cca76fc0cd00fd3a962c486369d17019496a8edf1d4a04947454edf8246049c76f4ecb8c3a3b2a77bc2c31ef5381620f86089b7314446dc49c38a0e144c44649c19b160b2a03ac57300e9246e241891a937f02e405b85fd0ca926ee16482f8936f032c0df90dd00f926a62878fba932301a40328973895625362a084d29257145c72d490f9bf616dc70d48b3819a032c1be4807a43a01fa03bc8b300ee201a434d27d0d51213e164835105f1082e30b87e50ff2483c070c84f217101de037897301c2177c4db861f041626ec03b83c11321213e0f8823304d9082e070806f0bb225ca070c92b136e082c070862f138201bc4b985db1386213c91c890e909f2704105806f12e6176c4e1892b136e186c070862f0d461aa441188290fca1b9c32f8869109e253415081f104464b8a427c9c101c218bc30d86a30d5220a4373865d0cbe208c3fc820b109e11344d4864b137e10cc82249a9854a0aac35186a910421dbc41187e50c3649042cb81f303ea088c34685771e620bf24a6c5b90c9626fa495c20b0baa3f3a105c20b100f270c03784d912e5082e4e089bb01c218bc35086a910521b9c105894d055246aa105c0e1017202dc32a89bb0d42270435488290fea18bc411921125ba16ec2b989b70c4620843b7890f0d1a0be434586850f82209434d834f0d92141436885230a8226a42748131135624ac191861d0f05038677b820b01c226ec35086a910421dbc6d3890f25ba21f417c82c912560d6c367473589e21b2231bc6250e6903864e0806f12e6019c03485d5136e186c34d820b109e018c02c85cf1b4e15c434a8589121e1b3c4df86a3069e0d6c35986a9204a42a44958ee5104620a441081f103ea0b24373876f05ce0be440c8e6307060e041118209044a38141ca80e11bc6363432f8dbb0306034c8c2420b80ce01a41058f87136e270403789730bb6270c9219273121d082e4e0894d016e0b0c42789bb0c6e201c4e185ed0d421aa441486e7041518de31b8ef79386201e403810e8c6f26ec4e080b70586019c4a682a91f3218c44df89c1129a26ec35086a910521b9c3ac806f12e602dc16182a9109e4bdc4db85830c46082c11584131ed5082e03782a900d20194031805904164cd47088ef71fba106498384130c6e3f647ab8fd1019e060c092803b21354cd62db91aaa5ef1a9c2ca85e6a487270405b82c30b2a1a9c92189bf0bce01a403385890b9d490e35182f10c361a9c0338063248607c418e8f7aa4e701a4033806524e6173c34a8313069e1abc41692c71b4e1e4c495894d05520d1c1bc52738c5e48e68e4894d24230c5495a51c98c361abc15492349cf70d2c73d4e37889a38da627c121189d44ce31093c8a08b185c82250c98a3a48e285cc61726692c0658090b89efb181c7be4feb8c2e3faa714c0c51c513a1628d8e84a0ff14749b74f3180ba4bda11ec18b04793bc60c0907e9ccf068c8644c4f83064ec240ec3f9007601f2001c1251c6e0fdc38e881d0022000c8e449198d6e143c34f834708cd210634e9272856b0ad406041c7838e21049ef8c4f1de230a41a48347158a30cc5d5851f1e621b2429e853b1cce2464133836107193bc60e388411de22b1429b8f309de3313c1a5935b1865313e9f98c450a0a290c26b8c6d038e21049ef8c4f093e147c56280fd09761eec908869b1de220cc899861d26ae31aa9f9c1c7108214dc2b753f18a161e0a9efc51b27bd246648c891701814fb602a905b021924e60d990748e731ce4366484188e6135461d893918d64fb430e904f0c5e1974405880d0f6a20943548681188a1454420493992324fc48279191069e14dc5218917202e19a49f1864718660dac614834709ae31b449c81b326a22b12401c8030c7d4fc6232904ea7df194c3675233a4661aa29f4c2a92069319602a83ce838f4fb40e393f11589071e9f78c6b0ac61b44366829d27d230cc1a7862f0356246448b81c70ca23194845893910521b04373865f05522cfa9f8c5630da24fa41a78c33069606ac94953e98ac64fa436853ef8ac606ac48c89170d9a1b448cc9017053a0d3c9f181c718662b141a5893927db135c6364939a26624e29f5c5190ff9)) (q (ReplayFast.packedGroup 6 0x26404b92a69ebb024c04b92989df73d740928efa9d53144c75452ff816202bc3b18370a5fb05640e052d58f42501a89fc097012a44fa90bc6b30c324faa8e4d1c9159e143c56651c98a26145c64750a5812e02648ae50a3848e027c13850078d66185472d50058a821b327f7c61b0cbd3f9649f87628f5b036409c44478c3e111c3d6859e9eff44747ee44a988be125200ac4a900293a9685285969b63063c9d84a2b8ae63c7a40ec0cf103927f630b9332922715248cc47a58b9e0fa42f747958d4a4ca2218c31b08611cd60cd91da88630d6c99286d108621b3a19ec33d1c12479a218d3e724350f6631892d51c290eb62c4864b0c15084e1a3835120320de41198fee83cb0d4417940e187b229f40f2864b150215d431780e114e24bfc5418a130426507418d8a5b0552197c40587e5122507960f28a2a850f133c3b541e58d9a148c367834f14e24bfc54183d914fa284c0f2941d0d3a0a1c52d82a90d9214141798a4d1d4a2a043599035069627f428e900685e71adc1a39034850f0eb4070ca71050e28f41ec8a7d04260794a0e869d150a0c7463c86c9104620a4515850501c21b3c366835b0a46293435b87fd069227f428e8a79226a0bcc540841f2399038637392ff15060794a0e83d914fa18bc325865f15020a8407043ad8636084a143ca1325fe2a0c10983d914fa0c5452d8317150a29c4143862f23910a1e1d6821307b229f4143831514b60c5c0f88a2b27120794a0e869d08622a0431fc3c11fd510c6166886b00ee16243058247239a4f047869323048a293420f8a7900661adc1a385090216205c7bf89fc875b084c18b8db115090a1e1ec8a7d1426084ca0e8317062a2a1452d88db25fe2a0c15483d914fa50742d98db10b3e166433f86a910521d6437382310456197c33280cf103a0a1c22886ed0f2a18fa183c5cf09861e94183869884270f6453e941d04262a142ed8a67086216f43258a8103ca1b2439a82cf0d2e14142e183ad14e2428c24f8a790a821474462c5032386134a39ac5050d3212748518a7088630eb41098a850bb6299c0f283d914fa473454084310d2a1b2428282e705d207c407b85b914e21fac1df8fe488631b34a1086cf0d9a079c16684c30d31079e14c90970436079c17343ad83ca107c21887350d9a13241d685890c164f242e743ad883e1cd436684c90d9e10c492e83ad0f4a173c2c5842a8f4b0a64916473584262a142ed8a6707b229f4317864b150215d482287fb0fce3c72218c2cd0862192c2de93c125f910c692e81e50d9a23141d692170e6a10c21d6c3ad09ea10c2109c1e510d601dc1098a810b12192c30591cd0f4a28f41668699075a465c843805303be03a401948c58b120b3434c81e50c964734366941509ea4eb23d2c1e504262a0432591cd083e1b34364852309e229e446282f38a0a1f04273849f14e1084e80283d914fa084c51e919703e2507a109ca2b149a506c1ec8a7d0aea1acc2f892ff15060794a0e869d0b660bcc3f48feb0b3207c402182e705de0b441098a5b0d924f640b9804d22d1084e16486a306a21aa44118821105a1de440c876f0f2640646e48395109e1e9413b81db01c60aa410942f38d460bcaa0dc3d914fa15d435981e50d3a21ac03b9005149a0d241a389fd14b6506c3648a3d0a3a1a8c1648a7114f20f0424f90a51fd540161ec8a7d0aea507444e87e50b3213ee0f8904c83cb0f6453e8a710782079497f849b079a2a0c533848126e213720f2c1e507d213ec54085890c96401436744fb83ca0f6453e8a7107821b1c7f587e30fde508c36686d109a613ec0d1802f0b164c8c184811ea847148c2a09007a26a29e2802c3e91ecf1a642e781e983d2508a27dc5f107b229f43178651208a10ac2108a790a8213ea0f2c3d914fa29c41e0941d0d2612b42558a79200e13740f28a810aea10847f591350fc6148c3f7900483cb0fa432586250d9e4bdc2e7861103ca0a647b38dfca00f0f6453e92ff150612ac53c84ad14e20f0426c8a6709360f3424090071502130ca0c50078be210842179006a853090c1a254278d6e0d2472d54258c5e369aa11c299060e086a97fd2ff1455508626485cea83f36c42dc52ffa02e0f6453e86290bae1764542941f282a4bfc540541f80ee21ac31485d90eea405c0d386450abe4e4c33c52ff94ce0ef497f541d87b2187c53e44ef85a20b9a1ecc5d1150617542e98a67150a5074357882310521f0437383d9093a1b2430e84810a0a197431786cd0a4613bc53c84e7083e10848e68a809f0f18746c6c4810cc91e9616682cf147a29341fec34727a50f662c08699058e174c5428a130ba22a0c2ea86af10421dbc41486e70f4a299c30e84811b1a4be432e8a5b0c5e369c3678a3d069e0d84351922d05f23e1c11383d907f950763158a2aa7ab4f54019541b86be3cac6d3838b07124f9623893e4a833192c36654178a961b42a0ac47108d247329e1c1a12785504e25593ac937708344dd540f80b6503aa08c0cd01a203546f6540f80ba01846e8540d8d62104c26e540b80b6033413b80aca26b142424f8575078208442109134a267162489946418c824732a04c0c300fd501e0c280d30e194c869908654a80b0a5c12a54038d4a08344275401a7c61b429ffc69f0a2e1ff29fec2e5071d4fde01c93f6843b07a410e4dc18842) (q (ReplayFast.packedGroup 6 0x146458554d3858609aaa68c3511b91533e34a821c9dfb4fac835814a99cb3bf467254cd837a06cc5674b0998c2185c6354a8f96122a2c30b8a8e9613186c30a8a8885030a141408f90940328046728b0903662a02501ca8314c206dc50152d180de4b4273ccd791cf22c62a5ac9f915b206f457554518c864012897c697225d17262a485c8a463192c91852fd83024bf2a05c589296940f630f903ca50f1424943509b8302426a82ec50f20b910c689f8430a813023ca0551938336464a29fc02d0a7d1bfe0c586fea7ef1014a2853f3889a4fda91fc259247d420612e9080a743030c9f949bf806a5022424c849137d3f660ab8fd89eaf18847ab46418c4219020a9c19d02a54dae350936a8d231a7c34850218a16408211ec0610479426631493a09d77185c75d49818d362602733c61721310fee1fd8e668a7f006c29f4f558c3e3d523e9c5150fa547ae1b091eaa113146c84443358a220cd2985c5092615514623084bc87b70f6c9d8502d8c3240b2841c05321054bf606292fca7f706249fd52d78342039c0b49450a4b349647f6429985320882500ca01036a06f45714a019402297a836c51120d9423675e908c9d87143c96b8e5a86ef0ddc76154cb854e18e432f4113836e044a39bc5110e6d270628e89c0a2c71a741549162a53b1ff424387d7253a22642a954c9a1b63722a63c6a5137553161a789baa98715148cc547f8c3a51faa60c1bd07bd4cf610c81ee93b7143c4ed52358d3e256a7b8d1b905aa0d9c7b849eda46a1aa2274c49f13da13a407b933ca07b145481e54bf81fa21a2a5ec5730f294fa61a593e8a0930d2c3c14f1d8d3a15cc30f90491e393da629886cc9df73bec70b4f039ed23c0c0928e22a977185c5e854b9a96e03042a39400a96f15148c445438a864e8aa5ac64b239a18443128dfca9671a7434f8cfca827504c34c54b183fe4e22871c08f21c50c3602a83d2843b0c341878299043952be30b85151d7552b67a28ee7024a37eaa55cf9106523e6aa54c317232d43a687484baa4db0d7c93654a7a92a1b423e2c2cd0f8941f683e82f8a893188ca2454a58d6e0b2440c54a3901a52863f98794a93f0f041de8d02a2031444880549d8832126a001c44d000519ae33586c8a137049c84d4647a7c6505c323549b8b8a0a6aa4cc53b292f1944366549587160e249f286cea9272aa41a38aa6a6fb01a49be44678d3e119a784ce471e11007600e802d0219523614c91709fbf10fc21c8fdea4d349a4a4683bb16d9524608581090b19523e02a9160a91b0f0493452738d6e49caa45c6431b4d522689e86d081531e6437783dd015201f2a43cc81037a31c2979d44d089a4bcaa42c179009a05da8bdc053009e05ea7e5c1db22f608e20e8c0af03a13ea61e08fca81d703ac7d451fd866207fca2f4f4381ce053279dd1fd05d91f562aa87d509cd14ce29993a29e7338347e483f91f85377e6ef8f391bc608947a14f398452088c6f04ddf9e76377c1138f389da318a47685483805a006c10154818c4a091c138547f89061972907c617241d51c60859470a8fb042c8f7547b8c861b3aa3cc35103660cca87bc6a9055243daa3bc3c10421086e2c4801f003a173c10d93c9017e48c29b7d36f248551d60d9837b0f261464362547383664a4a5f2cbe50cbd49b61669243062a49f41c4838b0616014c936547183fa47ba98ac61d26294dde2a59376935f141c8aa85530d0226baa37cc1b09063022926c09908d24932a36cf011d72048c70f546b85760e22a34c195039d519e0de91f8a8cb18a424a546385a604248f854618c621972a2fc62b0b6151763178f6aa8b7145425c54598036042497a544b889e064c3ef524f853a493a205c0d12895011e023840aa8af0a3484a927d057951561668312a8a700ec1fc9436a8a313cc0a6514580b64512158c76d0561511e33b9446a89f4f2484a8270a89b0fdca1b53698cde4da2a25c27d219d44ee22683f3227551262c185b08e9b19b4232874c88070e7c20154478832125292bc18724ad51163039404a21b443411c543fa87e02b2a21c34104a951062e586988c0b181434c543f8f9e14b2941c673250550f62288289219d3b7e1138edea7ef0fcc8b2512fa4ca0952861c0cd27ed1d3e39087a107c11d3620c912e842f0ea41f74009831e017417a8009219e430c3a6800f042d0026004800b0e9d50ee0478281219d48661d29218a87306641e85437819e01faa1ac5b70726116c1f154338ac6134aa18c5d50b6b18ac2da4403880611ba64ec6b3193950be0ee9196a85b0b9c843942b80a60432a11c4c50d314e8e28e93a2993b1ad435b8c9ca8434c1470c47858f0a35f2006c00d0b71507e00f83ee88bb11743ef541d80ae0f52089c34b0a26044a754c34b1d51506e1a2819f067d501ea03941b037a06d454b541b96be06cc54d54079426282c0db89eea7d703c40a553e786960d1c5655333863632fa994c347120623528ebc61923ad4c96288933a8e6f120c2ad415f90661cdc0af5287893e03f425d506f98f241bc80c488b8a3214544454ddb8c26376c943516d8126025c8b6498f8a2a142c4c749c5862a0d7c18648e3a27e250c4e285070d6a02bc049809512ca074c1a3817501ee269c34f8daf0f7620cc442861f11c5459e210861922ce139a953c6251bb53f0634e8fc0a533) (ReplayFast.packedGroup 6 0x192c2e74fc79f7a25644a285d512a6186c291806900ca2644269894b128e127434b850926921aba7dec8990d421aa441486e7128a1354a3f80769ea3019c032945506390b6e0a38f5123c60b6c8644f518d2e12c412583449e5f1a747a84f15a7c6529a14bc6090c1e0a5c9fc4f0988fe120c64440f381e64bd2404c8090cbd11ee319847b0cb93a5e30e8e969d730dbca0b46478c8e4f8c36743d79fd60f5c8224e75834e1b32729c5f31f8d391e0ba82cb212138a61548b6689eb13d423493ac8e9f1d3c08a4dd99fe63fa421c8e749b630aa460d495b8d3a1a7c6a448e18b961b3a3d3c3930e251d4699193d48e27018422d90cc8e230d244ad470f8d3212c625984b100651bfe6378cf706a232f237ece471e12394c21f8f14884b0b0c05f849886af187447042db884e0b6a19cc51121a109fe18086ce84ef332c57981b71a31076e0ed827f047509767ec93cf00f507861239124838b42242b7418f811a444a0c2cdf72341041e0cf833927d503c621e84330be901c635090a880bf14547fc40019d7200049de80f123863cbc032908705de0ba493d81e105a601c47e490d32496425473a8fbd1f4600f40ad81db00be041c1c8803300ae3fa41c9827682d7068c0cb838b277d041e06d808d0dba1cac8b7810680e30ba416980f1210e01c4083cfe30203068c08f407185d20b4c17790871d7200049de80f123863cbc038816b1cea056c37f8fbd249202ec08f407185d20b4c177908700024ef407891c31e5e3ae40fe8071023e065c8218f65104e387a078c00101e23ff417740f185de3ae473a803d020e3c0406c8001277a0ba416991851e5e056c0788fc9018e063a078c10700024ef407882e905a6461479790871e02099412b944f030a3ef47d1825d1f963f8a078ceb91cea00f40838f0101b200049de80f11f92515c7d1818504ba3f8c8dd8719214e04040ad8f2f032a071212ec199070a0a3c95d8370838b470417440f19cea3ae40838001277a07140ad8f2f230a03c417441c5818e3ae401e8f0101b2063e04d86fd0e2604040c2d0df28d905ae000809c820f3ae47808f6500020bbc0838ffd1ce9041e09080d9007a057406281010e261d42000c7110001040e083817480030ba416982ef03c209747b2908702aa4ef475c8e1f006e049c06581c51fc606140c783571e02040c93d81530a3a05f402782d9012605ac0a9918f1fea13347f684591eca387c0658eb9024e05048df9241084a3fa406083f504ea00021abc18501b20404855870f06ea1c5c7e491bb212a3e8a0c7ceb91c3e00dc032806f031d071612e8f651d72387c09382e905a60bbc9de8715038a0d5a38ac17502fa14749db4357a77a421c17790971f4609747b28eb91c3e049c01b82e905a605548b58fc90f4e1bbc853810101b2036c7808f2f033a463c89e425d8e2209720e2d16b038a0e3a0c7ce1f02aa09740c780cb1ec901ee01b80cb024e01ea12ece1f04ba421c709810284bb3ae470f803705de421c0aa93bd1e0251b406c825d038a0404797870f0e2a1c5c39386f306ae3e8c87d87a71fc648a47e44357a12e4f247f1916f1f79097675c803702aa036408087130dfa059473a80c30135071617482d305de421c0aa8eb9038a047c78080d906ae3cbc0b28e75007a040438787150e2e1bcc3888e1f04ba36c47f14711a1be0bba1abc2ef06ae437c70f43579d720364177908702aa00dc080870f0e2a1c5c39386f304ba3f8c87d916f1f464f247de425d870a3f243d390971f45040e17482d3210e3ae40819087277a49ec0328eb91e5e036c046803700b60ba416982ef03c20554080870f04ba030c0668e751f92013c1319457249600cc7d18fbd07224a0212eceb9006e055479780db02021c5437982e905de01f4038825d1fd20fd413bc4cd1fd909760f080570b5a080a0c7ce1f1d723c04a3680d90e21041e955815280e30bbc1f881fd00e240fc70f407185d20bbc0fe9087277a49ec16983f103f201c40ff81071fda0fd41e68fe8820f4df46ec4103824e040a038c3f11d7240fc70f8071024e51b4081c11f032e3d92038c3f1207e387c01b8071020e040c0aa80d901b63c048e18f2e80e30fc481f8e1f006e1c4c38a86fd0de6063c7b280711cea030c04d815502b64614797407187e240fc70f825d04c63ef47e4807106ad063e38a86f30e261bf41f8903f1c3e00dc0658e2900f639d412e82631f7a3f24038c06f00e201e41138fa3212e526c10f8fe31fee171c7f683f508b63fa49da8ff30be609dc0c9818f1fea132c7804277819a016c13b940921c61c540078102a9c7023c13b90cea92b3cac1af83152929538628a83c1202251da0afc34b02bd0bde17b8c0ea9bf187440b54dd8a621b42122c523206107be12281eea9b70d3c88a507da0fa0dea746c61b1d1941d60da9074a9b31a7430d9272a31b0d448c69402a55b4ab4a015285a9a24a14a0151cd8d3a27f280cc1a1029d256e24f86b712b51dde1a8877729a13a461cf85c907dd1d1e29193dc8e6706d43a38e910e651d9632591cc88eb0664a0b433386a20b2463c83331cc6208c4168121030e036462787790f261c6c80c8dc906f21cfc047827702ae1d9406884750a4a070207ac6950d26046c07a50738a2e04cc24f90731b91454e02b91529fe3144c7f854d79956144c56b54d58a22)))) (q (q (ReplayFast.packedGroup 6 0x1ebc246861d0136532c724818f242a3b22078c0f1117504b607888bb272201d40968185837a2342096c16100ea1a84354882b0e4620a437380d502aa01bc05a806900ca016400b8129025a00dc0c28edb03a643642b1854d1e223c4c067844f286e1bb437786f70df61ebc246861d0136532c728818f242a3b320c2c0b503c2058435086a910561c8c0968129006e16dc1e381d30ac643649c8806f00ca104c0c28f191e163c6c22c8e271df23b7c376879722c9061605a816100ea1a84354882b0e4604b409480370b6e0f1c0e9854d0ac6436441486e701aa0554078806f00ca005c067844d286e1bb437786f70eba1e5c37d87af091a195c30e809b2996061437e92151fba019402c8f17031e3b3a0c2c0b9004a10ac0c285f103b5061603284e11cae061477944e180ca212442391a11c950f1e9c8806f00ca10642098edd1db208561c992f282c3230c26c939081ab4e440378075016a01a40318021002e073426c84d5021a01dc43d81b701aa21dc4d280fd1b5a3a7c27084190826275c7518e9d07720f1c97940d5a722135403b887b0a2601d40db834b016a0734078806f00b2085436c86a11f2e1aa4411882b105a1cc43ee879302c24f742ad837b089e035413d8193117a396c32d87668db321bc07e8998842b4e4426a807710f6144c03a81b70696008400b810d016a0734037806900ce01940318e7f1b5a3a5474f88af10a24f742ad8459019e20bc41f86d9000a3e5c3518214905f06dc1a586a10d524a4c411882f0e6239ea45fc34f062522f603480631b2a45146c742ff80de262c26e851f11d225e44a38fda81e301bc45580f109b2230a078c5b303c201bc3538e871d1e22fc357882310521f943fc86e71f9626444e68ef70c5e197407884d5116e0c747a888bd116222bc03b82ff0a1e127c7de40f180de3ebc4bc857501e23faa77bc06900ce173c8a88523209e01dc03a86af10561f7442b94c1115d3b5e0d787a69d1f22ec2ea88aa9d0f17649c844e18bc2230a00ac4e1002939b635086150c6227b2722c6b527e1375e20c867893bb18ac9a8498783e247ba4acc61f20d9251675e83de84f3187c51541e184f207844324333868e53420f0c27903c20ccc43b49058f7215cc74748d189aa01da199c333120a01da199d2bd00ea09e442e86a318f2208c3da894501ee4ef442f8347066623424a2c2791b5e264443348d18a1e417c35488230f6a264443386b50e5e10f472d47bd830e070213cc8d100ea25143de895904f24af448442799096019403192c300ce52b41f88c79105620b43ee8793130e116426a899100ee26340de85070a4e3b5c6f2855b05ea033c13c837c930f31e441587dd09aa264403b9467131925664a2895900ea1ef472680f711a2135403b851510a253024b1c2cf245d257e167948892b3148c3de89451c9a03dc03288d100d2135403b850f09a612747db47bd928a393407b806500c64b0c03394ad11a20fc40f08075134a2564171890500ee143c0de8ed71bca257c2918459032245443de869891670bd477d47bd90a6019c032849d13b212ec48f87bd05ea1e4c1be88b304f309e4113914492bf393407b94c10fae1ed46d7895d932226ca4acc94503c201d405b80b500ca018c8cb904d123e0dc44a0895386a23bea4a2c0b503a6241626a88d191a2498c1d992bf128d234695e81e11f6201bc48386a30d52208c3da8e890e5e26444b741e193ba02dc46885d70586078405c80b509ae043c0e984990a4624149c848d1928a23424a3d2371d0e25a24a2c5dd03c201d405a802510c6251403b81d3244206f41868e89246e3d7a4a2c1e110c602d44a28667115239349a881cc928b177405b80b5002e008c36686cf0aba0dc46c58203209923460f080b7016a019403185e911a21b34367852306e2043c2b188631b6a22a42d5904c91a307842f480b7058601d405a84d710c601dc722810f03a6148c95c88d125bd241603b807511a33c944c348a98042005c9a8810c83c302e405b80b50042005c01185db0bc2178c1618fc70a46522436693bd209a0b3c32a810d040607840b391e28cb303dc6d74075928a251c48280750bce22a405b82c30cb2019c0318f7b03fe2342482c8a9128e256432c80b500ce019403189dd120a083426d8e6d03a652b24a5c6a313d9251e4a3807512be19642ed85d512c6254c30d92bd120a1a8c81285751f9625724a3c0750cb202dc033806303e23bdc454407580ea25642ec894480eb01d44a58659016e02d4826919706e21b3a03ac9450bbe254c4a381f10d4201d24a5c94b120a196495e494b8c8625742bc862f128a196400b8023115208343ca85df26d2199c85887f112a6082c1014947928a178c4b14659928a136426a896300ee251c8ad89911296127c283865912be251426c896300d2019435788231bae148c36684d30c86177c34b895d12a63ef630b93469baf20ac3ee88230f821cbc24f850709ce10cc2a948618c2a518232cc99112963ef47f189631fd214dc03b8507016e195c161806700ca018c3578861063a251c411882b059a1ed43ee83131b5e15542a986cb01ee36cc09381210cb2375a7f4c9911296251426a930710c21abc7458947104603dc3da8dae9fc73ef44a28fc789b6043a7dec9451f7a13644b14fbd9f7a25647e58fc712b93f2e03480670b12) (ReplayFast.packedGroup 6 0x16ac31281f1132e236c4ce44a180ee1284364850f035602d40348065004213840dc914b0d5e2644411882b21221ed43ee817b0aaa03dc291871f0975138600386c9016e0e1413286cf0cd60afa250c50f000e06ac03380631ef60bbc1c280f7114e1b420c7c11709aa01dc3648559031e21dc43286a310b218ac4ac886c831f135400386c90c2601dc05a802109c2063c4d2850f132226cc24f84a1259642440bb80f711fa189431589e71f52275a250c0070d9202dc05a802107021b3c33582bf04b6099c8fa93c4831f135400386c909c2045c2ac861300ee0fc463c86a310421dbc4c8818f09420a841c086cf0c5e19ac4f689a08943263400380b9016a018c0128021071a4b2c1a79091124e05dc16489bb05ca0be44cc8fcb085637044ce418f932231e4410876f10461f043da86a3000e1b2430980b500d2019c03280630042143c274838d25960d3c84881771da203dc1728daf0976377c0c7884d125226c424e868f094206ec0d882ff1376134c17c8e630e261b2c09289ed044637e2274c0070d92184c15083810da21b3c291862f0cd613a44f689b08ab3247c48480070d9202dc05a8021132224342ac909126b24b2c9fa80f08ab305dc07b915b1b5d138600380b7016a008490d838f132242440bc8ed104ce0afa1e3c06700ca3bbc2a78eec8737019c031868b0d1a12ec17e81210246378217fc2c904120d5417c412fa7e604bc1cd84b8842b2224a13892683ef043493e41e18c3a312a0edc0fd121106e60338063002e008c7bd85ab0405063e034806700c616849718e11044637d20c2c16f25b105861ad89aa822f48440034105a1e621b2078c2cf1e0d01d64d2872f12b9002e29086c8800f01d400381e10d6204140788fb10bb227ac15485d513ae186c34e8f51069e0c74034806700161e2c3c787e50dce197c332862f0b9e15c42cb92c7128210ec179400b80ea001c0f086b1020a03c47d885d913d60aa47a8834f001606141be410583c21ac47a8834f063a01bc03a86af105a1e4c082929306fa0d1c08b92c71245045e03a80070552078435880f1063a1764963893c820b01d400581bd00ee041426a9262820b01d400581bd00ee041426a80f103c21ac401280170bde16040ff83cf28bd041607885d9020903c60f086b1001601d4078811702c2063c0d981bd00ee0d64444889f112a3f84447418f83c21ac408b818f13ae1a740b080f1063a0b3403a806700ca4b1c18989411b160d3c35b83470a0a187c88a418f8d5e20b43c980f100ea063c150866f10fa0df20c7c1e1000e1ac418e82cd00ea02d4033806500c6063c0e68ddf03e206e445f92928373045c03a86c106962254806888e831f078400386b1022e019c03180b501e205841ac81d31bbe07c418e82cd00ea0194189834f25261b041a392c71262403449b416183c21ac408b80170046080c9c480f711ce2374a70857311d9045e078806f0bbe25fc931807503c21ac403785df13161abc41687930c4e001c033806303fe52c43af81051bbe0a841bf834b05fe221a082c00b00ea06cc9688359110d03c60f086b1063a02dc161883b0bce03c408288ec81e3001c0f086b10bce20ec05b82c3001601d4032806301e20aa408b816105ca36cc0c7837d0f1a209484588fc831f07843588065063a0b3403388be82c302dc16181e110761ac42f380f1022e51240f086b111fa01d400382a91cda23ca08bc1e10d620c74082c1ff0c56512408240f1816e0b0c0f086b1063a03c4172944911f218ac082c26d258e3b92078c1e10d6252c447c400b80161364431400b83c20c7403a92c710be0d1c35b800b10da21dc4c8886710ca142406ac61f1895002e43184d910ee26444338859296203dc2ea886f2116208c3da8daf10c9001e42b939109aa4e4420c810500ea01dc0de80b503a64e440318007082637a2003c10500ea01dc0de80b503a6002c06a815500de02e40348123022e1d0c3a287970e4e1bbc4df80071d463dcc7b78e691fba059c7ba8f272546062406e80f0800f07840378069286e001c01c812f1d3e0b947a0412f889a0f7208bc077016a074c03a81bd020a4e44005812303c2045c09782e508263a72097d39108263cfa08bce2d031d041603a8077037a02d40e9818f001607840348063020a37ac7b9812328a63a7c377874505ca38b47a0410580ea05840f080630d5e20ac3ee872300ee06f405a81d3001603540aa81b91bda04bc06c804127e61e643ce871d020a53044398116820b429c08241b980760e4c03a816100c61abc416879310561f7403b81bd016a074c0c7800b00de016497985590ab6064422c86c30a1e45941bd837f10961e8414294110e19063e0378075016a01a40338063025a01dc0e981bd1e9237840c78f4b03723d1c01d82148373104c9c8418f88324e42096c4d5272103c626f813a801701d4034806700ca04b4775818f037a01dc0058459089a3bbc2b08eec8017019c0328063025a371c0f0806f00ea063c0dc9391037a049c74082e51dc200e403f86f70f5e1bbc3a281af02c203c435086a910521b9c20c8eed091a1874a659117001607da0c7c16100ea03c435086a910561c8c41486e700ce0194031812d1b8e01a477580d502aa01bc05a8059002e3b4c09481d321b2158c01b854d1dda3bbca1b80cf089a1bb437786f70df6)) (q (ReplayFast.packedGroup 6 0x414443851f0d9202e4312862b1f5e251c8548978820b4a1c4b791b70a361b2410a88d681f7008c88d40b98046498a03ac02310c500964d4852309c20ba2011c02510ee135403b8991134a26cc011889f02c241d44a04023804a26944c889b3093e21dc26a8077022e247c01185050d8e019c032806300ea1ee43d987b50dce1efc3b787d7031e02e42ec89e1041a52b408286a50a4603ea082c00709ce154c21089e728f6190c1c08eb681f7001c8ed86d1298a250205cc077022a27aa03ac02510ee135403b89a5132226cc08b891f0172019c032806300ea36bc1e089d70baa278410685df092e27ac2418e0102463bb2012c11709aa01dc012885d132221944338c7910461ed43978105078221d42ef886c81bf11cc82f4025932202e4012802301be10a426a8077022e141407d8909121a3af40d68523031e001c366862f0da213848a891db093e141436381db03720e3c17380f7249612ec356860f0f7219fc48b87f70c3238e20edc6c7000e476c27086d1070206e4172817304e6231a0dcc0210e2a0bb41da81f123e23d5448841ad8aa6246c2ec89150d4225642ef891081f731e441587dd01f6063e2828007035605bc2aa852309c21b441c182e881f731e441487f50d461b1c033806500c603ec08289a10bb23b8c4cc81ad031e52b20d6c62f0c8616ec2bc899c831f001c36783811bad041641587dd10521b9c08a40fb98f220ac3ee88210ede20a437387f510461ed407d8105135a17644d881159b722264a3f41058d461414003820d073616ec31786cf069e0d6c4dd892881f731e441486e710461f043da88210d461a6c00386b51b5e127c39780f701f60b3c8ed90570a464a2207dc76f0f6a141436380b5004242440ba83b501f61e04a5282c723e20f0449840fb876615c41cd83c101f64d944e340fb80d2019c2ec85cf0baa18bca3f89d281bf13542908022816f3794710854f1c3d008e0c784d500ee0fc405a806900ca018c01080170372073c08681f709c20bb417481f1094202dc01180df020a06b443b885510ca1a8c63c80fb10521d6420c822d1c62374c08a851320bd04560c38459022906b60328063024210646e9410590fe06d442e40df80c610646f640238042005c086806900ce019403181051bde37ac6e28de1089e037c06c81150046076c43f402380ce018c6f080651b8a01a46f58007002e008c17a820d1bce0f841c087a10d92378c71a85ab1b4609a4101411590ba08343a7410580d2019c03280630a9e034c7458e331baa380c421885d089a060c06c82090dbd02de250818f037201a403281f70042005c08684e105da135403b83f1006e0f1c06780b70a9e049c2a8887710aa219442e807d035a31e437688230f2e1c5c3da93b1025e3c4a05bc18f037207dc0108017021a138417684a1078e135405a81cf00ce02dc08a8f4c816f063c0dc806503ee008400b810d09c20bb425083c7019e07c426a80b5039e02dc11381050246168476a4105806e0fc402c887710862154432885d259e01f435780fb040e175437688230dae04143f283b90aee166a08ac06900ce01947698f490322036409181150e3a38da1e3c4d5016a073c1e384e9016e089c20c85a11eb513a603384191e950f1e01b806900ca135403b83f100ce032c093887710aa217403e8513035a1a8c37686f120be1e5c38b93b109d20f1c775840d08b2459477444e990ba210c034806500b20824867841908b23c42250c18f037207dc0108017021a135405a81cf00ee019c031841909d212842ac45a1a5061b222acceb31d2a153c75844e99b5a36fc2a78dbc8943135403b806900ca134c25589c3093a008400b810d016a073c20984e91d1601cc03684a110a6227c48f89b3036a082410385251d3e39fc74e83931e61128625589c3093a1abc411882b0f6a1f7425d8889131a06d439984a1124d13a643b8fb710c9138603480651ff507de8a884e88373063c0038021002e07dc0dc421581720094312842a8373148c0c784d502c2264403b80b5039e06e41a7821510aa219442f885d0ab2219a10ac6c90c26138410a889f134a25044d98559869241ca10ac9c30d4631e410a882113521dbc0da8883111a0b24356812105f5138643f89011212247c48680fd0e6506e64c88007016e1b3c31786c9071a184c150866b057e4b9c0dc8559211a138443f45599386227c4d289411366256c07e871089c31a8c84689ed113506e643b885d129621d20b0c0b5004226440a68161000d063e26a8077000e063c0d581b909c24b1c8ed8909123e148c4a244e9800e019c032831513b2412a270c1b9031e06ac26a8077000e13843518c7910561f74250930313511286003835b0941138600381ab134a143c1ad899109c21b444d993bb0a4604c493041b9831e135403b81b9134a13a4270c0070a1e06ac4c889b30ab20e1436885230aaa1f5c3da8daf01ee1384177455980ce018c7bd81f10d9216ac7aa89d689d306e426a8077134a143c003818f03560e0c36786d10c5e148c2aa87db0dce1b24333947f13d506e6003818f035613540dc838309d201dc28786d10a463af42aa44e989d2045c48444e980ee31e441587dd09432644368898d0a4647e20dcc007035601dc0338063256a12844848c7910561f744c8898d0a0e155429186d10d920e1430981b91ef6) (q (ReplayFast.packedGroup 6 0x22720dcd3ad09ea462208bc1170d8e06e42f44239868e4cca110d30d0d9907a61888c7e8373162432587650d9e40ec7b34117822e40ec92e8429075e06e434c864b0b9e07a436741b9876a06e494d8bd88373037c20f839b04720f040dc82d51a4d06e61e0849f0a2a037c94d822120e21cbc09987b90f661fa43d587bf261206e422084e715de345423985231b6d0e6e06f839b19050ed6364862517ad0e6e1e08311990a0b5698482699f021faa11cd29b17b9045e08b929b17b2224c5ee8bd701be0f0439787b90fd24c245ef42219766085403b8f2f17bd08561a38bc483b718bc82741618bfe1b2208bc11702c1076632586ce82c31b242ff86ce822f0a54364862527f1037e30e861f1a4101de03b811703b6058406f86cf0da214c44e091f5135613cc6c5833c81bf1af435980df03b633241a781d91a2e01dc08b816113822bc40db837b0f221f7410a87470d99085603b86b303b6076468b836718760d3c08b81612986037c66486890cfa1af436586451a4a37cc57881b720fa08345b741d989ae07620b0c11702c2150436841d98d66076c08b821503b23494322900483b3085435981db1a56340406f8cc9022e19f411085230a62345c0ec8d1f23be23a43ec851d27ba2bc20ecc3c103b1088635981db1a56340403b86bb0d0e3f5c61d8c7910461ed425d80f70442347c16791f117c1088607b80770d72261c8064215822e076c3598d01042a08842c0807709560b3c34c422183b61acc6958d0101be332408b80770d763494845882b00ea1f7407b82210a4614c468b93dd07be2bc40d592d284431acc0ed8d2b1a021aec03a80f7022e085403b84ab059e47c40b092ea842b1acc69580770d7619f435c86bd1a3e49d403a81f783e203dc8f741db822e150408b945102c21b420ecc6b90d0a406c84541b99022349a0d6c1b714cd063e003859082c301dc1b38117059e0584255818f200a384c3028344831f12ac2a0900509a61a6432683aa82c3045c80286b31a52037c664834f0c5e0582033d47100cd058635986b90d7a2dbc1548be4825b41ec9ee4117825a1b3435a86b31a1a045c03b412d8d6a037c66086b31a1a01dc317864b0c86342c687816106ce04b20b0c6b50d66343403b8161048e2f620b0c6b50d6634343218d0f0c96342c31780df198201dc19f82d5025904be32786ce825b30dc5b486b90d0a0aa44048794822f2f6431282470c6e1834087c58f25b9037e00380770d661ad41ad923d01be043c298853d0a763434367864f0181043e35a810f022e34443598d0d1a0e037c291807706b61aec33e86b90d9e51ec3178d0f13da1aa4150882b071a1f740d58554822f001c2188076821f150406f4105800e10c206fd1db00ed02d69058e131e4501de00386b700ee31c435a8c7f016a320429886b3190e249439c94b8816b1adc49286b518fe1acc643807718e202d40828c8b000e188432186bb0cfa52dca3d86cd06c6148c15c80df0cf1041635b807718e21acc64380b52916307c32185d70d9e2d1c6428361041a08843588d98816b1adc64480b50da21b3c291862f017236e205ac6b7016a1adc03b8c7106be307c64486b3190e1a1436694190c5e3214a3f880d29422d1a05cd31d28fd02d635a854118fd01de35b86b3190e1ad463f80770a3a02d203bc6b7159601dc0d98a4880ef1af435d86b700ee322c35c86b518fe02e464089810f2614c43598c870cfa3e5c1bd834f224632241548b468173153426e80778d6e31f435b80b919021acc64386b518fe041428e887100ed041635b8a4901720dcca4381d50d62364a05cc6b70d66321c35a8c7f0a3602d694d8bb280ef1adc641854d0d66321c9018f0909360f341e08da080df4e8ca444069a10a156a033c0071bba277c12184b080cb1b44366834f0c5e0cb434685f680c74f340be40598d6a40ba01fc19502c60732012c03f03b2026c878823880470e14a1c4021800e042c9cb40178b1218949eb8610800f008c00380210636413405a82ef004a02e400b91690396147c45482e700b24f7c90f919d02f1016600380210636008c1778025017222a433984db1d81009601080070636008c173810f0a461382011c00700420c6c01084d700de0084087852300ee045c01181f1000e01a4032890709a613844b4849d05d2143c07b84bb0f721ecc3f4876f0da2476c1a78923004a25fca6388aa804b00842e98fcb12f216e44c1402389b2008601188c3022e2294351802101ee04144574021804604b401188c327220fc442b8021000e01dc45780250702045c4528c7910461ed4351884502c239f4287806900ce0194031805920be26a409381211b8e37446e6812f089a0a1496a41618d4604163568104804b01dc01188c30042215c457800700ce019472681ab070a0c4445286a3004901d633e868710d1008601084d500e903ee2108f788043008c45780fb0046008424f8105932222c2010c0770a1e045c08286a910461ed40038021071e06ac7dd852309c243a2082c6a3114900864c8850f022e1abc45288571162208c35186ad01fa1ed43e080f710f612e4010852309ce10cc82f4021800e008436891db09c20e0c38a83b523e240f445b40fb8046230a05cc0070042005c85f810c80eb4e44011c0231f62008c03a806f022e241c3518e8918f2208c3da80fb00ee) (ReplayFast.packedGroup 6 0xf82038c2a916d901661198eae802f005c0388059000e08e202cc059002e01c40f694b3026e001c0f483250782187c1eb822118760c641af946b17c1088624f8077046a175c69241378a2a01dc6848c831a3e127c30c84210442148c8018579026e459ca128c38844301dc80b8f2b1a3a30e409bc579026d07b63218621123a51ec366810f022e19ec231831b018d075e0f894a8822f0a540f681b90ed501c602c8017296601c467c8cfd0a16187c08b8d0103ae175c67f41d798fa32fc21083470c3e142c03b8a6503ae14dc67d81bd0f62205c75a91150fee1efc194902083af0cac366413785921a94400919b0ff64c5a08bcc7d197e190c0eb947b0d9a069c0878233052a49bc1b886430d9a51ec1a782ad068e01dc933407180b2005ca598071026e07a408b8cc1068e34341e0851513f9045e1e0861f0a2a01dc24f83d7022e33220f4cc7f07ae321a09bc3c10c3e1454321862103ae51ec366834f034e043c119829506e207a409b87e30fd609a486d87bb19820d1c196868f097104dea3b8571026e1822038cd091906331424f834700e2405c0eb85232062347a038cc83198a0d1c684849f0a2a34740388d1f0af2088412286cc8443108430c834700ee4022038cc83198a0d1c684864328f61b341a78523021e08cc93780710d060cb43be904f0fba29a4a608d1280e3190c366852328f6069c1a78621190633141a3849f00ee08841568071065a15c43be86090f8e2f9a156c2c7062e132c187410fa302043c7ab4221869e320c662834700ee30e41b882c9052a01c42b88f5683af1dd43228589055a1902038c80123361dec20f832d0466460202cc01703ae016411085eb0c8a405c3ba8da706c201c419a8cf91a2230dc351895926ae341a19ac007066a08e64b68238866b001c3ba836106c6191480b83d7130a448433d8be080e318842c48641282a40ec0388428864b25c411cc9130c8d08d62b982c90d4a3a92110d4b31a1233f4691850b093e088468f8421046a347432290171b4e148c61c84e70ffe1f0a11ac49f1a4615e435082350c5e369c24b8c38846b108430c850b00ee459c2fa85230ff63cac40082c918710886321948b0bd6162480b86410eea4b7481d836100e300c4833405983ae005ca5980591a1233e468883c11982187c28a834700e227f46864071878201dc321904f1d86341a02cc1d7002e52cc03b850b0442187c02c80711a02341465f8421068e20cc3e3832519fe405c29184e70d02396a038c071202e148c11a9135199101c61e094b3047233346648071198d0cae3178fc084730d1c1e0861f0a160f7c03b8a2b1a490166110861f0a16075c00b94b300ee08e46828cbf068e1b143bf832519fe405c32087752266148c20f834f04660164347832c864b01dc1a391190f0508e600b8643047216243208775055b40ec0dc8f668473088400b86430472333466386a112b2413c661423983ae08d61a383c10c3e289a110c50b03ae005ca59807719fa348c662849f068e088468f86190842475c8188523202e3474350857906563ad2110cd23068e127c28586430c42088468e90170c821dd4291841f069e139c8c591e08443142c35082350c86127c285908b10461ed43e0872f086e088211ac34700ee1aaa0ebc0171906322c63f8c7d093e0f040eb8c87295e31f20ebcc7f18fa1cbc3dd882b211631e46428c1f0b12190409bc2cd026b06e434c40c7800e3c52032c0070d9a1944a004017802e17bc92f83cd2966128403280c719f20f04686851513fa001c2ba851512e20d1c5ec8cc10636538473380f7093a0bbc17485e9208e07f434a82d320ee00ca063c065002e1f44250925f2966031c11a83d71a0604dc65f896d12d6108428580770f62205c4198fc10fee1b9c3df87dd0c5e18cc31890210d9e1b346d38cff026204cc09a83610a462ba4273839b093a126c67d922d1eb2120c1ab855703ae3ed209bc3d712ce25ac210850b00ee537c3d88fc11cee1efc3f786e70c5e18cc11b90210d9a04d409b852309ce12948278cfb1d960d5c1e282ad0dba538a11ac5ef00ca031c1eb8d0312da108400b84a124be0d1c1a48239197e2ba42f482350936138467d4311a63633ea063c50b00ca005c3e885ef09420f3403b8d010782127c063900a846b001c1e340c7800e34041e0898524be0d1c1a48cc915e20c6c7aa872f03e21ee417782e70fd2042c34b869526120b6483b8d2480cb005c3e885ef0942497ca598cfd1a3e0c946848421093e142c690897b12ee01dca6f87b123ae40c486d87ef0f561b9c0998135026e148c70a8aed0d9a34743178065062217d411b82351a2615f47658525066a0d5c1e180c7216d0c960038d09084234844be8077068e331418d8431294e30e41b18361064a34742749499018113a6690849b1a2613862418ff2864b15e435283248943321c6418c7d07ae31fa24bd4a511dd10c60039494864b18c424f8e151e5a1fec192880087c304d409b90b687af10841e083d6850f14dc14343df88420f5e89a889907ad0f1ea4c839b27c203040d09400876b18bc813439b800e526428f86c9039652146e193e3233a0e32188c00712fa1b34a4c86d1053a12548c34287800e1b34a4c86d10c5e0a747c59186822f0d1c8054017822e06e42f494190c961d940ec8893002e189414342d5a07a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efe30a8c108f77144428a8d3a8f6714542888d3e8f3b039c82c47918c564e023bec1b7271509be7fe826e8ef70d5c2c284e08ecf41a4074453d86de14f23afc34b15611d7683493828ea3186421081331e591ccea49873306922ec23a7c031003e080a388c6b70e21150e28a8d38835312ac2a1411d823a06a23a3c50b15e91d161a59216891f123c0604743a5c2460c72d4739803e4912399c34b29251cc6010817c8e3f1a4c2e684d282a3039c0a847158ca6194406047139e0a1632388c6b3195d1c3e1a593fe8e0f03ac34c46fd895a166a377c0e702191b6609086ac82033f5c26581008daf1a7478f46bb875220c208bc6430c42045ca3d46ab852a043a346c1bd1f65045e08b810e8d134c8436746838c9621f233fc4fb11b519ce32586d48cd7152406046679bb2199c21a84331ce1199e7f3843f1ce5191e1af92ff0a0114f629e86d082f71524a4b406380c605ea2fed2390bfa4012320d3b7282e42420bcc0a1276e05e2308c36d27dd0cd60d184d2820b02bc05d833480df067c9234017802e01bc08286108c6f0074176455f9226157a308c61109b90b76704814d05ba479a308c01726b601ba306c913018101be0378913002e0f8489f93430181001e003870e8963001c2584605800e1d422ffc007210517de00394a68beb001c8fe45b7800e4932075c00701d5168600391868b1b001c2c6459b800e49da2c8c007292115de003939e8abf001c3234559800e43122abc00724311556003924e8663001c198453b800e3c3a299c00728010ad600382b48a03001c9f144ff800e4f9227ec007276913a600392da89c3001c3e244b7800e4cb216cc00705b11246003849085af001c16b4343800e0d0a259c0071ca9129600387068943001c9114497800e38aa233c0070abd118e00391d48573001c15c4357800e40ca197c007206d030600380c08067001c01942158fe21e5206fc7f90fe101be0378cbf01be340c67e8cfb14ca06f45b384830c360aa4332881302bf1f7439b40df80de33f465f94b301be29945748d030c3614641a580770ffa1e2c16d8b6681bf135c06f4101859e0d9c90340df800e01bc00b851f059e04fc3648d05197e340c4b68bd70c4a34045b382a91cda33fca4c9327018101be037821519960cbc662406f81be085403781011a422bcc537834b01fa01dc30f949f08cd0406080861b01be085403783cd0936118c03b94b306961ff4405815f14ce2834154835682bf01dca59834b002e06cc07e815f0262536c4d5446383aa52d457583c109063dba1f0c2cf06d70dac9e186d08203037c10a806f2966040216dc2a9026b0d2c0d9837e81bf005c10a80df05b62f8c00382cf131251c409a8d2907ae343c0a3851d0a020d14121870e85b7005c10a80df05b60c945ed43df8b1e4c8a16dc135256e0c9468b83d71a0d04d60039471227e0b3c312824723c60b6c0a1818f026a183a06fcd211a26037c2418a69037a1cdc3ed87e10dce1e4c5b682a926550c261a5947484ef0c749de410180ee34846628d1315da06dc1a580df267501960de8736802f09dc0328017298612ac2a09451200a1b4480b83df0a064a341d3842b2826134c017830902010f7e0cf814b09663bf21cdc53126324d8c27f4277802e0e6c2a08276878f0a54a3d43c58a3a480a1e1c3a70a050e6e00b84ab0a82401491c93a3251a412ca4441ed800e1b441b7932c83cf12ac8c88533214101be28b850f15d5019600b854103ce25b4032806e83cf005c2a0801700de09dc0f38215258a037c1e0839b064a29bc57980fd29c2130434581ec8737299c57580fd29c215d42b9839a84ef12ac36883631e5609dc366439b9a2a506468b41e780de1b441b18f2b0d9a085496281e7002e52cc6908d1301be120c534863d09562bb413bd3750a3a41fc364811f0bfa0e9c269406580ca17a210ac4d70bdd01c68d984fe80df17bc0f38017296601dc03882151a06527c66580df0a2a0d1c26b8d190f061f9c0378919201603dc25b831703e24792037c5410956332c68c807700de09dc90e41ed8f721fa428a8ebb261207b210ac5ef042a135c9624335800e02f47419186842b005c2a08214865f0c94661421580e2186c2f781e7002e52cc03b86cd0c5e135c10a87fd10160cbc65f8cfb1c520d5a197d4b3002e079c2f7807109ae01dc30d86cd0c5e08543fe880b065e51fc661432f802e079c2f780710d9a18bca5984d7042a186c03b87b10f56205c86d87830f6e1b441a783c12016130424e868f065e04c428184fd083e147488a881102ae2baa10ac61b068e08541a48cbf19862b641e0851d0d92189466485750b2e2394a3f40718bde079ca598cfd198a01dc28a834701be34843fe880b09ae344c0388356865b15d4a52432b8d860f04156867f0d02242c6cf4245800e5264a0041e7865609141968c7d19060f341e08007168e249418d8431294e175c60f8c85041a079c7ce432d99060caca59801718fa31c428a83c10a821b343218c8713fa199c96493e6865709146418c8918fa135c64083258a2a0f0430d8319a3e60b563eb880b0229084628a83c112b219fc340890b04210ab681e88ee84d306ac9ef42459906322c16a8c7c84731a54168947b20ca3d5a11ac255280a0a54367422182664a1c8ee8dc883db34a4a0c8d2683d304cca6441378082) (ReplayFast.packedGroup 6 0xb3c9de905901ee051c5f58daf17ed0f46165889f145a25ac5dd42f986b2038c35186a70d5222a417c88230ef21ed441587dd105a1e4c28581fd03f20c7434782e90d2e0b4c6c5851d1f5a0f9404a83d087cb1a5434b88490d4e13741f286d388260ec21e8c093015e02c47ae83d102e91a3e35186a905f2208c3da80f71b16141428e868f1b5e326c6ab897714f51a3e359861919220d1c730450b8c524d849c4821305a203dc6488a4f194642646d794c102ce05cc64d852324150be6a3886a7063a44fc9a281f910924ef408480f70c524d4416786a30d5220ac3ee88210ede20a43fa88230f6a142c256859b256e36944c18daf0976355c53d8b7f1aba1a2c34794c1041a1e5436982f8930718a49a893bd14e62dd469c8d43037a08347a2816f1b1522a635180e30d66260c4548cd29307038c353831d0d461aa441187b5131231dc1648cd312ae1a6c4c181f903fa212401784ad1b16147466e849f0e5e52947c483b30ae233ac7d6907693071a9c18e898926c2260c9c4498999a64ef407b8daf256e3372071c6a30d66185c0718989131a42a44508760844731e4416879310421dbc3518351270a213c1bc8223280d26364c480e30d461aa441187e50b721a9c18e81f1209a1a8c35488230e662aa434d92169313038c35186a7063a1aa441187e50b7207c44c3d38905ce41341688e432131038e3518989130e0ab4071498b8d4642a463c88230d361acc2ba8819072a0ab463c88230ff247b435190a92002010c2ba86170d6624247308015176926263518987055a2f1a4c3c6a70d461aa441187e50b7207c49b09389268a260e168909902e6362a4c0c513189525fe1568b5a92f71a842874979961e2a243ea8cae92ef06f49c249718a2234f2468c8d1161d1d9e3b3810c92df15042904901920232ba4b4c61517a5241e2108cce8d1b0b2c6038a310d1a2f0245dc6b30d460b2c45d8bc717a618542878bca91771a8c34d8811121221b42bc8f79083e48e45d88bc9093e5292454d1831226255c28a88a92322413c29b9351053a19a42d048a9913e396a44dcc7910561f7441187d112d222ec39b889a8e8748cc73684831ad508de07b88a881c71a8c85480e3077a005a071c99b120e1acc26a81a90e85005663c88210ede208c3bc86a30d360b24199906f046e52946dd80e3002925ae1a892a11801236646c8a5a92d343043e88e6092cf152c335495da07a2e9a4adc34b068e2aea4a5c34b1549251e34d87448da718bc1a786d2928b2b940de8b0a923324647df8e9b19c10eae2e483aa8c8f0d6c3234941868e4a12033ce4f00cd000e0658002927b0b344e2453f805e14fa49bc69b12b50cf619d833c9263016c85e463d8a2618f2403c05b100d0dde36183768fab0d1ca3c45078a0e1f52287c50f1cb524ae166942c92531744a1849278c2a3cd2492c3f725e50a16359920e80130a1400449238c4a428a2fac9030be913a6274884c923f2c2430d861518bd246e500861712323efc74d8ce492332b7c4ff81bd160d245e02a9168922b2ab41a48bb492230d24552490d977e0d2455a490b868e2882484cbc7120f0d1c5da48f991f20d2c1a389f492030d1c653821111cd23f660e8349157923e64fb8349148d23ce56e834918e923be5e888ed868e2efa473cc93068e335a472cc95068e336246ec6a910461f949af48d786960d1c56948d1855a2bea463cc4b00ea4ac245bc695116e0b62461d1b7074e21fa45fcc9d25c2312a2a4c5491895217632880c68a17145442e92b70a1512d634d8575215212d43c048bd99b224ac57248bb99de351c3878b10916f0fac2e748b1a4fe12ac2cd48af945a51cc55848ab9882143c62947f7867a1b3a2a4c6b70cfa1a1c3598ad3192652fc52845018fee2c72079c5490a0103a6363869901d203ca348c49f0d21225644a8ad1069631da452c31d26c20ba40fc88a49153351c6d792b71ac1229e1658810914b1644383489f85961faa44ecab706922f0244dcb070696338244ac34706922b7a447ca7d0a2627fa0a0d4990a6237cc1cd814129112236539851713fd22260fd8636910f14542888b729107162c9e5487f8a5e214243ec515098121ee1f484ab02f61504269912710ef047c017842a90eb382434c47478a3214543a3487387d24c4c893486f859e21ba438c3470d0121be233825728351cd690d8735039d21b65e783471779219e35b86b316a5219628a850b8a1634c242fc51519211fae3f58bcc835306a42a094888d03396c34086a30d42217c95747fb8ff643d49e991c890c7077c31b485fa0c231722a1c5110a85217628c8af88ebf1d7c5e6485995660d245de4857820e067c90482e890ab144428a8c3e90a7315c2878c4490a306a4255907f2255213617382ef02160b62425c02105d9212601082d905d1211e5ce83471735211628a8ada908728e428b89f28ff71fec61f8513157d20fea5d90ff19d920ee17382e9290650aa31bc2d10c6d20ce28a8519157d09be137826c85bb068416e482f859e51f48d1481197a60d1c5e04809895e0d5a400c6b70d6632e23ffc68709711fee28b8ac08fef0d2454a47eb868e2eea0f3d2b703cd1f8e72182708fc33dac8ae864d08511f6e074810c8fb3013c029817c8f7f1a843df8c128f8f0c0c36847c38f864a3480247c586da4d023e1c5412389)) (q (ReplayFast.packedGroup 6 0x4ae2ea84dc80cb1a9c18e8903257e13a41e484dc802b038c35186a9104a1acc353831d0d360054032812b03ce2a3c4ff8a5d111a41220f3c6a30d5220a437388230d66088c0f3861503b62dd43878a9c84471a8c35488230f6a1acc56f8cd319de255c07e92870a2e185425d8cdd1cb6127474291b7112a0b3c82693bd0292443c2ff41e78d461aa4411869b0e8a2c42094c845200d0196111812b00ca005435186a910461de40f38129200e217c432833302623a12094c6150256019400a8347169e4be4240812883cf1a9c18e93bd01ee019411186150256005435186a910521b9c41187b503ce076e15481db0cbd079e5ba8daf03ce2dfa111c12b00ca005407186a30d52208c3da86a7063a351c35986190a2a396c1a38cb1277a03dc6d789bd1ac107d61568a0e828313542f7412b8d46005446e812989aa005a032c01501c61a8c35488290fea01946778b610c2a4cbc67586a30d5220a43738957050d019635186a910461f942dc81f10c2e005428f80e310521fd441086b30d4e0c7434d82e7058e25fc19b932f00ca1ff425a8cd502824f42032c6a30d52208c3f285b903e21a9c18e934505ce0b1c4bf88290fea0cdc99782d10d2a1a5c9c486a30d52208c410876f0fca3fac1d987f911ba005c156894918e6335401083e70762107c8228f8f0c5e0c8484785ce802b038c35186a910461f9441286b30d4e0c7434d801500ca2a3c094812b0b7227fc4479048825707c482688f91cc2088c4fa8513149904a635989f714ba23642dc84fb11f1019607180150d6604ac032891911350196353831d00ca1a8c354882d0f2620ac39188290dce208c3fc87e50d66185c2dc8feb23da07cc0f881f5209a0be415492f9026a197c31a863302521fec7304129868e20d49c494cd159e0ee407b848b1e6204a217ccad529aa3982095c0e3002a1a8c354882b0fba04ac6778ce112321cda114c2711f5609ca095c6a7063a038c00a80650d461aa4359861710461f942dc81f1209a0be40fa81f30ff247b47f585750256185c359869b21ea1ff2095c1f1209a1a8c354882b0fba1c8c41486e710461acc353869b11e64e2417380f7058e20641ca947f09061cdc31a86330cca06ec798822902550be66738ad513022b9211bc34b130101960ea94070bde179c20e8419082610242d98de51eca3d7c7b09453223a44ea00ac0e30d461aa441187e505f200545478065069a08dc1e8434d8d4e1a8c35488230fca1acc2dc81f1268a1a8c354882d0f260d3415492f907fa120c52640658d661a9c50a8a13141e16e428781f1068e4d1450440158d4e0be435186a910461f9400a82cb07a216e40f89361058e262a00ac0e300ca0be400a82378d4e1a8c354882d0f261acc18e8619046e0aa497c83fd0d461a9c3a184831372328c167947111490bce2418d38846f1a8c35488230f6a1ecc6258347196208dc9de40158d4e038c35186a910461fe43f286b30d36185c2ba85b91fd647b40f881f526c24d141638819072a0d3415492f9055a1a6c2968351002a0bca296c483191d0d363d98c4b055a2392032c2f901c61a8c354882b0fba0d345c8806517090d3635488230fca1acc35386170b7207c444393451cb60d1c1568b4885f31a8c17c8a5d055a296217cc6a709ba038c35182f902aa1acc3478cef19c2334c30a850f12a2255435186a910561f74410876f10521b9ca3f8db90e6e18bc31a86330a46061c0dd87df015a0d343e782c90daa0d3c17d86d90a591a3e35386a30d5220a43fa88230fca16e40f893610d2e1a5419b932f055a334441587dd10521b9c66a947f1b720fa431785231ece1b5219bc2ad19b10be64bf8b6081c71a8c35488230d4e0c7434d80e30ebe0be419b87450d461aa435388af152a20a43fa9357130e2aca19bc2f9066e1a8c354894710450cde3af81d505f21a3c353831d01c622bc5558a95155e27c403c81bd270a379455390df20990be6353831d01c61d7c4578a2301c61d7c353831d0d1e1a8c35488290fea260c4c488230f6a4d5c827829b1226189c19b88e90a3610b417c80fd250e4b942604989952e261c2e88ae0930f15e40ed8794920f1ccc444c889059e41349de89072215260e35384dc92d71414474490784021bba457c1ff130d22a630c8c4a8ebf038c31386a71c1e1a3e2ef80e287cb0d1c58e4309863a240c0ff94b109d24d14474803102e6426217ccb5b19aa241c1068fa081c71a9c18e80e305f20c241f28bcd145a2ac43ea8bba87cb1d7c82693bd00a61d2c8fa834f115e2f32184c2f90d461a9c07186a910461ed4359831d07ca1a3c18488951b16141430c8e6086131a6c82693bd1b1607f407b851b021a039c4d5834f061236bc5818a7b0f3f0d2ca3943098d6629cc57c861906111a3e07182f907ca1a8c35386a910460c7434d81d512324e143478895242e2b42347c2cf209a4ef40fe90df1bca142c7a284dd021a104c204841901ce3d7c7b08f650f3e00ec1c98925044e3d4a285d097279247d21f2c6a30d52208c3da8adf14ba0f94669928719ba146c6c543e594ba2b7c35186a70d5220ac3918823063a1a6c0ea891907ca225490b43e596c241349de80f7222233142ec8ceb1b4a08347a242f98d4e038c18e88a905f20f441f287eb0d664d443098e610a2a2faa1f2c6a30d4e1aa441187b5268a) (ReplayFast.packedGroup 6 0xb3c82693bd20b203dc0a38bef0d5a2fea071d33106f101ce00a86a30d52208c0368bef207a302a036c0650d461aa4416879310461ed43bc80150d4e0c74036862b03fe52c495f904d042603dc1d9887d192501b600a806500e601b435186a9105a1e4c412869b0fa2038c5c78d451afe391428a82a91abe398411b837881c71a8c354882301c640f435186a9104a1a6c0948d5105524be47228f9708e609a4699406d8d4e0c7400a86a30d5201cc3608065068e1b0c416879310521d640ed8b8f139e272c6a289d11afe32bc15492f9209a4ef40d7848508ee07c40fc80f7004243dc11888690722081c104806d094642da0edc6a30d52208c81e80150d461aa441180e300ca20a43ac86a7063a267c4738d51059e4134a3882a903e240544528d4a80e7005403286a7063a0d6403981db0c3e35b40de92a1270a0d3c65789ab277a05a46c541db80e600541ac80650d461aa4412869b0252076c6b68e452542143c6af8237869e258c38841db8d460ab2094c69b1a7a39140de92a11a664e141a789631925038e81e8b7680e70d6403283470d82005435186a910461f94353831d120244fc167904d277a07c40fc80f7004201cc2cc8d450d5a4072039c5712645019600a806517a1019e313935080cb005435186a910461ed4353831d00ca52c495f807319ad019635186a9104633b481e8cd6802b00540328a1f002a019451a86af105a1e4c4128a070d661a6c0338a450c2a0aa497c847301c627cc1a5904913020dfc2868a3d03564f7c51d40e3855218547368a4125f2038c51f862b26a2175451e8487146d019e00a8065146a1a9c18e806713e60d2c09488af147d04a635986171086312a033c01500ca1acc03380e3147e25ac45440e38d5e208c81e8a3880cf18a400a8065146a1a9c18e86c106124d440948a3e80cb0054032806701c6252c35788230d36485c552406780ca0054353831d01c62c6c03382c503b6232c5d684e9055239b400f8ba90baa2e7c81f822380f238320edcb1b00ce0b14357882d0f2620a437388230fca1a9c4648bad174e2e84154899b1fd638bc7f78e6d0bde10244238635069a3f12033c6190d66019c357882312ba2e82071c065002a2e72033c62726a6211c4b58c4a80cb1a9c18e806504461a9c18e801500ca019c07186b3106622a2071c6c10696256c33f8ac280cf019400a86a7063a1a6c55e86af10461f94033904d11fa485a033c1f103fe16e461840658d4e0c74032862b12064afc27483c91c1d019603286af10521b9c00a80e3046e247c03382c703b63182163c6af10461f9435986a7063a15d48118feb03e2413434d903d188e308497c834708761ff2033c6a7063a019a11bc6a7063a18a49a8861900cf1abc41587dd10461ed43598129115631046298c4b29820d1c2918c2700ce4ef432c8c4c82531abc41186b30aea408c0f8904d10aa312c1a3903d1841038e3538b3b0c2e15d481181f1271203dca708b3480cb0054353831d0d5e01944118c310f6a52c495f8c2d00e703dc1d9887c80cb15d430b86a7204607c49c480f729c230b200ac6b301c6019400a82c7144628c430a88a113e10056032801501c61a8c35488290dce1a9c18e83530c2a04a4163807303b60dda039c2c50c2a1a8c354882d0f2620a437387f50d661a9c11b82a9265e197c0d78635025601ca1bbc6150d66228454a4237952a08dc593412986a6019400a86a30d4e0c74163890702510d4e032801501c61a9c18e82c706a6222455b87d517810d4e03280e3058e201435186b312d222f217cd1ad09a50b1e03280150d4e0a1e18e822383fe52c448b92be83cf06cc4a24065802a1a8c35488290dce01940f3861504460a1c50282a925f2197c317904f0d461aa441687930596242c803837906fe0d442a88a4c850f185435186a910521fd43158287265e4be49a882c705f2120c07042c78baa0b1a17cca7f090e29aa163c48314fd0a1e31586150d461aa441486e70d664d4450984830cca0ddc2878a0e8447019451180150c564d4411141e780ca005407186a7063a28c453086a30d5220b43c988230ef218ac0ff904d0426294a032c6a30d5220a43738065058e0be430a81db03cd01ce2f6808907e2107420484131c1a3f147e180730f4d06be1a981af06f9079e0f382f90c2a019435186a910521b9c1ca83b911460a1a1dccb2916421204430439589aa019217cc065002a038c35186a910461ed4353831d05f22cb41ca85d50b022fc447d8be309d20cbc03c801f07d640fc43f8e1b17fa1ab439780f707660fcc1d884a900010e56353833789aa17b217cc2c7002a038c35186a9105a1e4c41187b50ef21a9c18e862b03fe52c495f904d042603dc1d9887d19290b1e032801501c61a8c35488290dce1fd441181e712d22f4c17c932f09aa2f3c35986a7063a1a6c4678bc711a623545e284e908f601e4017801f07220fac81f887f1c362f2437e83e3093e1ab4163879901fe03e440c857f0db50be658f81e780ca277400a4065802a038c35186a9105a1e4c41486e70fea1a9c18e822300ca0b1417c8615066e0aa4997865f0c6a137420485d507e2104c0f38fc501123f0c1a6d0631dae0dfa19bc223002a019416582f90d460f94443900685f3038c453868c8447005407186a30d52208c3538065025622ea0f3c2cb10da))) (q (q (ReplayFast.packedGroup 6 0x18dc26082ef22d2006442e44b580de13742eb84b5059a24ac1be84af043912d6107806f09ba17741e684b50bae4814829852f05de005c1ca83ef0a5a1d3a297c06f09ba175c90290530bba12d429c86950a5e507c3ed45398a5a20ea297c06f079a14c21f3c58d0b9d0e1e1fe937c841f0aec0e5c56b0abd03be88180ee80df083c1f3806f070e0e04338855f0396416c97686350a3e4d449738623236247ec6db91f5098614e429782b9274d072e18d83e7041e01bc338855f070e0c540e591b10c6a36dc28f9351098614e431182b9239605dc8ce87d90b8d0ae6084810b05c20cc434c41cb83fe16d20bcc51f0cea0ae46db406f841e0c54338806f0c6a072c28f90e726a223a408285af0b4e188c0bc85c702ed05e6170932318c901be338820f062a05e431a81cb0a3e439c9a8817725ce01bc31185bf0b8f47bc17688c3243d05e610786710b8e0f9c18d810902160b9419885f50b621b1c26e820f21ce072c170810902160c6c2f688b126b605e22e3c31b1d5a23a20bcc109021605e22dfc2e5106e472a2aecfad005e10ba146c28d24590ae629c85350571083e10783810636464426e44458b7e508a1f6c5a506a71a649918808841f0f9c10782df0ce208040fd83530636157c2f6438d8b120a7a0faca1503ea28721c1c1fb06a7160414fcf0d048b1bf4019420f8ce218d41f3831b062a18dc10785ed0b02091417691ef0d2e0b4c2ae844504a60d4c1c181c90ed250cc2e185c707da0a7a1a9c2450c6a19c418d820f0bda0bb434b82d30b020e3487283530cff170c827435386a6134a2aec6230d921574a0c42458ce20c6c31a820f0bda16041f382e10d32130c122420f8c4e19fc17686970d2a0b4c10788e90b6219e42ae856908060e3487284d28cff189c9f685b10d26161410788e90cf215742b4846f071a44242694671863619c42f7429f853e0302338c31b0bd64d5c31a465b81d64a7a32cc47f09022e2231ac31b09b904160d381048bef118424c45f39a5a120c68d45cd94de120c53345b988fe12045414597a792526c7b543f787ee37ea2b5d13f0ec51546849926b071114c61ca8016896b19c433b863b096a0e3a296d2d928d613ee0cc81ce8983173c7b390eb07110fde7cf83f71f4512fe02a87da896b15ac0e744a39f060fdc7c2448b80a6411c34c85ff0b0a080a1bfc37f1ec912162d683d280e712141138072890b3ee47298fcc88f73f147e183f51c190f4e87683d288ef425484b8388888b517c315844488db208c3da8825098211b2225c0f705c2112a236c9150f0511168e993d8887744fc1678006883b02cc42e86cd08da3d9a1fec05500ae0bba1f3c315227e11121cad259072a4c0470f43d1a1ae012417740bf817e414c71e43c988422e0a1dcc3bf202238ba1cdc5170a122c121cad2f107e638621bfc3f91ebd0df617382e900a641021bbc5cd061d088626c8b17152208841bb8b971b0a0c54636820d09aa35dc0da8d5301fa47a465d90751ace12ac2a090dd0da20e0c1c08e9527fa10746ef437789b213542ea8b171b12278c1bb8cbb059e476c1ad84c3253e1b3a1bbca911aee06d46a9869f06ed088626c89e90862136426a8d5318da0df458b8a9113d21cd42fb8cbb069e0d8442b83490442359c2a0900523b2449a1bec4d509b2354c6368b17152227a439a85f719760d3c1b188570692088443d8d6686ef1adc1bb4379869e24d43ca437786924c921a9c6cb1ecd0d3695f81ff0667245c17743098d3e1ec43f483bf0b2e1a2c80542ffa94651fa17dc9db11323cca0f6c53703d901c629e851b05f614c47b4807108d610ac1cd802f02950bee1b394dc83534adc0d442db984230941088c26858f06dc7d942698a2a25c211dc097046f024c94a422d8fca1ed42cb868b097d0826413822c840f120c30e947f0e6e36e4332933504fa061c85941dba55237ea0d7cdaf0e5e03dc1d98f3a826b2f2c1a38bb8825345b406040e382660cca06ac2ad191d01ce70e8e230be6381a036c1ff12064afc17383c907960b62033c34528363d0a032c90303fe518c8f8869505a212cca2f4015802a01945d5801500ca290c59f8c330d5e20b43c986a7063a01b461486b7068e019c5628135055231ac4578d8b18be141406a4067802a0194619806d18520d1c35b8a430d5e20b43c9882b0fba208c3538c45038e315c42981bd1896156c1bf865b18d60c24033406d802a019435788230d4e0c7482681ff188a019e81e8c5e80cb00540328a2f0d4e0c7400a806514be286435186a910421dbc411877900ce29441a382c906a20ccc427906f05fe0bec7788207047603748ab40678d461aa44118a75209a07fc81e8a8880cb0054353831d00ca019c0368073069e0d445df88890d4e0c7482693bd23ea014c3a540738f3e2ad2036c01517a2019e03286a30d5220b43c98823002a1a9c18e806700da01cc07188af12f204a43ea88d0825340f464940e391ae038c1a887d506f20aa458a40e395a60b6c65c407396a61f5454f406d80ce019435180150d4e0c7482693bd03fe07f408680e713560d3c3cf88d080cf019435186a910461ed400a86a7063a2b8c66b851701fa13041d992bf207a33b2032c6a30d5220b43c9801500ca01b4039812911da2cac0d7806701c60d445df41af977e25dc60241298d4e0c7403686a3002a) (ReplayFast.packedGroup 6 0x413c29b82f88d1b10847b141c7a25206143468cf0833f4644742819f214104168c884d50209038e0e38b1701c6359a126c24d15ce0d2463d41e9912a07a2284cbf30a122ffa331c553263a198a37ec9e30c2e3a9a08ec0c112ce0dbc08e466999ea2c5c65d8d671aa624e454843c78cfe0f1c30145a1a09e464429b89130c9219a497f85a08c9f44e4750460fa402449a301c6430c0651ea0f4c18519e232cc6c18b1318c6358c30781e929bd183e659835118c5182630786090c9e492236cc3a710a11a366b18cb31a92127c3464691830a4f1c6788c3519e6336c63d8cdf078215cc35282c90d211b2e257906a8d5b0f0435285730d21199e1dc866686ff150425594890da2134c0cf837e8923132ca4441c5867e12440e2468f9b1618a40b982728d1b0d1c91a46878d0e1a2e35b86b319751a1e1dc93c7126e46f43d886670fd206f46b88d770c7e350233fc085213e1b3a33ecd711aee350494894ae8ceb32ac1a88c5a849b0d2c1a38ad68227120c089412f849a419409746718ed63df43674667a22a2f0c1a88bae8c9b12bc26890e50da106860a7819f03421b42323c2cf23de478c0b394808c6b248c02694808c0745c436645cd8c3e35ba2dcc5b90b9900e601c944c871f32749709183071e312a2f9d35526a1063e0c78033221e1824307864f0499171e357869b0ad516fe7b891b9029224aa2d3c5a70d5d16ee2b985ba8b6b1abc34d85a78e661d1c2b5c8250ad61e0a2c7c64b28325234367456b8d6e1ad45db45518d6a1adc33e8179191a256464c453989063aa208bc64328a2045a25dc6b50d0e12ec64645358d6e21c2298c643022f045c366450d826a1fac10889088a07145464744fb8d36127c9874069837a01a21c5c38b17a90d76531835d15cd084e64b8213189113061a387fd0d8a1e2c3bf8212896b325c1a38cda896333d41a38cba883b107456a4477a46a1ff43818d54884f2a346a48d6319662c4c49c8cf0883b20d4195889487cf445471d8ce887a729941e08a688787028403143359bca0cd47af416186820cfc0b4816087732f0c1a38bd48763238c4da439b84e205cc364438f913e24243e988ee87170d2c55c43899a82120c6aa4387873634dc2868afe86ff13241e14377890217ca14bd4490c4613f414b435d836a06cc674433587ea3d820d6c1ad14ad0cce1bf8de485d3384c89c8340857f19344e4428d98b62c348398d5a841f150480284b1224e109c3018576830b1ad435b8ca082f31ad435b8c9a82d736247ac8d8281df1a5c0d38334818f351c6d78d60817f187430f8c0c80df2c646aa8d69197a2a4c83a8d788063021c018927d017e01bc063926d030a362a063c03124fa03dc92181f100de0b349b780ef03fe45840b580b3092a17a495380c712fa25b43e98984818f0b34063416b886200c2077d26d006302fc018806f217e135c28f8e5902f203bc97385ee81df396485f8179057e43ba018c0bf00de05ac107803103fe18ac95f8903065e0bbc426839f09ba1b240b780ee841f24fc2af403180de126c1e6803103c702640498666818f11141ca4031817e05ac1e6806f039600c4017801f095a17a42c683eb09824f2c23580c6839721340fc81fd109105ae2b5855f02d615ac05f806f09d21614197869903c60bbc2d681ca83c715ac05f806f02d613a40f1838f065e161434c816f0d9216a40e541e3a0aa01bc2b580c682d715ac2af80bf00de078c174810b02120b9c0b5856b0bde48140b786c9041e17fc2f48477098a21741f3420f895a1a642c7862c83c71a5434b816b00de17a41c4841d0c8d072e34a8697018e49742e483b082d7072c10780bf00de05ac174810b04060f4c25a81e3284614c20b5c20f212a1a54146874f099205aa15ac3bb1a710a3619985e8841f15ac2af806f017e0b9c34b82ef021615ac14685e922fa22da0e4cd6f077e34fa079cc3f18a60ee462b40efa69e44e407984d2817f02fc03780ef24fa4dbc0e4838f059a24ac1be84af28660ddc10e41c981de02fc03782b50392083a15ac0ef017e01bc1c5835d041f0b349b7927d248624ac3ed837d004e0c3c93585810e3e140c29a82b481df03bc10784fb0abd083e10780ee869b0b4c08f40ef817e135c1a680ef03fe17ba077c34d017e01bc2b5853907120e3c0e480ef0aa24ef417488570d2e3a14a1983870b9240ec04e84950ccd154603780bf0ad60d3426b82e300a620ec1c185ec869b02fc2a8806f09ae0d342f7455180de0b9c34b82ef017e135c29c838f220650cc33f85ec8a7314e415fc28f057d14e68c880be8a0f127c283452f949606d45664503859a20ea27dd13f1eba1d8a039c07311ed12d682a8498817f01bc05f924324fa4dbc16687db06fa0c3c2e0855086ef0b343ed837d06ed02fe25a806f09ba02fc26284c909f614b42f49201040216942d587db0d321b249de82d30a42140c0839185269d14b626485c30d9913ee03784c905de45a400f816b88de1b3205fc4dd00de12d405f816b240a13ec1c4416b88ee05ac1a6826503fa17a436485210956253493d837d10ba22da0b5d2790a5a17a4100832f0b4a16ac2d686990d920b4c16c8521279613c4269816b023d14b623b85d310761a54199d17d0b9d02fe03784b509360bbc8b48333003e013429685e9257e512405f842b0ccd14b617386950d2e)) (q (ReplayFast.packedGroup 6 0x93464e831d00be0684489842d065207541e58521056e362c1e391bd04362ae2194c20f00be413c1948629065a19bc137432d90c608d2194c0150e850b6e65b8b571856328465d820d08423e82107c20f00bd074600c80af016249ec48e8fe503a2410c00a831d06e225944a1892112a621e2163c24d18f62b5c7f88caa826707541ae8f2102662ffa15bcc7b15ae328465d81b70d19086e0ea835d1e423d3c6c8813306523fc466f420f8a62180c15b947a82bf0e0434441078a460de202fc05f0062083c089815f0436041c037421b82f60fa425585410da2506443984d306c621da083c05f0342057c0c28107041e044c10d82c685a7206ca0e82ec84431624325940b0f49086e169803107d2104c183822104362c1457f83d71625086e7ff893706920b6c10d87830fce3fac1e084830c7a29da183c03107d216243259419060e1b3a10dc2db1a82356c54287030cfa04cc07e85890c96086c3ed8e9285b735c46b18d4920ea2a32163cad71956325c6598a55036a40f43eb873682bf017c083820f02260b4c0af82c685a7184c3e880bf0d9213c429042c78d5e208c1098fff126e0b4c35182c685a7084c35b8fff1cb6509c3fd8afd04222c420afc05f0062083c1f4815f0956150480284d30da24a7c0d1834c82bf017c0898107126e1484364815f0c263ffc16986b70d5e312c41183490ed240f456142d38d6e184c7ff86a305921aa472d88231052208441583490f6a1b9c3b787dd100a1cd46dd849f1b5e1cbca5280410ec20e5c31288d1065a15fc4ff8b07112203e4241947f1b721cdc36e9233266a149c205415f82260b6c0af8c7910561f7435182ad0a5d0b461e08ea4858f49cc5634213995232c41088c94841f041c2f3419f8c6210842418926820f017c01881130baa24ec08381e10a424b9c0cf81e998362cbc3cf8c1881bf108406f419f80be00c42ea893b0226041c0f085210d92184c973819f29aa200444e81e918ce31644bd8c4683d32004730419f80be044c49d810703c214840cf86c925ce184c0f48859121a0bfc4888b9a83d332747ff8c4a83c312ac2a090050da20a7432a85c908d623120cfc05f022624ec08388670c3a3ffc34d852125ce140441241078062188c2c186c90a4212ac2a086990da20b441698107041e12cc100944882271354018405f80be044c0cf82c719ed067e02f8ad50226078407180150d161bf46c486ff197a2c646c1869d0aea3fc46bc904f033e18bc6aa87511ad1078602f811303c200544048c1a80bf044c10980e30cf6093402f8ae719ea33c428c91cd0782336a02fc2130cf6187408980e30d16093402f90f9105a24dc3c188270fce07a4154874508da318c31f8c4883d32a8c29c8b8a81c71624325858f0f49017e30e824d209e067c317864b00be24dc64e81e90ffa1b1440b880b0efe1fbc0719045266e0f22109c67b04261dcc089880917a9084e3af82a90cf61dcc3458113049a4f6c3d390f90cea175431581ff06ee19948ff880b102a1a7c3bc879304251e9e9ed8113049a46441a7805f10121a2c81a87958d3e2fca3afc773022620243af4773822607862c0864b0b1e382c0f085ce8cf7044c163c0150b12192c2c785cf0f4a382c0f0c3eb0c964bda089c1130cf6179a089c733066e078408986ff1b0e31bc65e8b9919ee39e4956411383c22f5419b81e1165e0aa438890f902261d120f0c33703c20b1c34d873329aa1e543b987830d6e2f023b9c7730f4d1e5619b81e1058e1d965d686a30f9d0b1e3998b6516aa2e245a082c71541078619b87330eca3ffc0f086b717620b1418e87948ecb0cdc3b248258f062094730908b16791d963998b1f152a2c6c58e82c7164d1d0e3a18b2e856f18a415b829504dd13c6312864b09e21d92416cb5715ae32aca6b8cbd196631ec0db9162904f2c5c5cb846d18d9202631581ff0baa24a4976823523a609c2402c11515ed13c627886c8865b1a6c35186a911a20cb4411415f9946309c5688a4f18f206d40af882a8ff732a41a48b0a8fd31ccc2e347d998be31141088c5689df15d42bc8b8c81bf385406f932e86f315e41bc94c685ff31e4807932e843f36046c18d711afa0bfc6314215843e3694277420b8aea082c10a47d5989209e463447d3966a084459c476998822afca6c8c468d2f512420985ec8a5f3254647852f0e6d19ee2f6831d00d911b61a893e884f30f0413c43cb879632aa1aec1b706b90f2e6748d5b17162c34099876886c351ec321829786c20d8c247867a84730b4c16886950d2e08e4a248297079617b21ecc69b193a2c04354882310521ed43fc86e708da0f6472d446da39e36bc95943d9913a216448683d908d901d635b86b300ea324a33ad0f917e62ae434f86748f9f187435488210ede1e9a3d8c61d16591d0e3a18bd48f4f2f4c5e08c1328062eb23cfcbaf182a0bfc6044795855236723b5cb85055a2dca3b4cc5b1ae62504655475f802a2cba3a3c015186a33cc67b932f19e919d600a868b238e199c73c81b70cea4fa2089c2a9022630223a2caff15ae2b2434f81e48e872ebc60a8bc315721d0c5ff40e381c632ea3a1c133128113c627886cc85ff18c42bc82fe8e6b0ab4581472388423542388c61d18351ae635c86c1177a4dac5e040b981721cda387d1eb24911c0e1e08d40850b48d41428d5285f3) (q (ReplayFast.packedGroup 6 0x327400a823901f21f44970804318b230fc1958c4a808708e406380e1002a03ec0bc80f90fa2327435780d5104640f435186af10421dbc1648dbb10461fe43e087e525c21a6c5b98d3f1a5e264c69e8e5b0aea236c7f58421294a010c0f983b71f1e411425386db06420c9c31987cd0dd613ac088852a81f305ec357882910561b9c3ee80f90d4604a435788290dce20ac3ee81b110461f0497081151ac235fc4ea849f084206ec27341b1822a351a0bcc307002904a60bc92e11a72328c6ab82070d52396c24f88230f821fe41838d6d25de108419384e7113217e2063c0151276157c06340e383e204a2063c015047203ec02f815501c6031c357882910561b9c3ee80f9036208440dcc115188d06c662a86a1041103e6630811518a5031e35186a91052208441587f50dce1dbc3ee80c701f203fc0d882ad037106ee2918532837304546a641b1855a34ea07fd4c7110252f207cc213022a035635180d4818f20ac3ee88210ede20a437388230f6a1a8c2a892e106e603e416480ff022a031c5458d7b041a531c17e834f02423b1207fc8210ede208c3e086a325c234e46ab8d6b040e127c72d94c7069e0c8c98840f98426293c656892f1266328c30e8e5b28fe1cdc37193350c7206ec0d8870481c7154407181b905921a8c35488210ede36ec35492e10ed607d407c82ad10561f7441486e7022a2de207cc6a910561f7441486e710461ed410d88b916ea2e445c68b7f09f651fc24187371b5e1cbc1cb857b266a48cc0d8840b01fe03e436e4209855a30fa103c61d0b9906e63e98b3a81f7005401885d501f5057e1a982ec81f70054018805f037203ec31586c903fe019403685df02e60e6c3c891eb02bd04de2418d3c81f706e411c805f002a0dcc0aa80fb033e04dc6098bad182e2fc47ea8bfc826f067c898815506e603ec09b8cb4833f177c01841378d424b8465c8c9f192a15e4210849f0d52208c3e087f9262e139a07dcc9d25c21a6c32b913101f608240cf808918222fb44758ba917f2300c21086a3059231e424f8483135e208c41088690f0248cc29287a90f8215f42bf82a50556110409b92ee833f4b841468207174a2eac0cf8ba2840f1a841648c79041a0bfc4118829104220ac5fd8c0511ea23c43da86e70ede1f746d782fd0e6e0484103428d97de0bfc5d0420996522c6c5918b251faa2caa07dc209177a03ec17f8bbe81f7308c07d8c2884132d4c5a88b4d1696067e2bc819e837308e402f801512764b8401883f10c46165c0e885df052a0b1c35b820903720a345d68c1317fa0b6c603428d80620fc431185df052a0b1c10492e105190b6e3508c790a1e208c41087b50f821dbc1688323298d0a362f8828d011223ac5d48bf918061a8c63c84832466417c41482a50556149c29286e70e1a200ca3f428d8c460b6c5d2828d17450b6e35086b718f2396c4118829104220ac3da87c10dce1dbc3ee94c7069e0c8c1688bf528fe27946dc42d18c46160c24f84ed035e107c30441b980be005401882391276165c0e885df17e22fa45d08c7910521b9ca3f862f1ed6382c0dc8670841318745d68c1305a24b84106908b104620a441587b50f821d643ee8bfd180e127c6d7945b035e10dc21e81f109da08242ad42d18c3a2fc2163c0310bbe4b8435c8bbd0062177c9708bb517820b1c24f8bb6858f422c41188290f6a1b9c25c83b328921c3c7b5862f0cba120c5dc41d18b0600c41b081d128c607fc032944905c207bc2594295965200c42ef8b23165a188c5938b25051b422c41188290f6a1b9c0d7947f0e1e517211cc113002906862b9849f0d4a0b241684133992e328465983d71975038e5988b4f0d46038a082c3470eed038e5a489591699005602f831d020a0a3400a90170eea05ec2a58371051e074c0718ed12122487c9ce40e38c8a068200ac0e3002a041411c82b7051a0c7464e82150d22244c21682db052a0d1c49b934b0ffa1e0c3b887b7058e1f54a0181331a9e1e1439742c798c6500c6be42b78c3246aa14ac347126e4d2c5ca8b4316f62e0c5cb84ef0d4a0b2424f902c851b017c08283590b424d4211cc05f020a189c9a8820f8bbe1372082c05f041e038c00a831d047204141d884dd052a072c1468bd4852b0fa42c584ad0aba1b4a146c687146508e6107812b020b041402f420f8bce038c02f831d002a07445f9869f077228cc8e38509193a2cbc08287fd0fe21d1c33381bd1811038e071947b0c86180c35586cc81c70c7402f820f0b12192c2c780e30b9e4a641f584e8841f179c02f8105041e0ec418e8583065e074434c823905c617b420c946f0001083e2f3820f063a017c10a810503a24b842f68419051a171c09a8811108e4d9c436428d8c3a1d92107c05f020a083c970855104361a04146853504262d241958b4e851b2d8c5ad8fe116c1086e30f861d1721083e34d805f020a0c740e887b125c2083c35e856b0d5d083e3d88b1f07ca312a082d191020a42820e8c06d0bd906862ec93b88267337ca018d6480bf017c099928f0abe017c09990050c921504368945106e2068c1bf413380be06849ab81d10abe017c0d093570ba21dd480b854b06e20a548998015084e093464e8937069e148c290861f1b160b1c5f981330519068602f820f1fca017c2af820e8267005418e81a102662ae2107c20f002a) (ReplayFast.packedGroup 6 0x4824489842b029e23a49388520829f002c3e2801d04aa490c82791910a6e465c1fd86270e72177c23793ed2756134a09bc00b00de244c3e28eb9123a0302037c0f100160b3406a85e700de04dc00580f1066e13743159197059a503420485b10d264ddc904862b003a053c3f193af0516510a0a7ce430f2101be078800b059a01bc06ac2e506fa0c3a037c13703c203c409b800b24da0cdc39980f7160232740a791c7165e01bc3348c15020e18c432f80d51015053e58087e90f7e0f6209bc0f1030a179a08bc7e9035e2f52078c00b059a03c48f882ed03fa07e409b81171b16053c36581b90a41053e1ef891d28a203d208bc00b059a045c07840f5806603d4302413781e2002c16691f1029d045e8f885e681f74dfc326831281e3002c09b806703e249f416680f10e9e03e41a7814f022e031c2558b0103760bdc07d8426837732745808733037620fc62541bb83764a4a0d7c1af17fd053e26a85ea81e3019c09b891300161f1475c81c501e24a3c06040f1801649f4399814f1602237c07841c5826e189c44b8067026e413c321800b24fa1ccc0a78c9d111603c20ddc91b189506be5e18bf3035e28ca09bc1370bcd06e69e0854101f240141b7928d0296449a0a7c2cd029d04de0058067059a04dc93e8733066e3ffc898854903c206c600582cd11fe053e3bd80f509c104de852813681eb03d408d814f06de0c4a0d7c939157106861a78121926e169c1c38121165d04ce2c481330d31067e20e824c830b160c25f944882f3025c04980b129a5058685283572891057e014802b0b2505267ac8668828b02ec1b786888267506427a889282330dbc08c8312822b10746254113874a0b4a07ccea1062503c647f8885189502d62c488750ce5019e005927d271100560ba833b0d9d002e00a800b059e44fc03380b501e20d149b0831d02d203e40ff81cb1b16138c2f340f9802a002c16780b501e24d84033834502d20c7408492b7227e122c34984ad065e03e41659203057e48c42f340f9802a02d4078831d227e019c0058109059e4d84245832f067e0da41a28163027e14dc26a81c50bdd02d600a82cf00ce0ba4005810b227e02d4121823f004203ac1d4896709a502d6033800b002a0b3c08a831d02260d6c16581610d9d019e00a800b059e04fc89f93bd063a3c1c8ed91eb0cd5002e00a82cf001612ac2a091db00ce0d140a482cf227e0c74709904d277a134c1d485fe80cf0054005854123b612ac07c80b5048e0b3c18e904d277a07fc17484d307524bec063400b802a0b3c00580f100cd002e00a814501f202d4099831d209a097c005414581f200549de823f227e0c744b391da826f160c0af40f9802a0b3c09b80f101f20d1209bc015059e045418e905706b61fdc8ed4115859e44fc82693bd00a6077c075874b0d32122c2c1879c816b02d400a913f02260b3c18e837d050e41349de81f903fa03ac377810d05f2478c36540b5826e00540898537059e146c25584d50d3204542c080b4826f005408982cf026e019e0338276826f0054167913f0226413c6ff8699063a0cbc08a4133859e415c1b58f4282530d2c7f8412198322ae45ea8c1b0d664fa207dc38b1eb2210467a878b01f5045618e883a8223190c33c848f0bd5041e6d88bd481ff0b0c13740fb86f62ae40db8c0881f30c749de904d00a61bba06fc34125ae1b42063d047235101b68bd92f480cb14740a2945880bf04dc85c82f2808707e40fe82df000d005602f80150086017c00a851d0bfa1b22021d2390a821b6200ac015006201b42ec805f002a08e4063804301f201940c2813300ca0adc89480df01f603fc1eb867d207a0b546c440ff822235a207dc9371ae2358c6c08d830906127c21082d522aa1f043fc87fd0a464bbc19383b50d99037e49b82b71a6e35241c48d411aaa354c2ba8421124e18bc366852308420b5471f92550ff20c9c2fd406d80be00540218239018e03e4032803112760adc0c280ff026601b406f8937056e44a407d849f020e0f0473384b9120a3612083cc631afa360416486a50af2108440c919b0ee21fc408340df857618a46248d491a9e354c105862f052e1b3a036c2b701fe087c09982b7225203ec03683c107ae35dc18c8d8880db31246aa8d4f01be354a032c03128c60194036810b281a17d207cc179002a017c06380f9006224ec1b085e682230c946ad40ff926e06145a18b5716f62e0c5c981a1172903e601889030baa165c0e840c78086031c07c8bf317fe30641eb8c0e81f7358c6288d651a6e40f43b887f101fd03e602180c7002a08e4018819f0baa07a206ac7950ff9031e08b82390086031c00a80310baa010c5d780f9008608e400a8763165e165c018871101aa1b1c8948185183651bc5f98c0917fe3054519820d057e03ec16a87b50f820b440d783270e1e10647c940fb8d4a083424f869f0592205c91a876f05fa06ec0908e3a81f3010c5e140d58472010c3648623018f05e45d79129030a2f0c1648bff181e2fcc3568c148087005401880c70bb208e400a80fb018e05e407c804301aa1f643578823105220ac3f286e70fba3fac1e081b881ab010c07d80c702f2005411c80f902f6084435186a910561f7441486e710461fe43e092e10fa2327472d8115042634d46a889a30e463e3c19381bb09d5010e07d80c702f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1274255838f01cd01c603a806f00c60b9400582cd00ea1f1492d830f0b4a4e52031c00b000e01c43ae800b24fa007403a800700de02c43e280630a3a3ae448986410182031e0499372816723bc48494af0fd5018e038800b003a01d4003806f059a362c031874f0956031a038c00b00ea01bc3e2925b059a01c401381190c1901c600e806f11d2147403a81ff001649f400380b1016602bc03840b380161dec03a40b1859a147c29e835911d21d3ca4180c70162042c101802903d902c628f91a700da018c27b84b680df179c003807500160074166806f02120b943bd80b10166496c32a830f09961b32037c00b00ea0cdc00e806f0a3a03ac2d2938281d7002c0038145003a01d40ff926d0ef601c604981d31c8d01be00e800b00ea07fc936833703f60b3498f806d002a04f405081d302f9005603191a700e1001e03a800b003a0b34003913f237204fc8bf8247049610c40a1926f26ba0f7c3bd80212102074c8bf8367002a03ec8f3400780ea0074005800700de1f14901947b0c422474321851d06de1b34088924b021d02e69ca830e80df00740058075000e179a031c063009e0f0a003c2cd263e07fc0fd8583214a01bc003802f025e1f8203ac00b003a0b341768075237245fc0b4816302ce4d7405c82cb1b16002c166801d05da01d48dc816302d2059c8bf935d017209241b38688817344fc12583df0e6101d600e800b059a0bb403a80b90f8a45b46c5816902de244c08e40b98bce01d400e800b059a0bb4085810905ce17d43159351281901d600e800b059a0bb407b924301fe045c05c807501ea05240a793c7237a1a2c1dc80eb038d052600582cd0d32127407f8075022e0bb407b924301cf4f1c8de868b01cd03d600e800b059a0bb408581092486189c07a92c907620cc203ac1170016007407f82cd05da03dc921814900ea15c40a5814f8a3a1f0a0a5d183193a4b84625890929c21faa03ac00b059a4f0400582cd022e05248c180ff05da0b9c92192e122b601d20a4c0b901fe083a07ac6270bbe4dec2d840b98bce002c92180ff003a0b3417682e70172147491384ab057101d607b807501e902e6005924301fe045c00e82cd05da042c0848c9d01720cc41d89227251614146259329119902e600582cd01fe4b8408b91310d32127464e924305da03dc1738107077248d453b8d411aaa353c6a98cdb037a18c405c41078d5e1ba40834117803a045c901851d0a6103d607a8c4a822f1a5c2f3410781ee112c4848c4b0d6e12ea073c3b901cd03fe00e85f3066d03d6225890881d724dc60a827917e5039e91a8bf281ab05ac405865f020e2cba05ad2cd228d01be311806e80e30cc4003406fa14a063a00ec01d001646e4166807101ce02d42df806f060a0dac0a693c10a821c7a037c01d001646e4166836700dd02d68bf91b906ce0b34937806f80de0c4a038c00b003a44fc8f7917f059a46e41b38071062649bc05a81df0526093c0fe84e311c214ea038d1b900df3db42a08fd6803b002c166806f003a01c43ba830101aa03ac17381fd01fd03ae005806f003a035407a902b01d504561668da71e5624f4268944080e30074037807101d607f406a80ff8b821f6a075c00b00de03ac00e4071801601bc00e80d501ea40ac06a801d00de002c16680712782172c8cb904f02f101c6005806f003a035407a926d1bfa0b342718071232e0c048c8811681eb16043ed820101d7171413f919681ab007400582cd00de421c18086cf0da2130ca2040718b120afc918401d80de019c00e800b059a035400e80eb03fa01bc00582cd01fe0fa403893c10a824a3c389407180de002c93e80eb003a07e40fe81ff030a01c40f882cd09c6327407a8b011bb604540cf8149084d03fe005806f01d600740fc81fd03fe061426e8071a4fa0b34271853d0a6e1844a4c832d00e203d404982c3039a03fc72e856f09aa5192075c06f00ce03aa090c5d909b903ae00e806f01d6520c005926d024224ac0a584ab0a821f1c97d414b830a045a090c0eb00de0614896801d2906002c936853d2322052c1a78e85024103ae00582cd003a01bc1008383214a16043ed926d25164b3425585b503610076037801d01d64d5c80b896f1b1503ae005801d232e490c9c4814f00de0614075815102f312ac2a081ae82a30544349800b00de00749219389029e061407584dd07d20b340bc91970b7a06e488484cb0da906e618984d303430db44b34151801601bc00e92432712053c0c280eb1602327431b823501ee24dc82587a50fb61274317804d04e209ac30982a1022a067c23b40eba48605e48cb8637059a4644308832d22120be4075804d29a50076037801d00cf17649ab84dc803b019c00e814f00de002c0c2825302a212ac2a09197034206be97d91090da105460a8869300de053c0c28067003a094c00592430342045e580912d022d0686005924300de0b348c882f907f6465a0a8c06700161f6c00c806f029e1e943288653030a054492181a103aa04720d0d12d0016490c0d09190830b162432587a4829f002c166806f259a12bc033810d003205ec07d836f06da0302037c06f029e03c60ee909301e1053e0378067003a04de9d480f1a71e1b3a037c00b059a03c406a800b00de3ae43e2891301e204dc0a78767003203020a7c0f10e7204dc005806f1d72) (ReplayFast.packedGroup 6 0x2ec7cd8f291f3e03ec0ac812110a200941f8807907ee25d481c8fa109ca0b3c0188b3716960d445ae40259e523e6c7d2814b1f3a015417182cf05b23ddc1c883a1004a0f747d08f910f321394897879b0be2108a0a5cf9b0116016c21c91651f42432ca1d90cf1f220a246e78fa682433e7c03582e31eee00cc7ce897507260f743cc86fb21c210fc7ca81211f4500ce34a84be801f01ac0d5818f1f4a061c0938eab295a0394065805b009a07840d1819d1e52133404f80fb1f3e02347cd804d0126055400781eb00660e440a583dd2196433c13d92531f29052e1f883f712ea052c8d7400f811a3e441408e410e16003c88641e1859a05220efc4cd1dcd07763e5852883b3006450e41d7882e37ea0e3c4c9038e3e7a0e8d2fd086a3ca48838fa0838f132c0e2c0031dcd06ee2d68f7a8373102426286ba807337ec7bd80391eed06d621a8e6a836310d47d041af82ba42d462741a188663e820cfcfa307ee3e7c1f9804b1f39063e26594ac830b13247d2417d88723e820bac33b1f2105267a28dfb295a049c8578eaa822b29c40db89fa817f1b348b886ce81671894a0c83ad0c9650543678e750941025e2ed803080e701cc0b0800680e7001c05f92e102ea141435f86c30f66221c94d92e704d2150c2ba80b3055201cc42a87ed029101ce3d9888701660aa42828fff25ce150c94d82690aea1afc36182f1244e1fb42cc81f102fa1e243c6878f0fe61b9c997865f0f7618bc04b813f0d9a1b3c08585910a8e051c08a811b0b9e128482186b1074e01ca0a3c147059e50a421d417d9ffe0d3c1a8896302f902ce28880b282fb1444281417988ea074a0bac5051b1602fa0a0c141140505ae16b830a82d30d3c36886cf0a4618bc83c83750cc1058626c803082bf032c8a041518b5a0f320a7c4f925b9052e05e849306b23a0a047c08f22ed016600380591912005c358904d03fe2f8a02cc01700b24b9c5f140598062332c00b834716e21b1c5f181ff2952174c61e8d27231a500c150877100b209b20a4c1d70b310516030809108a6433a0a1cb61037a2e120a0c945036a079c673412b899604ac368413f800e1ac4177413d862e4792099c2cb04a104be267883080c71eac031412b83461242090c0bd288d01b68a5806c823b288c1548a3082370a3c161411984ca0b1208bd49b022b1b3ca4686cc8223074c05d82c2821f27bc28b8a0e81cf039c5b041098d3a1a7c5ba4107a54a1262080c29905361b3a07fd305024a0fd477f40fb9f3e11647d24065a10e014c0fd806509c103e60ff919681eb145498a40eb8f921b32032c6930b0a0b5c032803281d32cb430a8b2a81cf2d6c1df8b5881ab443c21740c78c360c2205fc5110a2a2fa205ad38f24d619e2059c51519a102c62db9028812f1514a4b40858d6e130203ac3bd07a501c6080800680df44fc4374023851e008a033c3bd0569018e373806280cb046c10e40639d2e36a43178e04803b1ed400e40438d26533a014cc990e5e323a010c62b04e500763ff87fc80331a9c00340158d2a16142c3884a801706441ed400780160b3400e8007002a006489f91b922fe050c010947104860912010c36703b20b2a00cc021251e008400c801d008604240144043801610c4003801d210e4e2402181fd0b1a162429f4021802a001c0908019002a001c005801d0042017c18a835f022a4e9202fc097244e1b1c11b4021800e007403285910016006403182cd09c6008410c87a50c5e072c17281ef0fa2327499e8233021604242cd849d01ee0054970843100be071c14284b1096a15d4a70405f8fa24b8445f86af104620a43da87f90dce112c472805f0cb9019600582cd000e0064218938903fa07e414f801509c600cc257811b25f617040d0831280c70b3498f862b03fe019a00cc01d00320194014c01d0a3a0054003800b059a22c425593c124721504085928d0daa4bec18190868033018c014801900de080c00a812b000d01be031801500160b3400e809524da02bc06380f70762489c3638019000e025c099888525c2019c03a88c680cf4b342c083a30b61018e003806f00ce018a037c00b24da001c00e82cd0036042425780b52711018e00a800b24da001c16684e3003a01bc08585910042166c10c849d00e206143d2862f010a4cf40f8806280e30b3427183570baa4cf49bd81610cfd01be00a800b24da001c16684e3003a421c9c4877b017e24dc0bd86410852088403786cd0d9e148c1a783010f4a16340278175035601c403ac50d077101c664e92e1117e0f9a037c007001649b49c4877b059a138c0bd8429044207c4317800b059a49b400a8007253e1274031cc9d126e02fc97080b30ffa22fc06a401580164d7400a801d00c60d640a04063802a001c00e935100c64d5c31640638c96413a00ac007293200749a8851f00160b3498f85810c564d5c074806303f616bc00a82e50e0e135424a81e280c7007400582cd05da03dc9a886230c5619fc0038581267a0b9c936931f01d24b3424e86130a3e22c43838c9d131e041c1dc9235134d001e00582cd000e0d9c8bf926f01f1001e003807500160074166806f0f8a496c03182e506160c3c1b7891300e202c40fc8d8b046a05cc72e846702be4e52058c063003a002c166807100ea01bc3e2925b05ca0c2c1af810b01ee001c05881f1228e)) (q (ReplayFast.packedGroup 6 0x3e8c013c81d0dda1e5c38b93f31f3e133477393fb1e52058ca344023804e00fc7a280391f3a435c6fd803b000a011c7cf80230dda1e5c8b284490925008e0028022808f435c2308499141a19dc0dc82e31ef5009e86b80391f3a009c4ba914f1f4500fe86b84dd00723e74023804d004e25d401f8fa30bae1ce48cf404d800a011c01881ad13f1011e01c8f9d008e3e8c974802702aa06ac026816702e63ca403f808d0302016481f80d3000a37ec02d803b103a26dc37686f306e61d040e0847d0fbe09d415382c31f29011e0d5804f008e05cc24d807f9da21b22023c039008e3e72027c0391f3a059c023ce6b087218ec8ba85591f4100fe01c8f9d004e25d42fb8fa280730f3400284dd0bba126c2dc8fa2806b17b42f58677037500b680f8dfa804f0fcc1fc8f9f008e37ea012cf7f2741008e9d0807d1cd603348a48f94801f135c0034005800a3e8c20c800f1e8a00147d1856d005a003c7a280051f4615b4013849b02aa008c73580bb1bf600d4061805b011600147d1800f1e8a195c3a686771f4e3e5413e809b0df21c043b682b306e643648c9817f08ba3e92011c025001e3d140118171000a3e8c013802fa29a126a013c00508323e8a012c00f1e8a00142b68fa2804700147d1800f1e8a008c2b681ce80471c246fd800f1e8a065c0178ee6800b008c002800f1e8a00fc2b481ce8047001401280a3000a003c7a2803f039a008c05280ab06e600948bc80271f3e1b248a582671f2a3dec1578038807f0094384800f007e3d12011c005004a028c012800522f237ec0678373004e3e7c226806122961b241308267004500fe0cb8ee7004a37ec017c123005d00160138f9f089a01840128473001e3d140aa816d02ca05c47558f2901b600fc6fd83f7019e048c7738197000a074c03f806d1f3a0e4c2658fa5009e3e6c1ee808d0f32432c39490cf287a04ec13a8fa709ca118c2358fa0809f05c401b86c92026131c4928f7b009e16ac8a5914680ff06342658fa480db0dcc6fd80cf0d92014488291af233a0984011cf951ef642747c84005804a003c7a2803f1bf6033c0b28f2902e2009c7cf844d00c2158c7d286c9031a00147ce8051220a467405080391f2a098437894e31f210016012800f1e8a0594794816d1d5600fc6fd85631f4a06342a681231dce065c01b802708e60fdc06d808d1f3e00140d0800f1e8a00940b886c9007e37ec067816d1d56059479480db02aa009c7cf844d00c237dc0368f911ef639040118f9a800b0e4c067844d00fe445c40386f704ea10cc00287af08c63e84246846b0c723e9a01fc7090049009e0128709004a003c7a28027005f20e4755402d80620752013cdfb0246077a012d2e91f3a00947738027015e02f40168dfb02463aac02a802f073e100418683ef098a16042bb402fa5d23e74016800f1e8a009c0ca8f2903323e6c0cd8127015e048405e8e6b019211cc7cf83f7086a3e841d0842b0be208f47c886070da900b697484171f39009e9748f9d024e0094773805d1cd603240078f45082e37ec0918eab00aa008c7cd8027039a074c01f815502de158c79486c91f4a037422784351c823e847c883a10c020a2c12d834304a1009e0078f4525d23e7409380251dce105c6fd81231d56008c02a80270ad243bc364810d22d216bc1329482804f049c0078f45004a3b9c9748f9d082e37ec0918eab00463e6c02e8e6b0192073c0aa816324263ca406e80271f4a113c21a8e411f423e44300828b04b604ca013c0c909923e7c2268e411f220a2c2db81b0804b1334735800f1e8a065c0a58127023e009c09080c91f3e01840d8800f1e8a065c8578eab007a384c794815b023e035c017801b005a02c47cd818b1c823e441a180248163065c08f8027051e02c424b414b9cd64ba47ce8127029605640aa8eab007a0324045800f1e8a105c6fd805b099a131c2658fa501f610d47d0816b00463e6c0c98281107905ae0aa8e6b1d5600f40078f45032e1294932846b02d6413c809416b9f3636ac0c9802482b3003c7a2819724fa07320a5c00f1e8a049c9748f9d1cd64de40a580990361052e02a802302d5049e9748f9d082e11cc0a58ee7024e13341fb4127824e055473592e91f3a105c6fd80351f2a05647bb8f7b21c243f4a1b415982b2049c9748f9d036a3e8404c83a100ae16b40e591b482b3052c7738e6b25d23e740078f4501ca440c02a84c7232e411c27e81b08297049c9748f9d082e37ec0078f4502463aac0b18f29031239ac0a58dfb00b63e54045840322a63e9c7bd934c8297104c735847307ee052c18683a10361052e2d685a91ef609cc5904127a5d23e7420b8dfb0826049c773812327da3aaa093c413001e3d140cb803103990486228844f1f4e13fc7d2400f801e042e6fd80bb882e3e74043841b1f4610fc049c7091cd5003e0d5806b295a1334007402b88663e8a007c06b0356063c07d800f1f4a061c0938eab295a0394065805b098e4e540158e6b0126013419880931f3e0b9c8239081228e098c2ab8f911f2a3e744ba80bb29c500ae0729395098e0df4173810b024200ac04c8fa1087216941ea8f9c8243411c2ff8557075e05f47ce400f859a003a05dd0cb22c9009604594451f4e026c1448748801f003c735806b0356063c7d28187024e3aaca5680cb029244e470984cd015e) (q (ReplayFast.packedGroup 6 0x37ec0268e6b2552000c75580d900163e8422a800507e2101c0088f9e806b1c74379871b0e7e029c13a80031d56009c7ce8041003e061c002806b00fa01ec4ba83f108c2008c24c854d0136070a011c6770cda008a013c01f030e000c755800500aa00d47738c4f0e361c7439f86f3004e09d405381bf06e610446fd809300f5009e00f80351dce000c75580d900760fc40058fa108aa061c04880050dbe032c013403580760fc402a800b1f42007c22a81870122000c7558005082237ec02d80370196027c794819d099a02847cf84df0732054c04a893102be05142a690cb07c616cc01a849b014717741e64095812a09d406084651f4e0a2414181751f350286208809f1e5206ac050800b1f4210446fd80cb00b6007c22a8187012250fa050c0ed033a02540018275018211947d3827d05120a0c7ca8f9b1f2219dc19d9251247e040a04fcdfb0196000c755805b00aa002c7d0801f08aa061c048800509ca09747ec872d0e4e02b439d8275037e026e1b980938546431c7ca403b81263ca404a809b033a00ec0058fa1003e000c755800500b600dc065807d0dda1e5c92b8275018211847ee8f9e8137000c75580051dce10446fd8037019601f43768717189d024e00f800b1f42000c75584e5213600ea02ac0031d5605540ae804fa3a639aa022c4391cd5007e7d284c90036007c0cf8fa500363f3a00fc01f1f4900fe06280cb03b639aa00fc4c91f3e002c7d08003003e3aaa00dc4130035007e2658fdd01363b9a00dc4191f3a002c0158fa08017002c00d81848017002c735804f1e8a011403f401b809e3d140c3800b1cd6000c755807f08be03140028405099a3b9c0d7854d0925002e0278f4500163e740018eab000a00fc7d180d3003e02f422484691f4a01540c3854f038205540ab9179013e3ca46fd801b103a024c0a6401f807e3e8c0278f4500163e740018eab003e13242658f9f1dce11341f9916501374144627401f809e3d1401f8fa301a6002c7ce80051f4a113c0c3854f00aa07040aa9179013e37ec00f881d0852024e37684df03b90156002800b1f3a1cfc378881d021500fe0278f45008a101401f914e809f013c7d1800b1f3a001404986ed103a01546fd409380163e743cb871727e63e7c264804b1f490156049800b00a9004609c87210f424592005c011001639aa04ccf7f00f902366fd808d1eee001432b86770cda3e547bd8fa7019a09f486182b10de902362d6840f0799022e8ac8f2880ff3e8c21f8f9d086a002c7d0404b80063aac00284cd0f5a3b9a01ecdfb000a3dec2f24011a3a602641d081cb235d002e20980031d560014008800b099213347d28ee703224ec438e86f32742075a008c0111f46117c02284bd1e8900460088027809637ea008c0c900fe3e7c22680031d5600f41d0800500fa1bb43cb83dd0022023477384cb1f4a009c7a2808b1e52056c40f402780063aac0ae854f004d022e1d08f9f00fe032400280031d5600f403e844d0dda1e5c1ee8011011a3b9c0ce84cb1f4a131c030808b0132384c04d846b0182155413a944b1f35026e7cf800500063aac01e80c900fa1bb4030808b1f4e026c7cd82892895026e8af85a3002d02360028e370e3a4fec09c8f29029e3e9203fc473082e0fda005c4c91f4a0fc4900903b09be002c7d184a90ba20f32005c0031d56001422784cd1dce11fc00540559f3a10fc7d1804f88be106425e404d80063aac06c815d007a00148a18c4e808b3e7c22f804d00aa37ec20d8fd1092a124c7d2804f1cd60114050835922f101560268f9f00063aac03580cb00aa1bb437987970e8201fc0aa815d1cd63e648e984f91f3a25d407d916480ff117c03f8419092501fe002854d0ac207040c38fa480ab032c0018eab006e01ac22f800500f601f41f88975092a0e8473286771ef501360d580031d56001479480db02ae06040268dfb006e032c02a873f0e7a1bc4394807d027601fc4ba405583563e7c0268dfb0196000c75580371e5206040ab845f000a07042a6849307e2103403e8f9d0dda1bc43cb871700aa4fec8b28ee7034a03ea026cf2908be000c20d8fd109263e942b3804d1cd601140bb809e80ab156422f80031d561cac86a80551f2a129414794aa80ab000c75580db03021cac09d84df0ab201547d3808d20763e7a046c181011a018422d840a80ab0014148829d1f2a01547cd407f89be40e202ac0d1223d013e2a6804f0ada3d12027c08b08b201840018eab000a061c062815d2282070413a873f0ab21c6c0ce93b11dcd01360018eab007a1534002818d02b615b472f8f44808f10d41e780511cd500fe827866d0b86135c2f64003801e000a01dc4111bf5009e06180052742009c3798fa50e821ef2016c189000a1c5c39387df217648ac13a835505e20c7c1b88f9a80473e9c13e8f948007000c20c8022804f00149d086f30e820742001cfa3004e00b40018f9d007610fc7218e6a807700140018f9d103a1bcc3a08f4501a6055421f8e6b02ce3ca40c081c10a9e071c7d240039e8a034c0118005082a10046fd8f9f007605540018ee709963e940c3854f03821d0471b4003804610047cf8415000637ea01dc02308023e7c20a8dfb00aa3d1408680e50389009e7d18023004e00e62098f9c804f00b400280268047001401c8f9d21ae37ec01f8f450046) (ReplayFast.packedGroup 6 0x2d340028c810552293403c82310eb620547c34005804e07c40178c81125a00c400c8015169a31d465585dd295232a461280050552329410680370b624b241d980290f721d6401a4037969a3204654800518ea004434f8073005e18ac09a849b006d009e0f88acf003232ac0188c7506962d3403980111902009c1d98a4d01fa01e4a668724804f00bc2e98ca52892329c35980110d3e01cc01785dd169a32a41548631004d00f60188c7480731ac4706403789022d346128ca5041a0aa49b681011b3500be6408ca3169a00c45268079000e010c6128011077e00dc30f903d00721d543d18ca707fe00f43108473194a083401790ad045d00de002803680870c5c6408b4d194600441df8a4d00f2010470c90df21ae04f2020c317059a00fe1fe916080731fc40088c2500723294352820d0b7618bc1eb9005193100e600c85d7195500162e98ca3007a329c30b8c7519520aa400287e51016363401c40058c7e001201ec64b0bae00f431285890c16090405f403d826a174c6518c7519520aa430d801100e61fb4a3b861b0d3a1a142ba90350d06329a01bcc75006e00ee00c8caa806f32a41548037007313646404037995218746528c25041a36344068757006b08bc03c8a4c805f52f49069308805b04b482e402b841a000a008cb73000e2fa400282cd062e0b9c0fc816119a200ac00882650bae178c04393690cee34ec05a8cfb14e20c3c03c84cd004b243c71140119a7e2fa40028007062e03e469c82cd05ce07c45b9807306e6009412b8011068e323c1b282c280230aa430d88410eaa1e2c11592970f11001661f801127660014003831b003f08540014011800e025c002c0051a7e001c2eb8d3b005a34e45f4801f002100b60028d3f004717740034005987e001c0028d390ba64ecc080800d8d62000a002cb7319a20aa461f8be900e61a7430d81e5191e00141a786cf0c5e47dc8fa865f1a7a08cc7c6400580e6334461f8b730552186c34e81e5191e195c00292c1058500165f4807319a230fc5b982a90c361a740f28c8f0b2a001c4ca8005058234f435993e915ee51c4167801105da34ec2c88147022634bc06a84211fa6176c99f400599a22dcc154800703e200142ed802317d207f40fc8cfb16e6265416f8a71071a01e40068d3c8057334400280070bae00960128d3e804f1854407402596e60aa40038005062e008e5388b73000e176c67d804904450016002801f000e03c418b8002800b001400f8007040a0c5c00380230bc2178c7634023800e437c5388cd11a762dcc67d80791c1a0aa469f85dd0046243c711866d072a015c16691608047133426280432095007e61f8da52766006c0014005803e001c61f8da52766001200fc995086100462ca85b300223b1c00340118022001a00dc6b1000d00466688011068e323c358904c80233344a548c3f0d3a29c430f862900e600440428c8e8023362c03982cf23de037c1a7800b1a7a1acc88a903503660a843478af6801747bc3238634800b0c6c001c01b00063e8c008801f27ee3d12001c00b1f42216c0018eab017637ec02d8011003e3d140058fa1012200142018fa708ae008c7d180cf099213347d28ee7009603640c8871b244a50f4047827504fa3e6c7c88f95070a0af412c81b4804702ec0088461011a1252008c011234a007c7a28023002237ec01289750ada009c73583f102aa527433b81510079009e2b68171229a5272012c0031d5600dc011815500163e847cf8399003e3d140028025015239ac8538165011500460088023003e3d1403f8e6b02e205941f883f70dca40fa008c07f1cd63e8c008802b019e009a015c00b1f423e7c7ee87a10dee01fc735801100063aac002939b004f02046fd4023804e008c7d14027803e3d142b6801f1e8a00440cb81ce8047002c7d084331f3a10d4027401180063aac77380d900163e847cf8453003e3d1400280271f46008c7ce84391cd6020c4ba80111f4a106401640239dce009c7d18f9f0056008c735402d8aca4e4a011c1d70186000c75580d900163e84229801f1e8a0244002840d0ada126c9c98fa50322008c36f402b9dce009c7d1801f1e8a474c0b8840d0ada00ba013c00b1f42007c7a28435086639ac7ce805123a646bc90a815502e23ca401380cf03ad009e0c480031d5603647cf801f1e8a002c7d080270e321c6c3948145027609d42728fa50336118c2388fa704fa0a0c7ca82591f21009e0c4847300063aac06c800b1f423e7c2298061003e3d14048800502723e940cd84171bf60fdc01b807d00da00b4376401f800a007c0c380271f4601fc069854f1cd600ac7ce91d302aa070439f8039004e3e8c0158f9d006a002c7d0839f008d00e601a802700fe39ac01c92a907ed00e637880271f46034c0018eab000a02ec9cd8dfa806b00e4015c00b1f4200ac013c01f030e002c7d080031d5600140138f9d008200d401d83f1083610146fd8f9f019601f437881448077009c7ce800b1f420114013803b1f3e00fc0418974807700d40058fa1003e11540c38091099a012c773871d00ba00ec056403f806a000c75580271f3a010400f818700163e84002803f028a1bc403e810a8077032c0ed4035814e000c75580271f3a01040058fa1000a00d477380bb1bf613347cf8975013100d60138f9d00063aac00f8c4f006a)))) (q (q (ReplayFast.packedGroup 6 0xaa40218d6f039202cc0fe8e191aea44dc71289731ab1012600380011d8d00de0008007059e44fc01b801b209a0fb476340438552301a01bc3e106e6074c01b800700861ac42ed83d10091010e02180068093001c03882cf0226038417486b10bb65084033801680871ac49de40378ba6001a00ac0110032010c00a8b8706e6000400980070d62174c2ed8025170a00f41df8045000a1adc1a38036808b001c2ed85d30d62000416793bd07a200fc01a948f1c3206ac07f4043802a2e1c0008013000e01c400285d30d6e0d1c2ed8b85006e00f200ac8b50002001c2d9801516720c5c763804f232d005600a8005000e010c167800109b200f424d80110cb20eec593947123464dc2021c015000a00642d98373280e2a6c1a5804316fa01141a7837b0f161ed49438010808b4b0416780010da21b3c1a0868923ee0122021c015000a4b0416785b30002010c1a786d10d9e0cfc1a08689067a13cc94d404395360d2c1b9940703aa0dec3c786e70002004c00384d9200a01143178e96802b0bc42d98373000e0c7c095801516fa010ca038105026213642a0860f12e5010e1788373035100561a382c90d6e1a940008013000e01cc008849f1d1a2e142f080f5002900fe271817b0b8604bc366402b8b92085a000c0070d620002011c35100d1003e08a8a588003001c2f183d1000e175c0008137285e0402000c0070bc617741e6800108e6013400782cd061e13341ca400f800e177402e8913004a003c33780230d9a4ef4826806f0986014c8a340258256193c9de400f800e017400084731226003c2f185dd079a01340128395099200ac01683f9016e019a016c03f1e7100ae1e6801924d25082012c475072a13244af81b8804719bc367828f017d000600080070cda1b342b085dd0bae178c02e8025004600b48ba80be804b0b3426184cb0439008e0038001234a017433686cd0d9e069c86c85610bae132433b804d0202132c011802b1e0650840128335000e1774026805d077a050a012d40f00f237947068dcb1c360524012818304fa034422d943501121b82015c007234a19b436685e30bae132433b85dd009a0064021807500562a1a021c47b007f000c1138e188047001c000866d0d9a158429185dd009a008c51f8a3d00e628e42a08553077e4ce451d4023800e19b436684cb0bae04048d2805d0d9e069c86c856109921774026802328420efc59a8c4300f20092011cc3118a606f419a4001800e178c0268023007e13240218000807f008c00385e3009a466401f82cd000206e4021d0d7072900fe00391990046178c026803f059e06e41e88394807f001c02e85e30bae1b3433781010da2522423a81a3010e3f2478080031c3e3d941138125003100b6167803e8047001c2f180a2803b28f443585dd0bc2174c5418a7f00321a94106803114b60aa411587550ea61ed43b78787109e4cbc0028a81059e160c311869909560d4c0088a2914f1002e003800b00860162005c007006228940058a37003a005a005c02314da00b4524801703fe002a016ca5700320aa40118a6d068e46340598a6a8047289401880170046016400c8a570552185400385d314d618c432f880d0fe64cbc51b801d83fe52a200cc00709ae284c00e80130032014450a401d800e007428a8a0e803b00b402d851f09b6006450a9203143215d430b8061007a007400c8a15077a1b5a02dca1300c2144402d85d7142d018601686b50d6628441e28a1880bb178c018405b8032285400e8f1d09b200f2016c00700c200f40188a0b00ba043c50789ef00b6006450a83bf003a473450c94510c862844366849f0a4600b2030c5e300bb006450a8013001e284c028c325141d007600384d90d861b0400c8a15007a00c4505834b068e28145048007141e0efc00e87a30fae0f84960805100b7135c5094051877e1b0c23f9101064a0ffc29180130bca46640718446803b1f9411681f70b3d00660ec84d714260764507807300a2178401e805b13de006430e83bb003a0b5200cc34b0031016e0288a1303b2178401e84870ba6285c507807300b6286443086310af2204c49387dd083e154c29193872616284202dc0510c3a07642f0803d00e6283c2c1862307764b24508872f00c61ee2028c1d90bba004a00cc1611415004e0078b8900322e6402d8b6500a22a840db8a1b03aa004c5bc80fd0d623a62009c0f700b62d940288aa100ba01640078b8916f2144c3be83bb0025014650d805d00b2003c5c48b7900b62d94028938d07761f5c3da872f03522e0202ec01909b22e6202dc01902c22e6202ac5e10061014600c8b9902c200645cc8317210e2d9400c8b99062e0b340078b891182136402c8a1b037a00d4173804f80ca16042704035a1ae17a4a478445066a00d41ca404d8bc6010a025c07301e5012616e9018803b1a7c00e404780ae121201ec017002b2c840038047007a52a459988ad0bba016400a8b6700622d6402480770c56517c28a861d098220bc5a340498d3e2d9a023c0311532003c5ac81d50046011602c8b6b036e0d2c28980770936120c30e8d9702521ff402240238046005a022c80b02d1010e2ee8016807b07fc590403b894637c201bc073018e004201ac56d020d00be08e8a0480532c946d78b22804f08540154005800e136401d80050bba00ba002c03d1952) (ReplayFast.packedGroup 5 0x11401a81bd01cd006e2438b49168a16743eb8442802b0004009861b0d6e4a741a3832516b5004600385db010d002e00380011d8e001c0068101000a000401385e1004a00441e8949d00e606a400585ad0b524bb474883fd079e413417382ef0d920e847fd80f702e6148c00a802104520a84705862f003600f400f801d073a387a00ec48300b1006e1e8801b08fe007c01d82251c3d006e00986590cc5005603982c51ef600f432c80150aa5002e013800d0022001c2f081a9000252741e880250202001495f82c500360e5401e800b03c63dec274832f0b4a007417193cb09a636d4a36841f0a4606ac188850723a1006e1d5802b2402006c3119449059e182200dc001099217240754011804e0004003800d0202178400883d1000a009400d802903fe07541718db5023a002c16285ad293a02742dc8395005a39bc9008fde80533dec16292bf27da0bba00dc3d1059e07540098019007a501c2438db505c600cc95f94490e6603a4433949d0672365c79b4011804e000400882c5001a009400385e1020200140158973003a0bac86b8f7b003500762d2869906a6130c89f92ff0da1006e03981d50026006401e94071b6a121c07b855b002b1f5c3da8028802307fc173400d800e0c5c00e8007062e0b340008ec70bb6005c006804102f606e4a4e8394801b437c86b91e4800b00040038005002a00340b08ce114b62d7c76385db002e01e418b80110082465c1df90df1c3100360038161000e006c08080050019006e00386b1000a0054070801b000e025c5af8c2f0002009400185db002e01e401b813f21ae3dec6e58111023622ca01bc005000e025c5af80e1002a176c00b8079003630bc001802519c2253c86f8dcb05ea385c00883bf1c32454c02b923b116e03bc38a401b800e025c00d8031822e142c826402780aa001a006cb5f185e338c106800c802b001c2e98037000e1ac400280070bc200c45af8c2f004e338a002c00106e600fc0028007002a00de18b801da32e001c18b85d3059a07ec2d28137017100560248007009604041b980370256001400a8001232a1ac47bd81f103fe007402180391dea04947a9404b800e174c002c0070d620012024c37302f100fe161811b22e5001601b8005002a0dcc0008007009203842ed8017007e465c0958117027e03dc86b8f7b02220b1408d80b31df60d44025403f800e437c00a804901c2176c00b807906e6000402682cd008200fc70c8395039210941548e0c809b001c02485db21be0054070801700f200dc1b980010256013401c8111058a046c08c8db503f207f4367823b05c6196a026c01103e2001c2ed80170002)) (q (ReplayFast.packedGroup 3 0x17c0e583cd24be0fac441400380260034003800b012e00c400180110ba6176c00b800103aa00146f28225044e3cf47a984251d7e454c19940058012001c00585d30bb6005c04b80050002050448c82fb001d002600680070016004404b80250026174c2ed801700f2372c01880030b66001400080151c3e121c23c84890012385c08d8f7b02f236d46f280b705c6014c0de81412732138c4b08848802b002c003817b0bb6000424c4013800e002c2e985db002e003404b8025000a00040098019090e01cc084801d002a2d3c5b0834700462cea00ac0010026005400d401d8032001c2e985db002e025c00082cf277a) (q (ReplayFast.packedGroup 1 0x1c358800d0002001c00580970ba6176c00b80110062004c0048003005e14b4162847b008e3dea001c0070016025c00685db000606a42e980010166) (ReplayFast.packedGroup 0 0x709ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33522 : (runProg 6 (evenMask 217) (s33522,get4 s33522 0) p33522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h22 h28 h38 h52 h64 h72 h76 h84 h90 h94 h106 h107 h108 h116 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,Z7798,(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R Z4747 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1846 108),(R Z5292 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2755,Z6813,Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4064,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4885 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u38 Z2042 38),Z5525,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4314,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1372,Z5029,Z1372,Z1372⟩,⟨(R Z2346 u125 125),(R Z5668 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4495,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5169 u84 84),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z5858,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3598,(R Z7523 u28 28),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z4770 u22 22) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1879 38),(R Z5421 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2800 126),(R Z6845 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4116,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1182,(R Z4918 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z5564,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),Z7076,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,Z4364,Z547,Z547⟩,⟨Z1449,(R (R Z5061 u22 22) u84 84),Z1449,Z1449⟩,⟨(R (R Z2396 u102 102) u106 106),Z5695,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3430,(R Z7297 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R Z4578 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5212 u22 22) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2587 116),Z6611,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R Z4808 u76 76),Z1053,Z1053⟩,⟨(R u38 Z1945 38),(R Z5467 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2852,Z6893,Z2852,Z2852⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4180 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1232 u72 72),Z4959,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2162 u44 44),Z5590,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3192 62),Z7153,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z629,Z4414,Z629,Z629⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5099 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5772 u106 106),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨Z780,Z4662,Z780,Z780⟩,⟨(R u38 Z1729 38),(R Z5232 u22 22),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2643 116),Z6747,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7668,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R Z4835 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z5496,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2902 u64 64),Z6934,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4222 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1317 90),Z4986,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2302,Z5632,Z2302,Z2302⟩,⟨Z3326,Z7202,Z3326,Z3326⟩⟩,⟨⟨Z676,Z4460,Z676,Z676⟩,⟨(R u127 Z1588 127),(R Z5121 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2485 108),Z5825,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,(R Z7446 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),(R Z5254 u22 22),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2706 116),Z6780,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3764,(R Z7734 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z7809,(R u1 Z12 1)⟩,⟨Z922,(R (R Z4754 u76 76) u84 84),Z922,Z922⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5296 u22 22),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2766 u125 125),Z6821,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z194,(R Z4082 u106 106),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z4890 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z5529,Z2048,Z2048⟩,⟨(R u57 Z2944 57),Z7046,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4330 u106 106),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1379,Z5038,Z1379,Z1379⟩,⟨(R u62 Z2354 62),Z5681,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7266,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4504,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5175 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z5869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R Z4776 u22 22) u76 76),Z982,Z982⟩,⟨(R Z1919 u102 102),Z5427,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2813 126),Z6857,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4138 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,(R Z4924 u22 22),Z1200,Z1200⟩,⟨(R Z2105 u43 43),Z5569,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7090,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4390,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1461,(R (R Z5068 u22 22) u84 84),Z1461,Z1461⟩,⟨(R Z2423 u43 43),Z5702,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z754,Z4622,Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5217 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),Z6726,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3672,Z7598,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,(R Z4814 u76 76),Z1064,Z1064⟩,⟨Z1977,(R Z5471 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2860 127),Z6904,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4195 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z4964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5594,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7175,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z644,(R Z4432 u106 106),Z644,Z644⟩,⟨(R u62 Z1510 62),(R (R Z5105 u84 84) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5777 u106 106),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩,⟨⟨Z794,Z4675,Z794,Z794⟩,⟨Z1741,(R Z5239 u22 22),Z1741,Z1741⟩,⟨Z2651,Z6753,Z2651,Z2651⟩,⟨Z3741,(R Z7692 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R Z4843 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5501,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2907,Z6941,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),(R Z4232 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4992 u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2318,Z5636,Z2318,Z2318⟩,⟨Z3337,Z7219,Z3337,Z3337⟩⟩,⟨⟨Z685,(R Z4474 u106 106),Z685,Z685⟩,⟨(R u127 Z1594 127),(R Z5130 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2493 108),Z5835,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3546,(R Z7452 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),Z4716,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),(R (R Z5270 u22 22) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6785,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3780,(R Z7743 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7826,(R u1 Z16 1)⟩,⟨Z938,(R (R Z4760 u76 76) u84 84),Z938,Z938⟩,⟨Z1857,(R Z5303 u22 22),Z1857,Z1857⟩,⟨(R Z2771 u125 125),Z6832,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4899 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,(R Z5545 u106 106),Z2064,Z2064⟩,⟨(R u57 Z2948 57),Z7059,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z499,Z4346,Z499,Z499⟩,⟨(R Z1392 u123 123),Z5044,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5685,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3413,Z7273,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4562 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5180 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6309 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,(R Z7568 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4781 u22 22) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1923,Z5437,Z1923,Z1923⟩,⟨Z2826,Z6864,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R Z4158 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u22 22),(R Z4931 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2126 121),Z5574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7102,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨Z1471,(R Z5088 u84 84),Z1471,Z1471⟩,⟨(R u127 Z2430 127),(R Z5762 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3452,Z7365,Z3452,Z3452⟩⟩,⟨⟨Z765,Z4638,Z765,Z765⟩,⟨Z1706,(R Z5222 u22 22),Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z6735,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3706,Z7613,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1073,(R Z4822 u76 76),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2868 127),Z6910,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4202 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4973,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2228 107),(R Z5610 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7183,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,Z4445,Z650,Z650⟩,⟨Z1554,(R Z5110 u84 84),Z1554,Z1554⟩,⟨Z2469,(R Z5783 u106 106),Z2469,Z2469⟩,⟨Z3505,Z7427,Z3505,Z3505⟩⟩,⟨⟨(R Z808 u72 72),Z4680,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1761 u102 102),(R Z5243 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2693 116),Z6757,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3756,Z7705,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z157,(R Z4031 u76 76),Z157,Z157⟩,⟨(R Z1127 u94 94),(R (R Z4861 u76 76) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5509,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2916 116),(R Z6993 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4237 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z4998,Z1341,Z1341⟩,⟨Z2323,Z5641,Z2323,Z2323⟩,⟨Z3353,Z7231,Z3353,Z3353⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨Z1600,(R Z5135 u84 84),Z1600,Z1600⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3574,Z7465,Z3574,Z3574⟩⟩,⟨⟨Z864,(R (R Z4734 u22 22) u76 76),Z864,Z864⟩,⟨Z1818,(R (R Z5274 u22 22) u106 106),Z1818,Z1818⟩,⟨Z2719,(R Z6796 u28 28),Z2719,Z2719⟩,⟨Z3786,(R Z7753 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4764 u76 76) u84 84),Z958,Z958⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5308 u22 22),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6840 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4108,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4909 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u72 72),Z5559,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7072 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z531,Z4356,Z531,Z531⟩,⟨Z1427,Z5054,Z1427,Z1427⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5690,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R Z4570 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5190 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),(R Z6411 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3644,Z7587,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u22 22),(R (R Z4803 u76 76) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1931 38),Z5448,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2832,Z6884,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R Z4935 u22 22),Z1217,Z1217⟩,⟨(R Z2157 u44 44),Z5581,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3181 62),(R Z7132 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,Z4403,Z620,Z620⟩,⟨Z1485,(R Z5095 u84 84),Z1485,Z1485⟩,⟨(R u107 Z2434 107),(R Z5768 u106 106),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,Z7398,Z3458,Z3458⟩⟩,⟨⟨Z775,Z4652,Z775,Z775⟩,⟨Z1720,(R Z5228 u22 22),Z1720,Z1720⟩,⟨Z2633,Z6740,Z2633,Z2633⟩,⟨Z3712,(R Z7633 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3982 u22 22) u76 76),Z88,Z88⟩,⟨Z1105,(R (R Z4828 u76 76) u106 106),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5491,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z6919,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4208 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z4979,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5614 u106 106),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4450,Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z5115 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5820,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3512,Z7438,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5250 u22 22),Z1765,Z1765⟩,⟨(R u116 Z2698 116),Z6766,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3760,Z7713,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,(R Z4044 u76 76),Z161,Z161⟩,⟨(R u7 Z1135 7),(R Z4876 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z5518,Z2035,Z2035⟩,⟨(R Z2928 u128 128),Z7009,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z444,(R Z4242 u22 22),Z444,Z444⟩,⟨(R Z1363 u28 28),(R Z5015 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z5664 u106 106),Z2336,Z2336⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),Z4490,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5154 u84 84) u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z5850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨(R u90 Z895 90),(R Z4739 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,(R Z5287 u22 22),Z1831,Z1831⟩,⟨Z2743,Z6805,Z2743,Z2743⟩,⟨Z3803,Z7769,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7800,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4748 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),(R Z5293 u22 22),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4066,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1145 7),(R Z4886 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z2044 38),Z5526,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u57 Z2941 57),Z7042,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4316,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1373,Z5030,Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R Z5669 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,(R Z7256 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4498,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5170 u84 84),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z5860,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3599,(R Z7524 u28 28),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4771 u22 22) u76 76),Z971,Z971⟩,⟨Z1897,Z5423,Z1897,Z1897⟩,⟨(R u126 Z2803 126),(R Z6847 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4124 u22 22) u84 84),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1187,(R Z4919 u84 84),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z5566,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4374,Z548,Z548⟩,⟨Z1450,(R (R (R Z5063 u22 22) u84 84) u106 106),Z1450,Z1450⟩,⟨Z2401,Z5696,Z2401,Z2401⟩,⟨Z3437,Z7298,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),(R Z4580 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5214 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z6716,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7592 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3895 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R Z4809 u76 76),Z1054,Z1054⟩,⟨(R u38 Z1948 38),(R Z5468 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2853 127),Z6895,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u72 72) u84 84),Z4960,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5591,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3193 62),Z7155,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z631,Z4416,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5100 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2440 107),(R Z5774 u106 106),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩,⟨⟨Z783,Z4666,Z783,Z783⟩,⟨(R u38 Z1730 38),(R Z5233 u22 22),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u116 Z2645 116),Z6748,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3737,(R Z7689 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z4836 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5497,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6937,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4224 u22 22),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1322 90),Z4987,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2306,Z5633,Z2306,Z2306⟩,⟨Z3327,(R Z7205 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z679,Z4462,Z679,Z679⟩,⟨(R u127 Z1589 127),(R Z5122 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2487 108),Z5826,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3524,(R Z7447 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),Z4710,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),(R Z5255 u22 22),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2709 116),Z6782,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3775,(R Z7736 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z7818,(R u1 Z13 1)⟩,⟨Z924,(R (R Z4755 u76 76) u84 84),Z924,Z924⟩,⟨(R u108 Z1853 108),(R Z5299 u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2767 u125 125),Z6822,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4891 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,Z5530,Z2050,Z2050⟩,⟨(R u57 Z2945 57),Z7050,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4332 u106 106),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1389 u123 123),Z5039,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5682,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3388,Z7267,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4506,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5176 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5957,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7547,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4777 u22 22) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1920 u102 102),Z5429,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2816 126),Z6858,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4142 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1201,(R Z4925 u22 22),Z1201,Z1201⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5570,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7097 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4394,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1464,(R (R Z5069 u22 22) u84 84),Z1464,Z1464⟩,⟨(R (R Z2426 u43 43) u63 63),Z5703,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3445,Z7327,Z3445,Z3445⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5218 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),Z6731,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3675,Z7605,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3935 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,(R (R Z4816 u76 76) u106 106),Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z5481,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),Z6905,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4196 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),Z4967,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5595,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u127 Z3257 127),Z7179,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z646,Z4438,Z646,Z646⟩,⟨(R u62 Z1516 62),(R Z5107 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5779 u106 106),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3500,Z7418,Z3500,Z3500⟩⟩,⟨⟨Z800,Z4677,Z800,Z800⟩,⟨Z1754,(R Z5240 u22 22),Z1754,Z1754⟩,⟨Z2652,(R Z6754 u28 28),Z2652,Z2652⟩,⟨Z3750,(R Z7694 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u76 76),Z141,Z141⟩,⟨(R Z1123 u94 94),(R Z4844 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5503,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,(R Z6961 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R Z4233 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4995,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2319,Z5638,Z2319,Z2319⟩,⟨Z3339,Z7220,Z3339,Z3339⟩⟩,⟨⟨Z687,(R Z4475 u106 106),Z687,Z687⟩,⟨(R u127 Z1595 127),(R Z5131 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2495,Z5838,Z2495,Z2495⟩,⟨Z3547,Z7454,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),Z4722,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),(R (R Z5271 u22 22) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6786,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3782,(R Z7747 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,Z7834,(R u1 Z17 1)⟩,⟨Z940,(R (R Z4761 u76 76) u84 84),Z940,Z940⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5304 u22 22),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2772,Z6833,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4901 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5547 u106 106),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,Z4348,Z514,Z514⟩,⟨(R Z1393 u123 123),Z5045,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u62 Z2364 62),Z5687,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4563 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5181 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z6311 u28 28),Z2556,Z2556⟩,⟨Z3619,Z7573,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4782 u22 22) u76 76),Z1023,Z1023⟩,⟨(R u38 Z1925 38),Z5439,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2828,Z6866,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u22 22),(R Z4932 u22 22),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u121 Z2128 121),Z5575,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7104,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨Z1472,(R Z5090 u84 84),Z1472,Z1472⟩,⟨Z2431,(R Z5764 u106 106),Z2431,Z2431⟩,⟨Z3454,Z7370,Z3454,Z3454⟩⟩,⟨⟨Z770,Z4642,Z770,Z770⟩,⟨Z1712,(R Z5223 u22 22),Z1712,Z1712⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,⟨Z3707,Z7615,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R Z4823 u76 76),Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z5488,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2869 127),Z6911,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4203 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4975,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5611 u106 106),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7189,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z651,Z4446,Z651,Z651⟩,⟨Z1559,(R Z5111 u84 84),Z1559,Z1559⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5784 u106 106),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3508,(R Z7434 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4682,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R Z1762 u106 106),(R Z5244 u22 22),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2694 116),Z6759,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3757,Z7706,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z158,(R Z4034 u76 76),Z158,Z158⟩,⟨(R Z1128 u94 94),(R (R Z4862 u76 76) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R Z5511 u106 106),Z2030,Z2030⟩,⟨(R u116 Z2917 116),(R Z6995 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4238 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z4999,Z1355,Z1355⟩,⟨Z2325,Z5645,Z2325,Z2325⟩,⟨Z3355,Z7237,Z3355,Z3355⟩⟩,⟨⟨Z696,Z4486,Z696,Z696⟩,⟨Z1606,(R (R Z5150 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z7469,Z3575,Z3575⟩⟩,⟨⟨Z868,(R Z4736 u76 76),Z868,Z868⟩,⟨Z1819,(R (R Z5275 u22 22) u106 106),Z1819,Z1819⟩,⟨Z2735,Z6798,Z2735,Z2735⟩,⟨Z3787,(R Z7754 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z4765 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1862 108),(R Z5310 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2783 62),(R Z6841 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z268 u22 22),Z4110,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1174 71),(R Z4914 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5560,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7073,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4358,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u90 Z1433 90),(R (R Z5058 u22 22) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2377 126),Z5691,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7286,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z4571 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z5208 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2584 u52 52),Z6431,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3645,(R Z7588 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R Z4805 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1935 38),Z5450,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2848,Z6886,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z4952,Z1223,Z1223⟩,⟨(R Z2159 u44 44),Z5582,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3182 62),Z7145,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z621,Z4408,Z621,Z621⟩,⟨Z1487,(R Z5096 u84 84),Z1487,Z1487⟩,⟨(R u127 Z2435 127),(R Z5769 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3469,Z7400,Z3469,Z3469⟩⟩,⟨⟨Z776,Z4654,Z776,Z776⟩,⟨(R u38 Z1723 38),(R Z5229 u22 22),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2635 u52 52),Z6741,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,Z7636,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3984 u22 22) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z4831 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z5492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2894,Z6920,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4213 u22 22) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4981 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2285 108),(R Z5615 u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R u127 Z1583 127),(R (R Z5117 u84 84) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5821,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3515,Z7439,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),Z4695,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R Z5251 u22 22),Z1768,Z1768⟩,⟨(R u116 Z2700 116),Z6770,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3761,Z7715,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,(R Z4050 u84 84),Z162,Z162⟩,⟨(R u7 Z1137 7),(R Z4877 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,Z5519,Z2036,Z2036⟩,⟨(R u57 Z2937 57),Z7017,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z447,(R Z4244 u22 22),Z447,Z447⟩,⟨(R Z1364 u28 28),(R Z5017 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R Z5665 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7248 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z703 u94 94),Z4491,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5155 u84 84) u106 106),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),Z5854,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,(R Z7512 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4741 u76 76) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5288 u22 22),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2744,(R Z6808 u28 28),Z2744,Z2744⟩,⟨Z3805,Z7773,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7802,(R u1 Z6 1)⟩,⟨Z917,(R (R (R Z4751 u22 22) u76 76) u84 84),Z917,Z917⟩,⟨(R u108 Z1849 108),(R Z5294 u22 22),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2758,Z6818,Z2758,Z2758⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4068,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1146 7),(R Z4887 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u38 Z2046 38),Z5527,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z465 u26 26),Z4318,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨Z2348,(R Z5670 u106 106),Z2348,Z2348⟩,⟨Z3384,Z7258,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4500,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5172 u84 84),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7526 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z4772 u22 22) u76 76),Z973,Z973⟩,⟨Z1908,Z5424,Z1908,Z1908⟩,⟨(R u126 Z2807 126),Z6849,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1189,(R Z4922 u22 22),Z1189,Z1189⟩,⟨(R u57 Z2100 57),Z5567,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z7079,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,Z4376,Z551,Z551⟩,⟨Z1453,(R (R Z5065 u22 22) u84 84),Z1453,Z1453⟩,⟨Z2403,Z5698,Z2403,Z2403⟩,⟨Z3439,Z7300,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),(R Z4582 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5215 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z6723,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3903 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,(R Z4810 u76 76),Z1056,Z1056⟩,⟨(R u38 Z1949 38),(R Z5469 u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z2856 127),Z6901,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4184 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u72 72) u84 84),Z4962,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5592,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7173,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z632,Z4422,Z632,Z632⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5102 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),(R Z5775 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3489,(R Z7413 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z787,Z4668,Z787,Z787⟩,⟨(R u38 Z1731 38),(R Z5235 u22 22),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u116 Z2646 116),Z6749,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3738,(R Z7690 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4010 u76 76) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z4839 u76 76) u106 106),Z1115,Z1115⟩,⟨(R u71 Z2013 71),Z5499,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6939,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4228 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),Z4988,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2310,Z5634,Z2310,Z2310⟩,⟨Z3328,Z7208,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨Z1590,(R Z5124 u84 84),Z1590,Z1590⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,⟨Z3525,(R Z7448 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),Z4712,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),(R Z5256 u22 22),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2713 116),(R Z6783 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3776,(R Z7741 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z7820,(R u1 Z14 1)⟩,⟨Z926,(R (R Z4756 u76 76) u84 84),Z926,Z926⟩,⟨(R u108 Z1855 108),(R Z5300 u22 22),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2769 u125 125),(R Z6829 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4892 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5543 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2946 57),Z7055,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4338,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1390 u123 123),Z5040,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u62 Z2358 62),Z5683,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z7269,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4558 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5178 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5959,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7549,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4778 u22 22) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1921 u102 102),(R Z5433 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2821 u102 102),Z6860,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,(R (R Z4927 u22 22) u106 106),Z1202,Z1202⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5572,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7099,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4396,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1469,(R (R Z5070 u22 22) u84 84),Z1469,Z1469⟩,⟨(R (R Z2427 u43 43) u63 63),Z5705,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩,⟨⟨Z762,Z4630,Z762,Z762⟩,⟨(R u65 Z1703 65),(R Z5219 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z6733,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3677,Z7607,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z4819 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5482,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2865 127),(R Z6907 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4200 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4969 u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5596,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7181,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,Z4442,Z647,Z647⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5108 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2454,(R Z5780 u106 106),Z2454,Z2454⟩,⟨Z3501,Z7420,Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4678,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5241 u22 22),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2655,Z6755,Z2655,Z2655⟩,⟨Z3752,(R Z7696 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z155,(R Z4026 u76 76),Z155,Z155⟩,⟨(R Z1124 u94 94),(R Z4845 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5504,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2910 116),Z6984,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4234 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4996,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2320,Z5639,Z2320,Z2320⟩,⟨Z3351,Z7222,Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z4476 u106 106),Z689,Z689⟩,⟨(R u127 Z1597 127),(R Z5132 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 Z2498 108),Z5839,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3550,Z7461,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z4724,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R (R Z5272 u22 22) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6788,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3783,(R Z7749 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4762 u76 76) u84 84),Z941,Z941⟩,⟨(R u108 Z1859 108),(R Z5305 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2774 62),Z6834,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4102,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4904 u22 22) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5548 u106 106),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u121 Z2962 121),Z7069,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4350,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u90 Z1421 90),Z5051,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5688,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3417,Z7278,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R Z4564 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),(R Z5185 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6323,Z2560,Z2560⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z4800 u76 76),Z1038,Z1038⟩,⟨(R u38 Z1928 38),Z5441,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2829,Z6868,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z327 71),(R Z4164 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R Z4933 u22 22),Z1210,Z1210⟩,⟨Z2141,Z5578,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7120,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,Z4400,Z615,Z615⟩,⟨Z1473,(R (R Z5092 u84 84) u106 106),Z1473,Z1473⟩,⟨(R u107 Z2432 107),(R Z5765 u106 106),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3455,Z7372,Z3455,Z3455⟩⟩,⟨⟨Z771,Z4644,Z771,Z771⟩,⟨(R u38 Z1713 38),(R (R Z5225 u22 22) u106 106),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2629,(R Z6738 u28 28),Z2629,Z2629⟩,⟨Z3708,Z7618,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z4824 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,Z6912,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),(R Z4204 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z4976,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5612 u106 106),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7191,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z652,Z4447,Z652,Z652⟩,⟨Z1564,(R Z5112 u84 84),Z1564,Z1564⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5786 u106 106),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3509,Z7436,Z3509,Z3509⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4684,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5245 u22 22),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2695 116),Z6761,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3758,Z7707,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,(R Z4038 u76 76),Z159,Z159⟩,⟨Z1129,(R (R Z4864 u76 76) u106 106),Z1129,Z1129⟩,⟨(R u38 Z2031 38),Z5514,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2920,(R Z6996 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z436,(R Z4239 u22 22),Z436,Z436⟩,⟨Z1358,(R Z5013 u106 106),Z1358,Z1358⟩,⟨Z2332,Z5648,Z2332,Z2332⟩,⟨Z3357,(R Z7238 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z699 u94 94),Z4488,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R (R Z5151 u84 84) u106 106),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z5847,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7474,Z3579,Z3579⟩⟩,⟨⟨Z880,(R Z4737 u76 76),Z880,Z880⟩,⟨Z1822,(R Z5285 u22 22),Z1822,Z1822⟩,⟨Z2740,Z6799,Z2740,Z2740⟩,⟨Z3789,(R Z7760 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z4766 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5418,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6842 u28 28),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4112,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1175 71),(R Z4915 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5562,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7074,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4360,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5059 u22 22) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z5693,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z7294,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4574 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5209 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,(R Z6495 u28 28),Z2585,Z2585⟩,⟨Z3647,(R Z7589 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z4806 u76 76),Z1049,Z1049⟩,⟨(R u38 Z1936 38),Z5451,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2850 u63 63),Z6889,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4174 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z4953,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2160 u44 44),Z5584,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3183 62),Z7147,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z626,Z4410,Z626,Z626⟩,⟨Z1490,(R Z5097 u84 84),Z1490,Z1490⟩,⟨(R u127 Z2437 127),(R Z5770 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3470,(R Z7401 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z777,Z4655,Z777,Z777⟩,⟨(R u38 Z1724 38),(R Z5230 u22 22),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2640 116),Z6743,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3715,(R Z7647 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z4832 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5494,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6923,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4214 u22 22) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z4984,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5626,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4454,Z663,Z663⟩,⟨Z1585,(R Z5119 u84 84),Z1585,Z1585⟩,⟨(R u108 Z2481 108),Z5823,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,(R Z7444 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),Z4698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R Z5252 u22 22),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2703 116),Z6772,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3762,Z7717,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4056 u22 22),Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z4883 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R Z5522 u106 106),Z2038,Z2038⟩,⟨(R u57 Z2938 57),Z7037,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z453,(R Z4246 u22 22),Z453,Z453⟩,⟨(R Z1365 u28 28),(R Z5018 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R Z5666 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,(R Z7249 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z704 u94 94),Z4492,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5165 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2524 57),Z5855,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z7515,Z3595,Z3595⟩⟩,⟨⟨(R u90 Z907 90),(R Z4744 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5289 u22 22),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2748,Z6810,Z2748,Z2748⟩,⟨Z3806,Z7777,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7803,(R u1 Z7 1)⟩,⟨Z919,(R (R Z4753 u76 76) u84 84),Z919,Z919⟩,⟨Z1851,(R Z5295 u22 22),Z1851,Z1851⟩,⟨Z2761,(R Z6819 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4074,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z4889 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,Z5528,Z2047,Z2047⟩,⟨(R u57 Z2943 57),Z7045,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4322,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1378,Z5036,Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z5680,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7265,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4502,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5173 u84 84),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7539,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R (R Z4774 u22 22) u76 76) u106 106),Z976,Z976⟩,⟨Z1914,Z5425,Z1914,Z1914⟩,⟨(R u126 Z2809 126),Z6856,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4136 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R Z4923 u22 22),Z1191,Z1191⟩,⟨(R u57 Z2102 57),Z5568,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z7088,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4382 u106 106),Z557,Z557⟩,⟨Z1455,(R (R Z5066 u22 22) u84 84),Z1455,Z1455⟩,⟨Z2405,Z5699,Z2405,Z2405⟩,⟨Z3441,Z7302,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4584 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5216 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2592,Z6724,Z2592,Z2592⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,(R Z4813 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1950 38),(R Z5470 u106 106),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2859 127),Z6902,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4194 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z4963,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5593,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3207 126),Z7174,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R Z4430 u106 106),Z635,Z635⟩,⟨(R u62 Z1504 62),(R Z5103 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 Z2443 127),(R Z5776 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3491,Z7415,Z3491,Z3491⟩⟩,⟨⟨Z788,Z4674,Z788,Z788⟩,⟨Z1732,(R (R Z5237 u22 22) u106 106),Z1732,Z1732⟩,⟨(R u116 Z2649 116),Z6751,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3739,(R Z7691 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z4842 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5500,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2905 116),Z6940,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4230 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4989,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2316,Z5635,Z2316,Z2316⟩,⟨Z3335,(R Z7217 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z683,(R Z4473 u106 106),Z683,Z683⟩,⟨(R u127 Z1592 127),(R (R Z5128 u84 84) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 Z2491 108),Z5833,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3545,(R Z7450 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5269 u22 22) u106 106),Z1794,Z1794⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6784,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3778,(R Z7742 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7824,(R u1 Z15 1)⟩,⟨Z932,(R (R (R Z4758 u76 76) u84 84) u106 106),Z932,Z932⟩,⟨(R u116 Z1856 116),(R Z5301 u22 22),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2770 u125 125),Z6831,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4898 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2062,(R Z5544 u106 106),Z2062,Z2062⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4342,Z496,Z496⟩,⟨(R Z1391 u123 123),Z5043,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u62 Z2360 62),Z5684,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,Z7272,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4560 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5179 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z5971,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3617,Z7558,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4780 u22 22) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1922 u102 102),Z5436,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2825,Z6862,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4150 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u22 22),(R Z4930 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5573,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7100,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4397,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1470,(R (R Z5071 u22 22) u84 84),Z1470,Z1470⟩,⟨(R u107 Z2428 107),(R Z5761 u106 106),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3447,(R Z7357 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z764,Z4631,Z764,Z764⟩,⟨(R u65 Z1704 65),(R Z5220 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6734,Z2605,Z2605⟩,⟨Z3696,Z7609,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R Z4820 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5484,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2866 127),Z6909,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4201 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4972,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u107 Z2226 107),(R Z5609 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7182,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,Z4444,Z649,Z649⟩,⟨Z1553,(R Z5109 u84 84),Z1553,Z1553⟩,⟨Z2463,(R Z5781 u106 106),Z2463,Z2463⟩,⟨Z3503,(R Z7424 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4679,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5242 u22 22),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2665 u123 123),Z6756,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3754,Z7698,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,(R Z4030 u76 76),Z156,Z156⟩,⟨(R Z1126 u94 94),(R Z4846 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z6987,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4235 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4997,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2322,Z5640,Z2322,Z2322⟩,⟨Z3352,Z7224,Z3352,Z3352⟩⟩,⟨⟨Z691,Z4482,Z691,Z691⟩,⟨(R u127 Z1598 127),(R Z5134 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2504 u128 128),Z5840,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩,⟨⟨Z859,(R (R Z4733 u76 76) u84 84),Z859,Z859⟩,⟨Z1814,(R (R Z5273 u22 22) u106 106),Z1814,Z1814⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6790,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3784,(R Z7751 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z4763 u76 76) u84 84),Z943,Z943⟩,⟨(R u116 Z1860 116),(R Z5307 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2777 62),(R Z6839 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4908 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5549 u106 106),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u121 Z2963 121),Z7070,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4354,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u90 Z1424 90),Z5052,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2367 62),Z5689,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z7280,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4566 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),(R Z5188 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2581 u52 52),Z6329,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3642,Z7581,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R Z4801 u76 76),Z1041,Z1041⟩,⟨(R u38 Z1930 38),Z5446,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2831,Z6875,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R Z4934 u22 22),Z1212,Z1212⟩,⟨Z2145,Z5579,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7121,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,Z4402,Z618,Z618⟩,⟨Z1484,(R Z5094 u84 84),Z1484,Z1484⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5766 u106 106),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3456,Z7378,Z3456,Z3456⟩⟩,⟨⟨Z774,Z4650,Z774,Z774⟩,⟨(R u38 Z1718 38),(R Z5227 u22 22),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2632,Z6739,Z2632,Z2632⟩,⟨Z3710,Z7624,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z4826 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6916,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4206 u22 22),Z387,Z387⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5613 u106 106),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3317,(R Z7192 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z653,Z4448,Z653,Z653⟩,⟨Z1574,(R Z5113 u84 84),Z1574,Z1574⟩,⟨(R Z2478 u64 64),Z5817,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3510,Z7437,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5248 u22 22) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2697 116),Z6763,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3759,Z7709,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,(R Z4042 u76 76),Z160,Z160⟩,⟨(R u7 Z1132 7),(R (R Z4866 u76 76) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2033 38),Z5515,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u116 Z2923 116),Z7003,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z440,(R Z4240 u22 22),Z440,Z440⟩,⟨Z1361,(R Z5014 u106 106),Z1361,Z1361⟩,⟨Z2334,Z5650,Z2334,Z2334⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨(R Z701 u94 94),Z4489,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1620,(R (R Z5153 u84 84) u106 106),Z1620,Z1620⟩,⟨(R u57 Z2515 57),Z5848,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4738 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1825,(R Z5286 u22 22),Z1825,Z1825⟩,⟨Z2741,Z6800,Z2741,Z2741⟩,⟨Z3801,(R Z7762 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z4769 u22 22) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5419,Z1871,Z1871⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6843 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4114,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1177,(R Z4917 u84 84),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z5563,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7075,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4362,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R (R Z5060 u22 22) u84 84),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z5694,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R Z4576 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5210 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z6609,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z4807 u76 76),Z1051,Z1051⟩,⟨(R u38 Z1937 38),(R Z5466 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2851 u63 63),Z6892,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4178 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4956 u106 106),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2161,(R Z5588 u106 106),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z7149,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z628,Z4412,Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5098 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2438 107),(R Z5771 u106 106),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,Z7403,Z3471,Z3471⟩⟩,⟨⟨Z779,Z4658,Z779,Z779⟩,⟨Z1726,(R Z5231 u22 22),Z1726,Z1726⟩,⟨(R u116 Z2642 116),Z6745,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7660,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R Z4834 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z5495,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6925,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4216 u22 22) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1316 90),Z4985,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z5630,Z2295,Z2295⟩,⟨Z3322,Z7199,Z3322,Z3322⟩⟩,⟨⟨Z675,Z4458,Z675,Z675⟩,⟨(R u127 Z1586 127),(R Z5120 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2482,Z5824,Z2482,Z2482⟩,⟨Z3519,(R Z7445 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),Z4699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5253 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2704 116),Z6779,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3763,Z7718,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4062,Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z4884 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2041 38),Z5524,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z2939 57),Z7038,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z455,(R Z4248 u22 22),Z455,Z455⟩,⟨Z1368,(R Z5019 u106 106),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R Z5667 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5166 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2525 57),Z5857,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3596,Z7516,Z3596,Z3596⟩⟩,⟨⟨(R u90 Z908 90),(R Z4745 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5290 u22 22),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2749,Z6811,Z2749,Z2749⟩,⟨Z3808,Z7797,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33522 ok33522)
