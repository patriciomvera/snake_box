import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6641602569237720039448) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 8412553067204515938358) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 1130507970409906202) (lf 52232775720983) (lf 52232775720983)) (lf 974947)) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1130531062570352702) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007709)) (node (node (lf 85232590831888008332066826) (lf 131951865233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 131955623329876) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 7674737322161552801800) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490077)) (node (node (lf 6778429477) (lf 6863008549512073887796) (lf 6778429477) (lf 6778429477)) (node (lf 5436465227) (lf 9150666053121420951658) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234301610) (lf 8191264178321450680342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375461))) (node (node (node (lf 1122313) (lf 8412535036313332006936) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 963870381855916086) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 138002668584992) (lf 135804116066455) (lf 135804116066455)) (lf 2023635)) (node (node (lf 116560313385109) (lf 7527091322972686172188) (lf 116560313385109) (lf 116560313385109)) (node (lf 4094124085) (lf 117661435084876) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 1130534362313244752) (lf 14832804045) (lf 14832804045)) (lf 17249018097)) (node (node (lf 33537319477269) (lf 8264961094718503436332) (lf 33537319477269) (lf 33537319477269)) (node (lf 15637979273) (lf 9150621006130030886998) (lf 15637979273) (lf 15637979273)) (node (lf 65428391780423) (lf 747674506507845644) (lf 65428391780423) (lf 65428391780423)) (lf 3522869)) (node (node (lf 401447) (lf 8486340042399976734772) (lf 401447) (lf 401447)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 15906726093) (lf 6494001601647080685604) (lf 15906726093) (lf 15906726093)) (lf 3408241))) (node (node (node (lf 112711552966797) (lf 8265105198911463276568) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074901) (lf 8634112154473037873206) (lf 4094074901) (lf 4094074901)) (node (lf 66526426865689) (lf 1130500274633703462) (lf 66526426865689) (lf 66526426865689)) (lf 2007221)) (node (node (lf 963870386419859607) (lf 8265060165114212745244) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17248542897) (lf 8855491109851092566092) (lf 17248542897) (lf 17248542897)) (node (lf 53332690018385) (lf 8559955857719852957704) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 4228112411) (lf 7896161321232462676012) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 15435874394) (lf 58829979607107) (lf 58829979607107)) (node (lf 1908841) (lf 6125012668180596998164) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 10920940892388130586632) (lf 8265096207105371308084) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 15101206733) (lf 1130494775330652172) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058063) (lf 8560145025396877279270) (lf 132507192058063) (lf 132507192058063)) (lf 3219847))) (node (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 8412679170193105797178) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 1130522265135022122) (lf 16711885013) (lf 16711885013)) (lf 8121032793)) (node (node (lf 84122774184073) (lf 1053928081825939484) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 8191093033839028895752) (lf 1859683) (lf 1859683)) (lf 3260687)) (node (node (lf 10625756950164884652048) (lf 8855446056262632734764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 100344827939109294114947140) (lf 136354475212896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016103) (lf 8560081965106489327636) (lf 16712016103) (lf 16712016103)) (lf 3408215)) (node (node (lf 26941055131661) (lf 8486511179185817124916) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1130494776001740822) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 8191291225207982391364) (lf 132507192074417) (lf 132507192074417)) (lf 1026904284635267083)))) (node (node (node (node (lf 872488965) (lf 9150359763266782461976) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1130522264061280282) (lf 52232641372183) (lf 52232641372183)) (lf 1007667)) (node (node (lf 29139004497941) (lf 7527082315773431414812) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869909) (lf 1130517868967493702) (lf 6241869909) (lf 6241869909)) (lf 892989)) (node (node (lf 102265185861787) (lf 7527082324569524437036) (lf 102265185861787) (lf 102265185861787)) (node (lf 15637995717) (lf 1053959967663145046) (lf 15637995717) (lf 15637995717)) (node (lf 128108474179749) (lf 8781623031379431981064) (lf 128108474179749) (lf 128108474179749)) (lf 3277089)) (node (node (lf 15369412773) (lf 819754094268170292) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 137999045009434) (lf 5302214727) (lf 5302214727)) (node (lf 7584194667) (lf 747682203089240090) (lf 7584194667) (lf 7584194667)) (lf 3506533))) (node (node (node (lf 106507) (lf 9150422813661565763608) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1035927976699183158) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 138004682096672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056371)) (node (node (lf 47832447000599) (lf 9150404801462079504412) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 13690945612) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130534363252768862) (lf 1826911) (lf 1826911)) (lf 2105585)) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143113) (lf 128657222615126) (lf 15638143113) (lf 15638143113)) (node (lf 108203214755541699262988326) (lf 8560027917512914272268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244351)) (node (node (lf 860199) (lf 102266661453876) (lf 860199) (lf 860199)) (node (lf 8781650092566125297862) (lf 1130514566271811592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 8781397866791225835556) (lf 15906676941) (lf 15906676941)) (lf 3359091))) (node (node (node (lf 918828892453732493) (lf 117657945423896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134152566751396) (lf 9150666024534118629430) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 1130517866820010022) (lf 14564384981) (lf 14564384981)) (lf 8121147447)) (node (node (lf 18143619768329) (lf 9150503880653881835548) (lf 18143619768329) (lf 18143619768329)) (node (lf 17181425840) (lf 136353133035596) (lf 17181425840) (lf 17181425840)) (node (lf 12986944728738600517712) (lf 8191029983444245594120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 16107044954) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 747678904554356756) (lf 66528037642343) (lf 66528037642343)) (lf 3490125)) (node (node (lf 58827831877675) (lf 8855392017465150701620) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079633) (lf 1130514566540247052) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796814) (lf 8781559997477323096102) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441021))) (node (node (node (lf 3288473609) (lf 9150638986443679940632) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 1035930175722438714) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272217) (lf 1130507971886301232) (lf 15101272217) (lf 15101272217)) (lf 9445854497302812360920)) (node (node (lf 84122707067016) (lf 8486511165991677591580) (lf 84122707067016) (lf 84122707067016)) (node (lf 15369674949) (lf 123159530176596) (lf 15369674949) (lf 15369674949)) (node (lf 6913024067) (lf 6494001586253917896712) (lf 6913024067) (lf 6913024067)) (lf 3227925)) (node (node (lf 1400997) (lf 8855464070661142249516) (lf 1400997) (lf 1400997)) (node (lf 121510062301387) (lf 8855491123045232099428) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712081641) (lf 8191291198819703324692) (lf 16712081641) (lf 16712081641)) (lf 3359067)) (node (node (lf 90673421238057828838834188) (lf 8634103146174271488052) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400518164) (lf 1130512368188047382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 8781560015069509140550) (lf 132507057660081) (lf 132507057660081)) (lf 12080021511)))) (node (node (node (node (lf 1409392645) (lf 810731501850624024) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 122610110882003) (lf 137999715434528) (lf 122610110882003) (lf 122610110882003)) (lf 111830139851395718072385586)) (node (node (lf 46732801122309) (lf 8264952078723155656732) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550665770) (lf 8634031101774372962380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 1130534361642156102) (lf 6510321741) (lf 6510321741)) (lf 2056429)) (node (node (lf 12483543195) (lf 8412526040109193527340) (lf 12483543195) (lf 12483543195)) (node (lf 14027382921) (lf 8634085150467459645526) (lf 14027382921) (lf 14027382921)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244331)) (node (node (lf 6912663591) (lf 8855256909476329340980) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 138001460928574) (lf 7449731143) (lf 7449731143)) (node (lf 7584194661) (lf 8781559990880253329434) (lf 7584194661) (lf 7584194661)) (lf 3424615))) (node (node (node (lf 1155085) (lf 112160387203096) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 12214550582) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1130512369127571492) (lf 53332287348821) (lf 53332287348821)) (lf 9224480056518695862450)) (node (node (lf 84023517546408279781031942) (lf 8412553052910864777244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179320012783646) (lf 8634103159368411021388) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123160269340878) (lf 630578716770140168) (lf 123160269340878) (lf 123160269340878)) (lf 3195139)) (node (node (lf 120956816408716) (lf 9150422824656682041388) (lf 120956816408716) (lf 120956816408716)) (node (lf 1044953874094915720) (lf 1026943867054456922) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407277777063) (lf 8560172032700990390284) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)) (node (node (lf 7046832165) (lf 8265060178308352278580) (lf 7046832165) (lf 7046832165)) (node (lf 12396716465226540220432) (lf 1130525561388253192) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 8781623046772594769956) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 647185) (lf 8412724187497681911832) (lf 647185) (lf 647185)) (node (lf 4228309031) (lf 8633995063081749282874) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 1044926381270302758) (lf 136904298930391) (lf 136904298930391)) (lf 16712130791)) (node (node (lf 48929945346057) (lf 8412670146501176623132) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 8855401042256591503444) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 8559982879317617229832) (lf 123710025212113) (lf 123710025212113)) (lf 3326217)) (node (node (lf 12819095703) (lf 9150548925446248644652) (lf 12819095703) (lf 12819095703)) (node (lf 128656686547147) (lf 9150612004428334268512) (lf 128656686547147) (lf 128656686547147)) (node (lf 7584161893) (lf 1044916484389994516) (lf 7584161893) (lf 7584161893)) (lf 3342673)) (node (node (lf 90068884532267570048622602) (lf 8486466143189543338036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8560262118987189125158) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 9731940489) (lf 6641602571436743295004) (lf 9731940489) (lf 9731940489)) (node (lf 8120623157) (lf 8412724206189379584058) (lf 8120623157) (lf 8120623157)) (node (lf 52233044189259) (lf 1130525564072607792) (lf 52233044189259) (lf 52233044189259)) (lf 1153058410180968664)) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 8634112170965712289876) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (lf 3277079)) (node (node (lf 1466535) (lf 9150620983040286703660) (lf 1466535) (lf 1466535)) (node (lf 114912724033677) (lf 131956697071716) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076801099) (lf 1044917583901622294) (lf 61030076801099) (lf 61030076801099)) (lf 3490139)) (node (node (lf 95119232770189) (lf 8855473082258443518004) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1130525562327777302) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014928) (lf 7969930299621600002122) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 15435874315)))) (node (node (node (node (lf 73735) (lf 8633886957998994522136) (lf 73735) (lf 73735)) (node (lf 7583703057) (lf 8486457137089800208438) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 138001460477984) (lf 119311441649815) (lf 119311441649815)) (lf 2007251)) (node (node (lf 117110136316053) (lf 8855247889082935050268) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 8412679180088710447180) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 1130531063375659082) (lf 6241755165) (lf 6241755165)) (lf 2105565)) (node (node (lf 33537319477275) (lf 9150395803058917769260) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638077637) (lf 8486529212276024311894) (lf 15638077637) (lf 15638077637)) (node (lf 61029942616135) (lf 6051225687487578062860) (lf 61029942616135) (lf 61029942616135)) (lf 3457325)) (node (node (lf 3288653861) (lf 7822257255745224917044) (lf 3288653861) (lf 3288653861)) (node (lf 14966989007) (lf 1130485978969063432) (lf 14966989007) (lf 14966989007)) (node (lf 7315693613) (lf 972885277557686304) (lf 7315693613) (lf 7315693613)) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 8486457120597125791768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 8486529194683838267446) (lf 1532083) (lf 1532083)) (node (lf 53332287348761) (lf 1044925281758674980) (lf 53332287348761) (lf 53332287348761)) (lf 958517)) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 8634112166567665778764) (lf 12819325087) (lf 12819325087)) (node (lf 122609909481630) (lf 666607513789169672) (lf 122609909481630) (lf 122609909481630)) (lf 3260675)) (node (node (lf 2214846487) (lf 8633995055385167888428) (lf 2214846487) (lf 2214846487)) (node (lf 50033081294923) (lf 15033172058) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 675621310113693716) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227975)) (node (node (lf 401417) (lf 9150503893848021368884) (lf 401417) (lf 401417)) (node (lf 132505178595533) (lf 1130485979237498892) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143398363182) (lf 7969786164642314584102) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3449251))) (node (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 8855392020763685584954) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1130507971483648042) (lf 136903762043033) (lf 136903762043033)) (lf 16577781943)) (node (node (lf 2214797321) (lf 117658213859356) (lf 2214797321) (lf 2214797321)) (node (lf 46734412128323) (lf 1026937269984641108) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214564942040) (lf 1044909887320227848) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260685)) (node (node (lf 53328528793629) (lf 1080958476085837868) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921869) (lf 9150639026026098540640) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 7674584206371291693076) (lf 136904835916005) (lf 136904835916005)) (lf 3473749)) (node (node (lf 129205167038635) (lf 1008905279020679220) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 8781695105466144456742) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 918817891967762443))) (node (node (node (lf 14026940553) (lf 8264916049926136627228) (lf 14026940553) (lf 14026940553)) (node (lf 434201) (lf 125356808634426) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 1130514569895690302) (lf 52232909840411) (lf 52232909840411)) (lf 1007675)) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 8855491114249139077204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971973) (lf 8560054936911655288840) (lf 59930430971973) (lf 59930430971973)) (lf 3244315)) (node (node (lf 1017911383730471076) (lf 128654404042796) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 8707854109071898132620) (lf 128658296356966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133265261609002) (lf 8560036930209727168534) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408225)) (node (node (lf 1062946280693907620) (lf 128654940913716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 1130493676758532122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 8781695128555888640080) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 548869) (lf 6715389545532692463640) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 8633913996089433210934) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 1130512368456482842) (lf 48934106488855) (lf 48934106488855)) (lf 974931)) (node (node (lf 5570256915) (lf 94568469331996) (lf 5570256915) (lf 5570256915)) (node (lf 34638710399019) (lf 128655343566906) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584816600607743361050) (lf 1130534361105285182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007677)) (node (node (lf 85232590957989897477251082) (lf 136349911810076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 126458200178887) (lf 136353669906516) (lf 126458200178887) (lf 126458200178887)) (node (lf 107598678076771388835266596) (lf 8560199052099731406856) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178785)) (node (node (lf 55528894341157) (lf 7527091336166825705524) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 9224435015574619766954) (lf 8191327228716233981974) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 8633895965198249279512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131953275011216) (lf 8265105215404137693238) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798002144061571270) (lf 138003205521440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023603)) (node (node (lf 116560313417877) (lf 7822239228152575868956) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124077) (lf 1008918473160212556) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1044953869060997208) (lf 14832803997) (lf 14832803997)) (lf 17249018081)) (node (node (lf 33537319477261) (lf 8412535047308448284716) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638143185) (lf 126458199326806) (lf 15638143185) (lf 15638143185)) (node (lf 61029808136231) (lf 855760899175350284) (lf 61029808136231) (lf 61029808136231)) (lf 3359035)) (node (node (lf 3288653833) (lf 8633913994989921583156) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 1130496974085505032) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 7969741127546529169444) (lf 15906726061) (lf 15906726061)) (lf 3441009))) (node (node (node (lf 94568470151309) (lf 8412679151501408124952) (lf 94568470151309) (lf 94568470151309)) (node (lf 3557072917) (lf 126456051843126) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 1130507971215212582) (lf 66526963769369) (lf 66526963769369)) (lf 2023543)) (node (node (lf 117659959279767) (lf 8412634117704157593628) (lf 117659959279767) (lf 117659959279767)) (node (lf 1556656) (lf 9150639015030982262860) (lf 1556656) (lf 1556656)) (node (lf 53332690018337) (lf 675614713043927048) (lf 53332690018337) (lf 53332690018337)) (lf 3482023)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1117021358502264922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243941) (lf 7010456383720266088468) (lf 62129454243941) (lf 62129454243941)) (lf 3260747)) (node (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 1130496974353940492) (lf 16174948557) (lf 16174948557)) (node (lf 131407411994831) (lf 7453376409769309945894) (lf 131407411994831) (lf 131407411994831)) (lf 3375485))) (node (node (node (lf 2214731789) (lf 8855473066865280729112) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 9150548933142830039098) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 1130525563669954602) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466164312)) (node (node (lf 119307280507029) (lf 1116978477548650524) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940561512599404548) (lf 8486511196778003169364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 8560027915313891016712) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 10625756950164884619280) (lf 9150593961442522431532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 100344827939109294114947084) (lf 8855473108646722584676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 8191237155624174780436) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 33538124898341) (lf 8634085131775761973300) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632900) (lf 1130496975025029142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 8191327254005001420868) (lf 132507191877809) (lf 132507191877809)) (lf 1080947480969019403)))) (node (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 8486421108292781178934) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130525562596212762) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 811091)) (node (node (lf 46731190542357) (lf 7822230220953321111580) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115739) (lf 954875277229064268) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869901) (lf 1130522267014070342) (lf 6241869901) (lf 6241869901)) (lf 761917)) (node (node (lf 10604478619) (lf 7822230229749414133804) (lf 10604478619) (lf 10604478619)) (node (lf 13356277897) (lf 1117010363385856086) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 8560289124092278980616) (lf 130307497435301) (lf 130307497435301)) (lf 3227943)) (node (node (lf 125906229502117) (lf 8412535051706494795828) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 16845283360) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 855768595756744730) (lf 7315742821) (lf 7315742821)) (lf 3539301))) (node (node (node (lf 221195) (lf 102264782405656) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1053942375477100598) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1130494776941264932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1859795)) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 8412724216084984234060) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 1130534363923857512) (lf 53332690034775) (lf 53332690034775)) (lf 2105569)) (node (node (lf 121506572230805) (lf 837764094731173932) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044953874766020804) (lf 9150666042126304673878) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108608643271) (lf 8191102043237306908684) (lf 128108608643271) (lf 128108608643271)) (lf 3277119)) (node (node (lf 7046750217) (lf 7822338320538517733428) (lf 7046750217) (lf 7046750217)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7969786163542802956324) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 112161730035853) (lf 1008889885857890328) (lf 112161730035853) (lf 112161730035853)) (node (lf 134152566751380) (lf 131953610063926) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 1130522264866586662) (lf 136903762043093) (lf 136903762043093)) (lf 7986798679)) (node (node (lf 2214797335) (lf 112160655638556) (lf 2214797335) (lf 2214797335)) (node (lf 2097328) (lf 8265105231896812109908) (lf 2097328) (lf 2097328)) (node (lf 12986944728738600517664) (lf 8559964864919107715080) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (node (lf 128656686547147) (lf 16643981402) (lf 128656686547147) (lf 128656686547147)) (node (lf 7584161895) (lf 855765297221861396) (lf 7584161895) (lf 7584161895)) (lf 3178833)) (node (node (lf 58827831894059) (lf 9150539922645040398388) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206673) (lf 936825696562053132) (lf 15101206673) (lf 15101206673)) (node (lf 131957436268750) (lf 8560226090190170095654) (lf 131957436268750) (lf 131957436268750)) (lf 3473789))) (node (node (node (lf 5435957257) (lf 128653061865496) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1053944574500356154) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930329) (lf 1130512369932877872) (lf 136904298930329) (lf 136904298930329)) (lf 1153058410315284712)) (node (node (lf 118757524684948) (lf 8855446047466539712540) (lf 118757524684948) (lf 118757524684948)) (node (lf 125908377247941) (lf 8634103163766457532500) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (lf 3277077)) (node (node (lf 1466533) (lf 9150611975841031946284) (lf 1466533) (lf 1466533)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465828) (lf 8781695095570539806740) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391835)) (node (node (lf 90673421238059478307602444) (lf 8855464075059188760628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330785941) (lf 1130514567211335702) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419314385) (lf 8560226107782356140102) (lf 141303419314385) (lf 141303419314385)) (lf 12080021515)))) (node (node (node (node (lf 2483134469) (lf 8264952076524132401176) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 954863182601158710) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 137999849668640) (lf 119311441748119) (lf 119311441748119)) (lf 2023669)) (node (node (lf 83417800140907063963435012) (lf 8412526031313100505116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 8855392030659290234956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 1130517869235929162) (lf 6510321693) (lf 6510321693)) (lf 2056413)) (node (node (lf 1286173) (lf 8486313016404165951532) (lf 1286173) (lf 1286173)) (node (lf 15638143175) (lf 8855446079352376918102) (lf 15638143175) (lf 15638143175)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309867)) (node (node (lf 10847144912193109417990) (lf 9150404814656219037748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 138002266234954) (lf 7449862223) (lf 7449862223)) (node (lf 7584194637) (lf 8781650062872800903194) (lf 7584194637) (lf 7584194637)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 7896161310237346398232) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482931) (lf 8634085132875273601078) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 1130514568150859812) (lf 66526426882133) (lf 66526426882133)) (lf 991349)) (node (node (lf 100615985504407) (lf 8486340029205837201436) (lf 100615985504407) (lf 100615985504407)) (node (lf 1432179319744348190) (lf 8855464088253328293964) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123160269340830) (lf 8559919828922833928200) (lf 123160269340830) (lf 123160269340830)) (lf 3219847)) (node (node (lf 120956816359564) (lf 102266124582956) (lf 120956816359564) (lf 120956816359564)) (node (lf 1044953874766020744) (lf 1035951066443415642) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407143297191) (lf 8781541968785162420236) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 303113) (lf 8412634130898297126964) (lf 303113) (lf 303113)) (node (lf 101553901350691461298487312) (lf 1130531058946473992) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856929895) (lf 8560289139485441769508) (lf 62129856929895) (lf 62129856929895)) (lf 3375481))) (node (node (node (lf 647215) (lf 8634085116382599184408) (lf 647215) (lf 647215)) (node (lf 4228309015) (lf 9150503897146556252218) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509721) (lf 1130531060959739942) (lf 123709622509721) (lf 123709622509721)) (lf 16712130775)) (node (node (lf 5972893719) (lf 8486457122796149047324) (lf 5972893719) (lf 5972893719)) (node (lf 5570617411) (lf 9150548947436481200212) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 747672307484590088) (lf 123710025179345) (lf 123710025179345)) (lf 3178765)) (node (node (lf 14966579351) (lf 117659287601196) (lf 14966579351) (lf 14966579351)) (node (lf 15705145547) (lf 125359358771296) (lf 15705145547) (lf 15705145547)) (node (lf 8121032805) (lf 6125057704176870785044) (lf 8121032805) (lf 8121032805)) (lf 3375445)) (node (node (lf 10994736881380318601226) (lf 8634040095779488186420) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 8781623047872106397734) (lf 62129856946257) (lf 62129856946257)) (lf 702645106632753163))) (node (node (node (lf 11879456909) (lf 6715389547731715719196) (lf 11879456909) (lf 11879456909)) (node (lf 450585) (lf 9150593969139103825978) (lf 450585) (lf 450585)) (node (lf 52233044189211) (lf 1130531061630828592) (lf 52233044189211) (lf 52233044189211)) (lf 2056315)) (node (node (lf 50029859676187) (lf 125354795368476) (lf 50029859676187) (lf 50029859676187)) (node (lf 12027664488512300269574) (lf 8855473099850629562452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892579) (lf 8191102041038283653128) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 1859751) (lf 126455380754476) (lf 1859751) (lf 1859751)) (node (lf 8707854109071898132676) (lf 136354743648356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076801067) (lf 8191093041535610290198) (lf 61030076801067) (lf 61030076801067)) (lf 3539291)) (node (node (lf 97318390243469) (lf 9150620987438333214772) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1130531059885998102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8892402629997261095088) (lf 8560262138778398425162) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 16643981319)))) (node (node (node (node (lf 188423) (lf 8855247886883911794712) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 8634031089679745056822) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 138001863180320) (lf 135804250415255) (lf 135804250415255)) (lf 2007219)) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078634) (lf 8634040108973627719756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 1130534361910591562) (lf 15101305045) (lf 15101305045)) (lf 2007261)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027366537) (lf 125358687682646) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616103) (lf 6125012663782550487052) (lf 61029942616103) (lf 61029942616103)) (lf 3522861)) (node (node (lf 319525) (lf 7896044232040197341236) (lf 319525) (lf 319525)) (node (lf 16040730831) (lf 1130488177992351752) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 999906875724562464) (lf 7315497005) (lf 7315497005)) (lf 3285391))) (node (node (node (lf 81000834017453136398098442) (lf 8634031073187070640152) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1482805) (lf 8634103147273783115830) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1130531060825522212) (lf 66526426882073) (lf 66526426882073)) (lf 2040053)) (node (node (lf 100066162573463) (lf 102265050841116) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292319) (lf 8855473095452583051340) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 4228128799) (lf 8855355984270085161004) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 1117018059967332442) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076843046387410583718) (lf 6051207677487115059220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260743)) (node (node (lf 860209) (lf 112162266251316) (lf 860209) (lf 860209)) (node (lf 15101206735) (lf 1130488178260787212) (lf 15101206735) (lf 15101206735)) (node (lf 13503516619794991923246) (lf 8560081975002093977638) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473785))) (node (node (node (lf 1695903) (lf 8486529178191163850776) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1130512369530224682) (lf 15101272277) (lf 15101272277)) (lf 16577650871)) (node (node (lf 48930482233353) (lf 1008892084881145884) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042021443) (lf 1053958868151517268) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162383)) (node (node (lf 53328528777241) (lf 1116987273641672748) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 128657893703776) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 8191093040436098662420) (lf 15638257893) (lf 15638257893)) (lf 3490133)) (node (node (lf 15772115115) (lf 1053941275965472820) (lf 15772115115) (lf 15772115115)) (node (lf 14363033811) (lf 1130488178931875862) (lf 14363033811) (lf 14363033811)) (node (lf 13577312604388730732592) (lf 8560262121186212380714) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 954846689523597323))) (node (node (node (lf 14027202705) (lf 8412490002516081475612) (lf 14027202705) (lf 14027202705)) (node (lf 991285) (lf 8634112156672061128762) (lf 991285) (lf 991285)) (node (lf 50033349713947) (lf 1130517868430622782) (lf 50033349713947) (lf 50033349713947)) (lf 2056427)) (node (node (lf 50031738740763) (lf 9150638988642703196188) (lf 50031738740763) (lf 50031738740763)) (node (lf 14430101703) (lf 9150639019429028773972) (lf 14430101703) (lf 14430101703)) (node (lf 59930162274341) (lf 7969786148149640167432) (lf 59930162274341) (lf 59930162274341)) (lf 3277083)) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 9150666050922397696102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288167125515646877738) (lf 8560081966206000955414) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440993)) (node (node (lf 1062946280693907596) (lf 9150666023434607001652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 1130494776270176282) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974965) (lf 8560289168072744091736) (lf 974965) (lf 974965)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 548883) (lf 7822194189957278826520) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 1130514567479771162) (lf 52232641470535) (lf 52232641470535)) (lf 1007715)) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 9150666026733141884986) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 1130534361507938372) (lf 1810525) (lf 1810525)) (lf 958525)) (node (node (lf 85232590957989897410068490) (lf 6715425585324827770924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027382981) (lf 1008923970718351446) (lf 14027382981) (lf 14027382981)) (node (lf 107598678076773038304034852) (lf 8560226073697495678984) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211553)) (node (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 9224444022773874507946) (lf 8781695096670051434518) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3424613))) (node (node (node (lf 10268844169) (lf 100065759117336) (lf 10268844169) (lf 10268844169)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 138003608223776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056419)) (node (node (lf 954862087519273109) (lf 8264961085922410414108) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124061) (lf 1026932871938129996) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130534362850115672) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 51129505521677) (lf 8633895976193365557292) (lf 51129505521677) (lf 51129505521677)) (node (lf 14564335753) (lf 8855491115348650704982) (lf 14564335753) (lf 14564335753)) (node (lf 108203214782563847118798918) (lf 7969732107153134878732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 7046832167) (lf 8855274923874838855732) (lf 7046832167) (lf 7046832167)) (node (lf 16040714439) (lf 1130500272620437512) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 8191102056431446442020) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 112160656195725) (lf 8634040080386325397528) (lf 112160656195725) (lf 112160656195725)) (node (lf 93091568025196665124454420) (lf 9150639002936354357302) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987498008) (lf 1130512369261789222) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8121147495)) (node (node (lf 1253401) (lf 8486421093999130017820) (lf 1253401) (lf 1253401)) (node (lf 17181425840) (lf 128656551526476) (lf 17181425840) (lf 17181425840)) (node (lf 53332689952801) (lf 6124994647185017716744) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 15704342618) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755045) (lf 8559982885914686996500) (lf 66527500755045) (lf 66527500755045)) (lf 3342667)) (node (node (lf 32438747504683) (lf 8486457135990288580660) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432081) (lf 1130507969470382092) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913796814) (lf 8191264187117543702566) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3391869))) (node (node (node (lf 5435957261) (lf 126454038577176) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 117660227125306) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762026649) (lf 1130531061228175402) (lf 136903762026649) (lf 136903762026649)) (lf 136905775456473)) (node (node (lf 119307280507017) (lf 10469720092) (lf 119307280507017) (lf 119307280507017)) (node (lf 14295867589) (lf 8855446078252865290324) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 8781388844198808289288) (lf 7181475939) (lf 7181475939)) (lf 3326223)) (node (node (lf 10625756950164750401552) (lf 123156845821996) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 100344827939107644646129676) (lf 9150621013826612281444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 8191246162823429537812) (lf 16175145189) (lf 16175145189)) (lf 3490135)) (node (node (lf 24741897609229) (lf 9150593965840568942644) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 1130500273559961622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 8781695121958818873412) (lf 132507057856721) (lf 132507057856721)) (lf 10200743947)))) (node (node (node (node (lf 2483101701) (lf 7822230218754297856024) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1130531060154433562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 811059)) (node (node (lf 46732801155093) (lf 7896017197248293535772) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 8265096220299510841420) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 1130525565549002822) (lf 6241869853) (lf 6241869853)) (lf 14020074998952721350716)) (node (node (lf 102265185861787) (lf 7896017206044386557996) (lf 102265185861787) (lf 102265185861787)) (node (lf 14564335815) (lf 14362034262) (lf 14564335815) (lf 14564335815)) (node (lf 9003074085041039229124) (lf 8781650052977196253192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408169)) (node (node (lf 125356406571173) (lf 8486322028001467220020) (lf 125356406571173) (lf 125356406571173)) (node (lf 7449731147) (lf 137999850315814) (lf 7449731147) (lf 7449731147)) (node (lf 7315742797) (lf 8560036932408750424090) (lf 7315742797) (lf 7315742797)) (lf 3359079))) (node (node (node (lf 352267) (lf 8412634115505134338072) (lf 352267) (lf 352267)) (node (lf 3691405331) (lf 1080963973643976758) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 1130496975964553252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1859763)) (node (node (lf 84023517438318590189256710) (lf 837755298638151708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 5460866824533992112136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162371)) (node (node (lf 86321998758028) (lf 8412553061706957799468) (lf 86321998758028) (lf 86321998758028)) (node (lf 972891882010476680) (lf 131955757547606) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726957799) (lf 8560036924712169029644) (lf 135805726957799) (lf 135805726957799)) (lf 3350935)) (node (node (lf 401445) (lf 7896125296833490157620) (lf 401445) (lf 401445)) (node (lf 62128917192781) (lf 1103500665089097736) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 8560081973902582349860) (lf 15906480301) (lf 15906480301)) (lf 3424627))) (node (node (node (lf 253969) (lf 1053925882802683928) (lf 253969) (lf 253969)) (node (lf 134152566636692) (lf 136351656640566) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441764505) (lf 1130525563401519142) (lf 119311441764505) (lf 119311441764505)) (lf 7986798647)) (node (node (lf 48930482233367) (lf 954848888949997596) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 8412679184486756958292) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 693629111553441800) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227913)) (node (node (lf 12819095707) (lf 963864884297777196) (lf 12819095707) (lf 12819095707)) (node (lf 13826097355) (lf 8634103170363527299168) (lf 13826097355) (lf 13826097355)) (node (lf 8121032807) (lf 936830091722489876) (lf 8121032807) (lf 8121032807)) (lf 3211601)) (node (node (lf 10994520702001000833034) (lf 116560312827956) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16174948497) (lf 1130517865075179532) (lf 16174948497) (lf 16174948497)) (node (lf 131957436235982) (lf 8781587019075087368230) (lf 131957436235982) (lf 131957436235982)) (lf 3506557))) (node (node (node (lf 3288604689) (lf 131951596797976) (lf 3288604689) (lf 3288604689)) (node (lf 450613) (lf 1116994970223067194) (lf 450613) (lf 450613)) (node (lf 16711884953) (lf 1130514568956166192) (lf 16711884953) (lf 16711884953)) (lf 1153058410315284696)) (node (node (lf 118757524684936) (lf 9150593952646429409308) (lf 118757524684936) (lf 118757524684936)) (node (lf 125358554316997) (lf 9150611997831264501844) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772459235) (lf 7453232278088559411208) (lf 15772459235) (lf 15772459235)) (lf 3162391)) (node (node (lf 1859749) (lf 125355869110316) (lf 1859749) (lf 1859749)) (node (lf 121509793849541) (lf 128658162139236) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030211084363) (lf 972859988789952534) (lf 61030211084363) (lf 61030211084363)) (lf 3440987)) (node (node (lf 97318390292645) (lf 9150611980239078457396) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1130517865746268182) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 8781587036667273412678) (lf 132506789224625) (lf 132506789224625)) (lf 12214255627)))) (node (node (node (node (lf 4630618117) (lf 8412526029114077249560) (lf 4630618117) (lf 4630618117)) (node (lf 3288702993) (lf 8265096208204882935862) (lf 3288702993) (lf 3288702993)) (node (lf 122610110881991) (lf 138000118136864) (lf 122610110881991) (lf 122610110881991)) (lf 2056437)) (node (node (lf 99516339658901) (lf 8486313007608072929308) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178115550791936065562) (lf 9150539935839179931724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 1130522267282505802) (lf 6241820749) (lf 6241820749)) (lf 2105589)) (node (node (lf 18143888236565) (lf 8633886968994110799916) (lf 18143888236565) (lf 18143888236565)) (node (lf 15637995657) (lf 9150593984532266614870) (lf 15637995657) (lf 15637995657)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326251)) (node (node (lf 15503646887) (lf 100067638165556) (lf 15503646887) (lf 15503646887)) (node (lf 14027448523) (lf 138004682154094) (lf 14027448523) (lf 14027448523)) (node (lf 7584194605) (lf 1044926379994693664) (lf 7584194605) (lf 7584194605)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 8265096191712208519192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 8855446061760190873654) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 1130517866685792292) (lf 48934106603545) (lf 48934106603545)) (lf 958565)) (node (node (lf 118208171548823) (lf 8633913981795782049820) (lf 118208171548823) (lf 118208171548823)) (node (lf 11732412989545260630046) (lf 9150611993433217990732) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269275294) (lf 5534689829625983565832) (lf 123160269275294) (lf 123160269275294)) (lf 3227907)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 1044953874766004360) (lf 1053965465221333082) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076870068535266394310) (lf 7969903243938975268876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162439)) (node (node (lf 860197) (lf 8633995059783214399540) (lf 860197) (lf 860197)) (node (lf 12396716473473078771728) (lf 1130534357481406472) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929871) (lf 8781695104366632828964) (lf 62129856929871) (lf 62129856929871)) (lf 3408249))) (node (node (node (lf 81605370723245044590002182) (lf 8855446045267516456984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691307031) (lf 112162668904506) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 1130534359494672422) (lf 16711885015) (lf 16711885015)) (lf 16712130743)) (node (node (lf 2214797333) (lf 9150539909450900865052) (lf 2214797333) (lf 2214797333)) (node (lf 6644359235) (lf 117661971955796) (lf 6644359235) (lf 6644359235)) (node (lf 9445746397716005191888) (lf 972852292208558088) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195149)) (node (node (lf 14966841503) (lf 1035922479141044268) (lf 14966841503) (lf 14966841503)) (node (lf 15705161931) (lf 9150621011627589025888) (lf 15705161931) (lf 15705161931)) (node (lf 8121098345) (lf 6493992585651732906004) (lf 8121098345) (lf 8121098345)) (lf 3391829)) (node (node (lf 12550774955) (lf 9150548929844295155764) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992464) (lf 8560289140584953397286) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 819738698689216523))) (node (node (node (lf 14026940557) (lf 7822194192156302082076) (lf 14026940557) (lf 14026940557)) (node (lf 991287) (lf 123157785346106) (lf 991287) (lf 991287)) (node (lf 51133398212635) (lf 1130534360165761072) (lf 51133398212635) (lf 51133398212635)) (lf 1007723)) (node (node (lf 32437539397651) (lf 8855473069064303984668) (lf 32437539397651) (lf 32437539397651)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925347) (lf 8560036922513145774088) (lf 1925347) (lf 1925347)) (lf 3162395)) (node (node (lf 1466539) (lf 8855491092258906521644) (lf 1466539) (lf 1466539)) (node (lf 8117504253868195217548) (lf 8855491124144743727206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 8560027923010472411158) (lf 61030076604459) (lf 61030076604459)) (lf 3277151)) (node (node (lf 130304007577765) (lf 126455917625396) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 1130534358420930582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107209818288) (lf 8781650089261079969866) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 16643981323)))) (node (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 8855392018564662329398) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 138001997414432) (lf 118211661586583) (lf 118211661586583)) (lf 2056439)) (node (node (lf 98966516727957) (lf 98966515908636) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004372998078618) (lf 8855401037858544992332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 1130525566220091472) (lf 15101305037) (lf 15101305037)) (lf 1941725)) (node (node (lf 33537051025429) (lf 6863008545114027376684) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638143173) (lf 8634112172065223917654) (lf 15638143173) (lf 15638143173)) (node (lf 57731273252903) (lf 7010456379322219577356) (lf 57731273252903) (lf 57731273252903)) (lf 3391797)) (node (node (lf 2617548809) (lf 8264979113515059462196) (lf 2617548809) (lf 2617548809)) (node (lf 13893198023) (lf 137997836353544) (lf 13893198023) (lf 13893198023)) (node (lf 16175177963) (lf 1044943972181000224) (lf 16175177963) (lf 16175177963)) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 9150539907251877609496) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074931) (lf 8855464076158700388406) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (lf 2007269)) (node (node (lf 117658348617879) (lf 7822338307344378200092) (lf 117658348617879) (lf 117658348617879)) (node (lf 105015911309471) (lf 9150621000632472748108) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690051153) (lf 6493920521460625080328) (lf 53332690051153) (lf 53332690051153)) (lf 3293443)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 15301640282) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 8191029990041315360788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 7046832137) (lf 7896161325630509187124) (lf 7046832137) (lf 7046832137)) (node (lf 16174948559) (lf 137998104789004) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090855) (lf 8781442903887011250214) (lf 132507192090855) (lf 132507192090855)) (lf 3506553))) (node (node (node (lf 13825720464) (lf 8855464059666025971736) (lf 13825720464) (lf 13825720464)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 1130514568553513002) (lf 136904298930389) (lf 136904298930389)) (lf 1117028512710705334)) (node (node (lf 5972959257) (lf 1026906483659063324) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 1117009263874228308) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 6493992579054663139336) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211535)) (node (node (lf 10625473221738958618640) (lf 11543461932) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 59928820162629) (lf 9150666047623862812768) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 8560036929110215540756) (lf 136905372803303) (lf 136905372803303)) (lf 3539285)) (node (node (lf 128655344107691) (lf 12080332852) (lf 128655344107691) (lf 128655344107691)) (node (lf 1744981) (lf 137998775877654) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8560145030894435418160) (lf 132507192107185) (lf 132507192107185)) (lf 963853888912556043))) (node (node (node (lf 936845489248239752) (lf 8486276978811053899804) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8120606745) (lf 9150620990736868098106) (lf 8120606745) (lf 8120606745)) (node (lf 104576584825608357357961290) (lf 1130522266477199422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2056379)) (node (node (lf 50031738707987) (lf 128653330300956) (lf 50031738707987) (lf 50031738707987)) (node (lf 15503843527) (lf 128657088397396) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 8560081958509419560968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391773)) (node (node (lf 3557138469) (lf 131952938975276) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898083468) (lf 131956831289446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234498250) (lf 8191210135125922136086) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3490145)) (node (node (lf 1062944631225090188) (lf 131953475846196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 1130496975293464602) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 8781695132953935151192) (lf 958563) (lf 958563)) (lf 8486204919017992585240))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 8412490000317058220056) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 1130517866014703642) (lf 65427317907527) (lf 65427317907527)) (lf 1007699)) (node (node (lf 46732801122323) (lf 6862999529118679597084) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064422427) (lf 131953878499386) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321755) (lf 1130514570432561222) (lf 6510321755) (lf 6510321755)) (lf 893021)) (node (node (lf 102815008792731) (lf 6862999537914772619308) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564253893) (lf 1026938369496268886) (lf 14564253893) (lf 14564253893)) (node (lf 125909316706469) (lf 8191327221019652587528) (lf 125909316706469) (lf 125909316706469)) (lf 3244321)) (node (node (lf 15369347237) (lf 7896026217641687826484) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 738675003700281370) (lf 1941613) (lf 1941613)) (lf 3457381))) (node (node (node (lf 10201727113) (lf 8412553050711841521688) (lf 10201727113) (lf 10201727113)) (node (lf 3691421747) (lf 1008906378532306998) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 138004279394336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056403)) (node (node (lf 1237015) (lf 8633895967397272535068) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1117004865827717196) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 1130531064717836382) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 9150404810258172526636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638077577) (lf 9150639020528540401750) (lf 15638077577) (lf 15638077577)) (node (lf 108203214782563847118798886) (lf 8191093036038052151308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 319497) (lf 9150422829054728552500) (lf 319497) (lf 319497)) (node (lf 16040845519) (lf 1130512367248523272) (lf 16040845519) (lf 16040845519)) (node (lf 16175177933) (lf 8560036937906308562980) (lf 16175177933) (lf 16175177933)) (lf 3482023))) (node (node (node (lf 112161729937549) (lf 9150548914451132366872) (lf 112161729937549) (lf 112161729937549)) (node (lf 99517816152213) (lf 128655075131446) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130514568285077542) (lf 123709622509781) (lf 123709622509781)) (lf 8121147479)) (node (node (lf 1677910037) (lf 8633995046589074866204) (lf 1677910037) (lf 1677910037)) (node (lf 2097342) (lf 9150666036628746534988) (lf 2097342) (lf 2097342)) (node (lf 53332287299617) (lf 7969669054559328321544) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 1117024657037197402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274597) (lf 738671705165398036) (lf 7047274597) (lf 7047274597)) (lf 3457357)) (node (node (lf 58827026571307) (lf 8634031088580233429044) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353741) (lf 1130512367516958732) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 8560199068592405823526) (lf 131957436268774) (lf 131957436268774)) (lf 3416479))) (node (node (node (lf 2214731785) (lf 8855491081263790243864) (lf 2214731785) (lf 2214731785)) (node (lf 1107986125593821334) (lf 1008908577555562554) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711950553) (lf 1130534359763107882) (lf 16711950553) (lf 16711950553)) (lf 141303956185305)) (node (node (lf 119307280490633) (lf 8412724189696705167388) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369609413) (lf 9150593983432754987092) (lf 15369609413) (lf 15369609413)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (lf 3195157)) (node (node (lf 1368229) (lf 8634103141776224976940) (lf 1368229) (lf 1368229)) (node (lf 100344827939109294114897932) (lf 126459138850916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016101) (lf 8560199058696801173524) (lf 16712016101) (lf 16712016101)) (lf 3342681)) (node (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726246480931749908) (lf 1130507970141470742) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 8560199086184591867974) (lf 132507057856689) (lf 132507057856689)) (lf 94564040146951)))) (node (node (node (node (lf 4630585349) (lf 7896017195049270280216) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 1130534358689366042) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 679987)) (node (node (lf 46732801187861) (lf 810733700873879580) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 8412670172889455689804) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 1130531063107223622) (lf 6510321749) (lf 6510321749)) (lf 2105595)) (node (node (lf 12483526811) (lf 8264952087519248678956) (lf 12483526811) (lf 12483526811)) (node (lf 15638077639) (lf 8412724221582542372950) (lf 15638077639) (lf 15638077639)) (node (lf 9003074085041039229092) (lf 8781695088973470040072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195179)) (node (node (lf 3691372583) (lf 8633895980591412068404) (lf 3691372583) (lf 3691372583)) (node (lf 6375989319) (lf 138000118751274) (lf 6375989319) (lf 6375989319)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765)) (lf 3408231))) (node (node (node (lf 614411) (lf 8633995044390051610648) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 1116992771199811638) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1130507971080994852) (lf 1777753) (lf 1777753)) (lf 1728691)) (node (node (lf 84023517546408279848181766) (lf 8264979100320919928860) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732412989545260630046) (lf 123158993305676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913148743045081579550) (lf 5682227753418909384712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3187075)) (node (node (lf 120956816408724) (lf 8486340038001930223660) (lf 120956816408724) (lf 120956816408724)) (node (lf 1044949476048404616) (lf 136353804124246) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 131407277777095) (lf 8781397853597086302220) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 3288637449) (lf 918833286070501428) (lf 3288637449) (lf 3288637449)) (node (lf 12396644407632502292496) (lf 1130522262853320712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8855504637150434525356) (lf 8191327236412815376420) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506547))) (node (node (node (lf 385041) (lf 10201284632) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 918836584605384762) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1044926380867649574) (lf 15101272279) (lf 15101272279)) (lf 7986667575)) (node (node (lf 1677910025) (lf 8265096193911231774748) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 8634040113371674230868) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 6125012661583527231496) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260681)) (node (node (lf 14966579355) (lf 8265105209906579554348) (lf 14966579355) (lf 14966579355)) (node (lf 128656686547147) (lf 8855464099248444571744) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642341) (lf 999880487445200916) (lf 66528037642341) (lf 66528037642341)) (lf 3244369)) (node (node (lf 10994736874783114616842) (lf 8265105214304626065460) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8855446076609906966672) (lf 1103500665357533196) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407344877774) (lf 8191327237512327004198) (lf 131407344877774) (lf 131407344877774)) (lf 3539325))) (node (node (node (lf 5436088337) (lf 136349643374616) (lf 5436088337) (lf 5436088337)) (node (lf 3691421721) (lf 12482986042) (lf 3691421721) (lf 3691421721)) (node (lf 9150593986187843240088) (lf 1130517867491098672) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1121531563521933528)) (node (node (lf 118757524668552) (lf 123155772080156) (lf 118757524668552) (lf 118757524668552)) (node (lf 1630279) (lf 125358553464916) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 7674593206973476683784) (lf 1876195) (lf 1876195)) (lf 3227927)) (node (node (lf 1400999) (lf 8634112148975479734316) (lf 1400999) (lf 1400999)) (node (lf 112713566560397) (lf 9150666049822886068324) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030211084331) (lf 999881586956828694) (lf 61030211084331) (lf 61030211084331)) (lf 3473755)) (node (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 1130522263792844822) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419117745) (lf 8781695123058330501190) (lf 141303419117745) (lf 141303419117745)) (lf 15033171979)))) (node (node (node (node (lf 4630814725) (lf 8486313005409049673752) (lf 4630814725) (lf 4630814725)) (node (lf 7583703085) (lf 8412670160794827784246) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881943) (lf 138000520839200) (lf 122610110881943) (lf 122610110881943)) (lf 2007267)) (node (node (lf 117108525703317) (lf 8633886960198017777692) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 1130525565817438282) (lf 6241820701) (lf 6241820701)) (lf 2105581)) (node (node (lf 18143888236557) (lf 8855247897879028072492) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335813) (lf 123159664394326) (lf 14564335813) (lf 14564335813)) (node (lf 1892455) (lf 8191029985643268849676) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 15436529831) (lf 7527109350565335220276) (lf 15436529831) (lf 15436529831)) (node (lf 14027448519) (lf 1130480481410842632) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 936856480001851424) (lf 7315693645) (lf 7315693645)) (lf 3441003))) (node (node (node (lf 81000833945388945089052676) (lf 8412670144302153367576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499315) (lf 123157516910646) (lf 1499315) (lf 1499315)) (node (lf 66526963769431) (lf 1130525563267301412) (lf 66526963769431) (lf 66526963769431)) (lf 958549)) (node (node (lf 118209782161559) (lf 8855274910680699322396) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 125358016593996) (lf 12819325111) (lf 12819325111)) (node (lf 1008928926440472734) (lf 5682263782215928414216) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3252619)) (node (node (lf 2214846491) (lf 8486421102795223040044) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 1117015860944044122) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 8781695091172493295628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591)) (node (node (lf 7046733833) (lf 8855355988668131672116) (lf 7046733833) (lf 7046733833)) (node (lf 14027448525) (lf 1130484879725854732) (lf 14027448525) (lf 14027448525)) (node (lf 110620845065368920025317422) (lf 8560054953404329705510) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424633))) (node (node (node (lf 1302673) (lf 9150593950447406153752) (lf 1302673) (lf 1302673)) (node (lf 7986405399) (lf 954865381624414266) (lf 7986405399) (lf 7986405399)) (node (lf 14564384921) (lf 1130500274902138922) (lf 14564384921) (lf 14564384921)) (lf 16577781975)) (node (node (lf 1677893641) (lf 116558702215196) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 1008922871206723668) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 999873890375434248) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244301)) (node (node (lf 999903581552459926) (lf 1053936877918961708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679437) (lf 126458870415456) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 7305649324896429572116) (lf 132506789404901) (lf 132506789404901)) (lf 3424597)) (node (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 6107619411) (lf 137998641659924) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 8781650069469870669862) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 837753097467133963))) (node (node (node (lf 11879456905) (lf 774704903854850076) (lf 11879456905) (lf 11879456905)) (node (lf 8120623129) (lf 9150611983537613340730) (lf 8120623129) (lf 8120623129)) (node (lf 52232909905947) (lf 1130512370872401982) (lf 52232909905947) (lf 52232909905947)) (lf 1007707)) (node (node (lf 50029725442067) (lf 9150620974244193681436) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027736550504854511622) (lf 126458065109076) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (lf 3195163)) (node (node (lf 1859755) (lf 9150638997438796218412) (lf 1859755) (lf 1859755)) (node (lf 8707800064226900869260) (lf 9150639029324633423974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261609034) (lf 8191102048734865047574) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3318163)) (node (node (lf 130304007577741) (lf 8855491096656953032756) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 137999044313114) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464106941382832) (lf 8781695125257353756746) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6346382606463792283672)))) (node (node (node (node (lf 581639) (lf 8264961083723387158552) (lf 581639) (lf 581639)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 138002265882656) (lf 122609976533143) (lf 122609976533143)) (lf 2023651)) (node (node (lf 116558702772373) (lf 6863008536317934354460) (lf 116558702772373) (lf 116558702772373)) (node (lf 1126002723126591642) (lf 9150548943038434689100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304989) (lf 1130531063778312272) (lf 15101304989) (lf 15101304989)) (lf 1153058959936815324)) (node (node (lf 18143888187405) (lf 7822239236948668891180) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564237449) (lf 8855473100950141190230) (lf 14564237449) (lf 14564237449)) (node (lf 61029808365639) (lf 738667307118886924) (lf 61029808365639) (lf 61029808365639)) (lf 3424565)) (node (node (lf 7046750245) (lf 8412553066105004310580) (lf 7046750245) (lf 7046750245)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 1071984262045827104) (lf 15906726117) (lf 15906726117)) (lf 3342703))) (node (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187605) (lf 125356540198966) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 1130496976098770982) (lf 53332287332377) (lf 53332287332377)) (lf 2007253)) (node (node (lf 117659959230615) (lf 918820091930968092) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015844192414) (lf 126457528238156) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690051105) (lf 8191020976244990836744) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1053968763756265562) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 6051225691885624573972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)) (node (node (lf 860169) (lf 954862083089530932) (lf 860169) (lf 860169)) (node (lf 132506252353743) (lf 1130493675819008012) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 8191210143922015158310) (lf 132507192090831) (lf 132507192090831)) (lf 3187075))) (node (node (node (lf 1187857) (lf 9150611964845915668504) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8265105217603160948794) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493337) (lf 1130517867088445482) (lf 123709622493337) (lf 123709622493337)) (lf 2039929)) (node (node (lf 5972893705) (lf 1035913683048022044) (lf 5972893705) (lf 5972893705)) (node (lf 46734412128261) (lf 14227816532) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430691536) (lf 7969732104954111623176) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3244303)) (node (node (lf 87046200935750735069642768) (lf 8412724198492798189612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 131956428636256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 8560054943508725055508) (lf 16175145191) (lf 16175145191)) (lf 3359063)) (node (node (lf 1417261) (lf 8412724202890844700724) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1130493676490096662) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 8781541988576371720240) (lf 132507192074449) (lf 132507192074449)) (lf 83568923705355))) (node (node (node (lf 1812111379) (lf 8633850931400998748188) (lf 1812111379) (lf 1812111379)) (node (lf 991257) (lf 126456320278586) (lf 991257) (lf 991257)) (node (lf 104576584825608357357961242) (lf 1130525565012131902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007725)) (node (node (lf 85231410240267290920763402) (lf 9150666010240467468316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15503909063) (lf 9150666041026793046100) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280612) (lf 8560145008904202862600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440925)) (node (node (lf 6778363941) (lf 136350985551916) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 136354877866086) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498218) (lf 8560145016600784257046) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3514795)) (node (node (lf 1062946280693858444) (lf 136351522422836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 1130500273828397082) (lf 52232775721031) (lf 52232775721031)) (lf 1007735) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p30269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc237dc57517d51b9e015802d17f9100e00d86e6802f00b41b8836b190a326c00b82cf000d07163148615038a095c1248c29125630f437d86910c4e189430e81b5036632ac5da8027018a0c9c19083150652328470f8c850a263244652806f07060b34263874304ba2fd42148403139e06045874743803e065c28b816305ea1acc38142578fce071612b81c503e61b1a12bc691038a1d0c0fe8c6717a630a4031892b00521bec0b386c118aa303c00e8207022e095c5ca80c5004e03645da425797a6071461486c1181e045c3a18c670d2207f40b38c55040e0074031892b005219ec02d815502a20d546548bf519362564040847904ad1d0e0e2874303da05bc3f3cc55033630f23a1c69103f605a40ff46fb838a086c363c68f05951ade1ab867b1c8e0dbc1b58c91190a328400f8383059a1abc654839f096a12e425d83fd1c451ace3df87348d5f0e0c00f814300aa1b6c36f86af0d6e1d2c39c83af09560bca12bc10100aa1bdc0e3c7c10db9071612b8e9118ce00b4614892b0d8e015c0aa8151029a32a45fa8c0f12b2032c4b78081038a018c0378bd31942011c1ab836b06e2326c6428479059e04041a186fb0f361d0a0e2c01b005a19f433d86b300aa07140e38a828d67020400d86b28d8f30a434786c70fce253416546c79852031406c8bb5004e1a3c36347e78fce255c12e8c550d1e25cc1658077034e2ed24b9ce9118ce1f9c4ab825d18aa081c00e8c29125600b44b98b9580ba0dfc0ae805510ef21dc38149739852018c0378bd31d1e32824abc7e7049e30a4495868f17ea006c06582cb12e602ac37686af0e0625340ae805f00c601bc5e98ca104460f0c023494d82262534607896f022e01cc5e9494d8cfa04323f3c67d057d1b9e04080550d671b6c36e86df0d5e1acc35b87030dee1bbc0af8101095602b2360c14d1d111aee0ae80930e0a1f04373425784ae1b044b6867d0c52187430a82bf0d760924125816718aa099c0d081a7176a03847248c748d77063448d81811879095e12b87e712ae3a44633867b0c4e187402b815502a205346548bf5181e020435d8c9b1c8e3244216840912992c4e3e887a884af1b044b6867b12f2162c272867d12663a446338b950ce605540a8814d057632a45fa8c0f125211e423b828f04ae15dc5898e610f2d3a4633e867b03b93a3e02e83b7008d3a1e1b5835092e7020474a47958f8e1e524abcc29125704d433e81370222303a43bc7bf0db51aee6078c2912de256401586930cfa19ec23c89571256072c43b810102621bdc37d80470d661aec1ab86dd0e860d0c02a82cf00de32141b88ca092df044c08b804317a5256633d838f071625566488e47193524de33e87a580ae0afa360c6c10d1e187430a866b0ace1b0649b86c112fd1b0e36187a48d831b0474346c780ee0b2a360c67b12f2150421783290aca156c5da897d12e6162432284e70cc61ecc3db86c70d821e343d185270346175a49bce870d221a3c31286150a1a3a4449b8955062e17c249bccab0c2a1a44312850d0c3a152449b83070a69255633d897512b20b9c747893a926f19ec4b7895505ce3a3c49b4e918c4a1854348850d12b619ec4bb82e71d213a1e7438e929d2b3a246074e939d26159c4bf4e938d221a3c33d86250c3a1854286866905ce25dc4ad8e91927a3a3e1a9833d19353a1e6528e8718aa198465585650342069c63a8bb51d1b01dc1114e8b84fe202a744c67d02213a1e652866119561a44312861502ce144c61e832103662ed2742c65b016e08dc1324e838c7e0b9425083f282e305c40b986309d03118433647bd8c7611842b086688d8b1b143de4e7f816e099a73ec03d06f9049e07c81268e3b1f1c38e4e7b812a39c6320822f0495133634684cd1ce21f1273cc6551cd9399631d86a11cc939de265863707a61dec3ab83e49ceb025431d8231049539ce2b485f09ce31f1c3bc4e398c7e0f6422684a3012e0fd238fc68d1c721c7a737c65308aa39b63528e6b8c7619b23d6c7ad0c211bfe37f87578f721d5a734c63b0aba194433547258ee21dfc3924e678ea61da63e887689ccb15743344e638c221db4730c7b90f59397e3a9875f8fa21d7a72ec67d04720a7272dc7b90e3d3966110805c9caf129401e81309cab193c21c80a90819394e31286171c2d394625085a905d60dca727c63d0a1a1a741f94e4d82d6392e0b4829e9c9301dc0134e47873a0d52722c641049119c63518670853f19f414f4e438f361bc2720c231049138fe2c88e3d8c6a141471dc68d0f0a38e63dc87c89c6f05ac0b686309c6b0e7c1aa4e338ca612c2718c3a700b938be35286709c5b194433743b387020eca715c49d06f938a623386709c4f18ec3384e258cf619f45414e2385e60ebc710c7350f7e1d2a215c39d0699109621586210849387e347869309bd12ce5d48479176112c6259805b096138761ca834c8c3318bc30c81890491386e2d68e198c4e186470bc4a50d3d38562458677067a1634709c47d1c231a343b48e0f8fa21f0a706c7b50f071f1c3c14e0b83ce382634687190f4e1f2a703c62f0c42052c0a682649c0b19dc245833d0905380e243847e962719d4272861095cb0eec1e5805c95a32b44572843316252b4621b843d15a1206e231881a9c03121c33b84ab07ae11f26ffc59309220d82331c6330cc5) (ReplayFast.packedGroup 6 0x11e453545b58b6a069c5f04f4588f23d0e2ba8b4497cb16d479886290c3a19f40aa815304d62f9c5ed8be1033a2f7c0b48be3051a2f940c88a0497cb16d40a98be103462f940d58bf31e263cc45ed815517ce06745ef816917c60a34015820d17ba019c09a80190cfa3d147a18a7e9e8b2fd4312861d0cf619f40e98a7b0e1e14fc3e08e470dba2fac1c680549e27016c33d8f129e87189430e867b17ea14fc2ba8e4717d53cfe10982c89e730a341584f1f8cf60e341c88f1e9e6b0ab477345b5834e16d2760c15518311eae3e387ab0c213afe0678ef68e530a342f6c1df039916d660981350032019c06485b502aa069c6268ec50d8e17b462a87291d6730fc0b48a2d836630aa394cebf0416015436d86df0f7e1ec438186ef1d8117b602d867b0b9617840df8c528b6b03240338f31026a006479c8f3f034616d46008c6901023bdc60486ed0226045c3df8bc50d92008c780800d185d16d609a8f391e7e068c064806700321a3c33d867d041a06740d585b503ba17b40408ef718121bbc08981170f621ca416482af051a2f0c7808c2c8bdb3cc433d867d03ba1b9c09a80570032043c5ff8c0d17fa088c2f685e1180e303c1c3857500aa3acc36f8ed1032516d679f8f39033a068c05386290c3a09ac798805b0c4a19ec2da810f17fe2fe40b48bfd043a172c6078ee30aea391c759853f148516d609a80c900ce08340ce805b00321a3c33d802b01023bdc60486f10dde1e6c3d886e10e520b2410e8055055e172c14680f91e6a28ac2da8a2c9e7f3ce40538f3102ae032409a801917f6310c0408ef71e7e30243778bc102261ec43948bd71e8630fc104828d055d3ce612a8f389e873c540f88c411e8306bc6154f3f9e622fec01580c900ce04d400c867b0cfa045c0ae87050e120a343cd8c3f0db207740ef800900691c16040802b01fe1be637c86f70f621f043778705015a3cf60af8f3b87fa12ec2584f3984a6310a79bc009022e00d279acc6702d230f2799c0190045297e262840914bd3cc60a68eee9e5f016c33d8389071a323465485338a66173a796c70502b93b1633d8ec49e5708446334f2984a63162793c5331e4630c40db8c8e9e4b13141da4f2380b619ec29885ce9e430e4c4ac4c27984e17846144f1f983e391c60e4f1d982a05a46084f1b8bda088a43bc05510ee058a78cc67d1dd13c5e39c82f28e7b1cb439e4f158cf619f40f781dc9e2717842e54f0f8dba0152611c01918262f04033815d00123c3c3844bef98462fba788c28d01fd3c3600c80611e193c3e011879b0d9d3c3601a80231e173b3436b4ef7810202aa77ac48707ae12ac23f4ef189562d4a604c01900ce04e40ae80ab17ab25cc383410f8c5218743898ee5021e1b0413247138d8e1c4c5ea810f0d2618a430e868f0c4e3c2403b802701ce03846048bf717b6099415d8ef518163bc421482fb06223bda778c6930d1e3bc42584ef58d261874347867b0c4e3bd2784cb9b0366069c5fc816717f53c1e378879b0e760bda782c3fd0962302a389c68f05961a4c0428713025e090c5fc867b1e023c0e5db88fc9e0301cc0f980428e2702143148615049619ec4fc46bf8d7e1d4235ec713000e1ddc35e4eff8d1a1ed43e387c49847308c5ee80db1731308e06880cd17392fbe5f78c2301922eba588c68f0d26136430e8627084e19ec5f08c13189a312c20084c316213bf602b80269df70b441794ef98bc6172a362c6c50eb5043e0878eb89def137c25a4ef589861004254842709b22c423b5c7c70ed5043e33d810f04ea2e12087c67b168a1854314861d0d1e19f4139826d0cda21ac4fc845908d6092c59484b116b60254255810f18151ede3dc87b69de71b8c02a4ef189720e6426f47558f8e1d52777c68f058d3bb61aa8c789dd731e41c68c829dd3053415f4ee78d1e0b12772c14b1d113b8e5fe8575180912ce2598b9a9dc3084c3634edf81023b0a76ec39b00b93b161c7838b1d893b6e038804297af015c0214bb797ae3b6c5db811517753b6e08f811717a92f5e5eb8bf702362ef275dcebb17b604dc5ee4ed9826a305409b8e8917f9071e02a81c70e1d3b5e03880269dab19ec62e8e4718b53b4e29181929da31ec43854ecf8e0e3b363d886cc9d9719ec5d48e47174d3afe0158ebe9d833b0400d867b015a0ff40b184bb0962313420484ab188a2d147238575188d3b26064815c9d8f19ec1c683911d8b311c7238c449d87006c02a895701613b060408ebe8e471f443914ebf8d822fea75ec05b057d0dae33d8e4706a22f1c1b58c889d7704e409f8bf69d7319ec5234eb7988e148c6434eb58f821b52759c67b17f630142918e471805383e308868d1c1e1ea2758cc891d2e3272757c4ff1627184458987809d5b1f04387494d929a1c2a74bc3a31d2d3aae09b811700aa00dc754c6db0f7e1b4a753c67d14fd3a1e1ca8e869d4b0e341c88c869d471cf435fc0550d7e1b92750c6df00a93a7e02a82f50dbe1ec439c4e9d803a007c6224e9b85a20bd2743c67b1d0d3a66168840905f13a5e20f84b89d2b15d41688479068d3a4e7238c8c9d1f1bbc0554e6181021b045fe492b810224aa711c001015532ae1ca805c990b255c02a492b925601524b9c7b10ddd255e377894d8f621b7a495c6e11c8602aa3f3c40916111d0e3a18c0b028e2f6a3a1c13f0286)) (q (ReplayFast.packedGroup 6 0x1c0c3778f51095205541c9cec10726032479e8f5a9ea31b7c3d886ef0db61efc3818e95010604d47a88ec91e9f3a5402d867b17e211e41aa8bea9d2b020c7ab8c271e62080c0b786e7026a0064053815107263164641820b00aa1b743e0873f1e9e3a5463c40f581f203d47478155184e3a3c0e2815105de080c0b7861d0c4e10b47be8f8184162f8c6318f7f88122c327bece8f02a21b1c101811301063d5c798816f0dce04d400c80550dbe1ec43778f51022e3de47ad84091ef72f4478081b3186d3de65dc8f0103662f7a7a8c13500323d245ee84091ea13a3e08980831eae309c798820302de1b9c09a801918b2320c60c820b022e01545e286dd17ae1f040ef870f1d1d3dde33e8a6f051a2f8c6318409095d3dd6798820302de1b9c0e64f7380aa1b843cd872b05613dc6613805b0cf60d547b04f6f86ae0d427b5c357075d3d9e5f18bb90bdb17b45eb4f5b8032032405644bf898a29d2041cf31040605bc3738f57026a00646138f2b00aa1b843cd87750dba1f0439f86f70db61efc38186730cfa3d3c7b08f6718ce2e3c62e82d1182a3d6c7b58f5918c611e41a384ad14de040425785710ada12fc145828501063db62038e0e9ed70b4436e87c10e7e1ac47ab86c71e62080c0b786e700ae00640898f01185a0034022835706863da607b80069ecf309c7a78f611e62080c0b786e71eae04d400c8f2b00aa1b743e0870f0dee0a340e681df1ece001416880ff183e044c08b8bd717913d9e6138f4f1ec20a34798820302de1b9c7ab81350032309c79580550dc21e6c39586df0f621ce47b2c2f5055f145c0cb824f055d3d8e31384a90c3a0bbc216867d14de299423c840917d53d86101816f1e623d7e0878ee3181d3d762ba83469eb3080c0b781351eb13d6e101816f182a3cc45fe81350d262f0c098811711ca318c7acc1531d922f8a472c47911c93cae1048f2a9eaf309c177820302de3cc409a801907220e3c1c185b5181e319c0e28ca919423a1c641815317a60a346148bf5022e1c160648704984f1b1c02d867b0b96178c613838907060d546494c278d8e016c33d85cb0bc617442e7851704063c8c798816f0dce04d400c8c27037e319464f820900aa1d3c36f83b10f620d5c39c835105ea0b4464c4f55841230523a7c67b0e9e1d443d8872d0e721b9417a805505a20824783c35518b9309e1018f231e62309c0df8c0c984f1b1c02d867b0b96173c28b82031e4616c41098135037e32040a88155184e2fcc7838ca69ea3033c0564f499d823092783c081003203242048f0701593b162ba8a828a6719ec299434184120a3400281050682074a755c2091e713a967238c969d1f080c0b78c591e621b9c02d867b039e15d47764c69819202043d88e8e97cb032460446bf81923bda2dacea519220e2464d439398fe054c5f342038d1e16d40a882c90d7e304c0338f3117f600ac101813500322f946268ec500aa1b6c3df874b00b619ec1c985cb0ba2178c7928c488d7f1afc1c98be5034606ac6388f13194d305e034806b182e178c6104c3b98e614bc63546bf98d2016c33d83930b9616c45f28f31034606740d58c271e8a30ec63980670bbe1afc1c28c6e8d7f3cc41c98f45005616c402d867b0b96309c101813500321afc7554f4597fe3c4c6064c27984e305a755c05b0cf60e4c2e585d117ca30ec63985df1e4a31ba61dc05b0cf6172c2e786930c4a1874347867d1e26178c29d8c3b09b6327c7238169098a3264632847914cf0a345334c69872616d40a881a318d130ae7238c7684070e4c2da8151185608341018c6998d23c4c0d58c8098570e4c2da8151188608241028c3f18823c4c0b48c53036e30aa1c9c5b502a20e4c357c6af041e084462146af98aa083464143939e9216d40a88be5072631546148c8319521abc4accc6702d2067461e46af9e62303c01581350032256402a86dd0f821c3c37b805b00ae19ec14681cd03be25bc07f8103000a000423c8c9b1c8e0d4464883571d562f4c74386af19410e4e7a485b502a22f94798867b0726313463f8c0b1e3a318c1468f45071a0e44749ce93192d3d1678e8c631e62302c015813500b6006433d80550dba1f0438781d30aea3cde1aa8c969e3b05a40ce8c36872716d40a8868f05923cc402d867b0726043c5fd8f1d06aa3b8a78ecf31171b05a40ce8bf887273d141c98c13033a3c721c9c3931e9204d400c802b00aa3d147a786e10f361dd436d87bf0da63cc433d867d171a3d447aa847918ba077478a81df1e6e2f227aac135095a130c2628f5518b631841868c5e9eab3cc43498f1502d204c447281171ea706745df4f518d26311c61f84791e2a04c45e0811711c92e361c98f49026a006401580551e8a3d3c370879b0eea1b743e0873f0b6a0544312861d0ce619f4177853f1ea22e346218c4708f20b441a38a6f095e12b45a084e70ada0a2c1428407080a12fc7074f51872604d400c802b00aa1b6c3df86d30cf619f42918f5103ba3c540b481df033a3cdc5df4f5198ba11e45a04f4f80b63d3633d83549e8b0e4c7a48135003200ac02a86e10f361cac2da815100b619ec1aa81350cf63ce47a28c789e8f19ec33e8f4718313d2e2ba8a6a9e9316d40a88be51e6219ec33e806700d201840358bf7183230946148c17177a308478a8e87182a3d1e60f828d0aea) (ReplayFast.packedGroup 6 0x3a1c60f820302de30540418c290aea187433d862705de0b4402782ad02a205547a48bdd085a11e43f3404f802e019c0308bbd00d630847438c1f040605bc60a8083185215d40278f310dce30647a3828d184a054c5ee8081068a059c60843458032003435e81d28107005c033805b0cf6305c2e5401784063cc402d867b0106005c6018e470a663d82081cf4318f103de1468104802f005c0418f31040605bc373813500b6006433d867d17ae05540a986b508060dac07b8e47068a040c37b87c10dba1be402a41038202040c040828d17cd0d1602d82030106055435a8f3102de1b9c09a80191d820d1402a436b88062f5c0aa80170106016c33d867d184e17b41b58e470df31bec775436b992230742da8387022e0daa2f6cc270806016c101808317ae055435a8153002e3cc40b786e7026a015c00c867b00aa1b6c36e87bf0f821b2437b870f0e7e1be42f68e471cc20204082828d183231e40648ec91eb939865f38beb06823d722f6cc77051a17b2613c40300b6080c0418bd702aa1ad40a9816f1d82309a201c05b04062f5c299840301ed2f5e00b80831e62080c0b786e7026a016c7838bd70d6a05440e2820b182a2f8c73080c91d1e0404762c6f70f823cb2747c20302de2f5c783805b01061ad40e2820b182a1b1c4b7c11312dd2f5e78382030d8e020c74780171e6205bc3738135003219ec02a86dd0f821bdc39f8eef02a207145eb8101000a02045f48be31c8e3d745f54bd78cf63b1472386c717ae3cc4101816f0dce04d400c80550dba1f0439f86db0f7e1b2400b8f1f17ba307c0678f111eb93c7e33d8e4702263cc4101816f0dce04d400c80550dba1f0439f86db0f7e1b2400b86c7022e3de40648f111eba2f2478081b318653c4600c8ec98006008a762c11301061b1c60e8117178e3c040d98c3097af044c101816f182a25be08b8bc31e0206cc61647118cfa1bee1468a6e8df330a4641872912dd0e4e14681578cf619f4762405397e211e45f540178106080c09a805b0cf6055c0aa8153002e1ad41c986fb01ee391c2998eeb051a1c1437c80528e0b2fd41c68bea8df3006438240f782a605540418f31040605bc3738135003230745f480f70102032437c46fb82de316c2998ec08d6b1ad4104820b18ee14cc64146b582de316462d85331e550e4e00b815702a605540418f31040605bc373813500b6006433d80550dba1f0437b870f01ee391c2998345072603fc04081d30df62fd21c9c157002e0d1436f87b10dde1b6c3df870302aa12a409a80fd051a0e4a1a2c6db0f7e1c0c101816f1eb2305207bcbe918b631dc0408f10802f055c0a983450806005c029cf1f1851005e101816f01063b0402980f902261b1c79886e700b6015c00c8117002e0e1c1c6836b17d62f240648f0117ae30cc0ef800d039a1c443d886cd0045005e08b805301ee03e433d867d12aa25bc5e98381067e0ce40ef81f3194229440e88c3d002e1c443d886b49d833b541c68c66868b055c0aa820302de100c1a28e959e563d421a2c15702aa054c20180f90226020c798820302de1b9c09a8057003219ec02a86db0dba1b7c3df87c10f621c0c37b870f0e7e1bbc61385ed1c8e3a546148ec1183e0d042ba834503a20d5c01981df00922ef274ac0f701f2044c0a98f31040605bc3738135022e3d9c0648f5b07fa12c425d81628bdb044c60e81170bda2f1a613cf31040605bc37381350032015436f87b10dde30545f180c91e523bda201c11301061b1c101805b0cf6173c2998c1d022e2f1c7808f2682af020c3638f31040605bc3738135003203d47478c2702ae3c1c0e2820b00aa1b6c3df87031d2a100c5f88ec91849100e74a820302de020c07a8f31184e055c78381c504161b1c74786e7026a19ec23c8f231c8e307c2018bea9e47020c798820302de1b9c09a8c1d17d2100e06484029d2b3cc4101816f0dce1b1c0418e8f026a006407a8c2702ae3c1c0e2820b00aa1b743e0870f0cf6044c07c8f231d2a3232791c0f902263cc4101816f0dce1b1c0418e8f026a006407a8c2702ae3c1c0e2820b00aa1b7c3d886ef0dba1f04387867b08f23c8c7238c1f022e2f245eb81df1ee93c8e23c80f701f204d402d86930d1e19f460e8be9190e3d6c08b836b09560eac26d8a749e0f080c041805b1e4614cc0df8c8e984f080c36380831d1e05bc6134eab80323dca747c05b0cf63a3c7908c8d1e5e3a92747c67b0b9614cc2f18c8d070a3222613c0f502a2309c1048f310dce04d400c80550dc21e6c3958e8e9d2b30947238117192e2f442ba8bd703be0742747ceab184d255633d8954984f19ec63b8c7f1c8e11e463c40f59daa11e463140839ee203d433e8a6f01ea3a54041813500323a3c61381551d821c145f34c279d2a3d5c6138f31040605bc373813500323cf478380549e7b3a3c79e80811e9d3a3e74a8c2701ee3a3c0aa8f071ef903d607a8e9501063d5c6138f31040605bc373813500323e147c380551f060bbc30e8627085a055c7c081c49f0f3a54798820302de1b9c09a80190db61b743df87c10d921bdc080800101022f7406c80229f0b03d474a80831eae309c798820302de1b9c09a801901fa3cf402a8f071f0705547a8cc590416320a783c20302de3cc402d867b02ae07141058c6308f23c1a79ec083026a1b6c36f87bf0f62))) (q (q (ReplayFast.packedGroup 6 0x3072641cc13187b03640ae4b918dc61ddc3ce86df0f621c2c39c820b002e0064339867d0a460b540c98b91145b093c15f45bb8416005c00c867d189231ec29182bf049e064a1a2c1611839080e2ef861d0cf61f9c72386250a7e00ec0a1802b0cfa0a34104820314fe0ad41a2806b19050d167908eaa856b0e547a64203840601840358344840731541048f2100320154370879b0e560ad207ac39506a900ee33d87e71c8e005c30e867d0c4e00ec101816f01ea316415f824f04ba2f8c2168c15010210245f280f914c9080e35b85df007630443f3820302d216ec1078a2c8b7719ec33e835306ae0d541ca816903ba077c30e8e470c4a14fc79081430056006402a86db0f7e1b4c79c8c3d06de3c542dd4c839892148c6444c11838a320a35bc1a7187d16ee349868f0d2219ec33e837d0bea01042dd80f9150629fc2d98a868b7719ec796403b8fce177c101803b02de03d423984770b7305bc790802b0286006479580550dc21e6c39585b9056305bc79582b08b7305bc790802b0286006479580550dc61ddc3ce86e10f361cac36f87b10e72319c5c7867305160a1416a82b38a2e065c12782b285ab16ec16a85b88407005c02f806900c201ac101805d072a31bc78a8bcc8077177c15686af0c3a19ec3f38e470c4a14fc79081430056006434786910cfa015436d87bf0da61adc60881dd03be05a41aa8353072a0d5c01d80f9150629fc2d98a870bea3c5461e8f39801200e201dc35703be006402a86db0f7e1b4c30e86250a7e1a3c348867b007630f478a80410bea3cb648088fd1e5316cc47c4c3d9ea62f02608c5df1e4200ac0a182ad0d5e006402a86e30eee1e7436f87b10e72187433d87e71c8e189429f847308ee19cc33e80f5171e30fc2918b7914fe16e4145828505ab162400c8f3105ee0b547b646b78056005c33d867d18ce07740ef816906a630f41ab86b7001a00e45e942b584a20ad23f3c5df08f2326c7948c5d04163c840a1802b00321f9c02a8067183d1f9e2ef84791e5231740a18017003219f436f87b10dde1f9c6088c788fcf1b843cd872b0fcd3ca623c85ec98230afc12781a7188e097475f80528fcf326c10581431e71177e33d86f918220e6c3f3867b0b96178c2ef8c71037a329a608c7e7193a30447948c631e4e19ec2e785170fce325c00b867d1e8e31fc15f8f2d1e7a3a6e1c080191d353d1e33d85cf0a2e0e04035802b0032082402a86dd0dbe1f043d886f70e1e1ce41a08f311e7b3234299852f189a06ac6534f3180320bd2794c7e71d1d30463f38c97193a01641d28c8d1e5231fc7478c6318223c9e09b8c24982319f400b82bf0fce325c168838100d6304401580190cf63cb417a85170b8e1744793820118e23cbe2f081bf194d3c9e1c080550db61b743df87c10e961c3c7934f2d849e325c1c0806b0056006439c873b0f621e6c36f86f100aa081c626825d184a1afc0294f298fce0e9464682d100b20e040358c110056006433d81411d1e318c10480550db61b7436f87bf0f821ec43a5870f0e720bd428b85c70ba23c9e1d88357067a0d640e88bd103be011a64cc0550db61efc613c74b07611f9e23c867b0fce0e6c2e585e30bbe3d3463681bd19311f9e33d87e706aa19ec3f385cf0b9611e400b8e590d1e1a442fc8c6d0a62068c62347e798221f9c23c83a50742321c6138f629d0f068c63647e78fce2f261cd867b1e4d1f9e33d86f90fce082474384790286304401580190cf6014c649808100d60e1402a86db0dba1b7c3df87c10f621d2c37b870f0e721c2c07f8bc90b96173c2e885171e3e321c2998c4704b2064a5e4c05917920732743c67b1d0e0e6c793c5cb0bc63cd20ffc6910cf619f40ee805d02d207fa743cc110cf61f9c10486f91d0d3c8e6228f1d834631aa743c479028600ac00c867b192601ac1c280550db61b7c3df87b10e961ce478e85cb0b9e174428b8f1f190e14cc2978e869e3f0e140358019076a12ac17b4f1d805611e4649806b028600641c280550dbe1ec439c86dd0f821c3c37b86db0f7e1b2400b8059074a321c0e68bc901fe001400082f300463c1e1fe80c501792f2608981df00861a4c348867d06f22f240198a549cc3044c02c811700862f22608c0f901fa39846088bf1002e19f47838c7f057e093c5f28c24982319ec37c8c1108f2398407e80f9002e19f40298c79057e093c5f28c1e9cc3005c33e8e611e0e31fc15f825d034e3132783c28d1d93318c747c16f1e3a3132743cc990356311a730cc11002e11e433d8c27074201742e582210d8d309e00b867d18f20afc12e8c1b834e311a0ffc07503fd305e33d86f898230a343f34bd78736189430e867b02de172c2e785df0a751f9e23c867b0d7a1be61d083548d7b31742f6c16f188e05a4027c19d1865005e33d805b1e62005c034806100d6013c5ff8bbb180e3a1c77c8f60880719ec2e5853318d6178c644436b97a23a1c64e434597a63a1c650420398c62f0c62f84791d0e3172041cc570bc6317a027c01700d60184033820302de008433d8c15177a30847438c1f010630a42ba8345183a013c15681511e922f7423c80cf109a0b3e18680ec809f005c0338061177a01ac6108e87183e080c0b78c15010630a42ba867b0cfa3064027828d059e29ac60d833b06e229421a2c01700ce01845de806b1842) (ReplayFast.packedGroup 6 0xabc25a84bb09720ff40ff82090056050400c80550dbe1ec437786dd0f821c3c36d87bf0e960a34254867b177e074c19e820318660b4c61d85c50ba20ecc1e48c719d622fb261dc1a3035630ea619cc911d2e2fd2101c1410056080a169c2af0032015436d87bf0e96005c1698b930d6232425c9c67b0b96178c2f081ab193d0b4e00b82af096a12ec1d742af87460e9c64841cd83fe082401581410032015436f87b10e721b743e0828d007612a400b867318660e4c5c982af09720ff4179870f0dee00ac00282d301fe074c0e6848d055615bc70942af83fe082401581410032015436e87c10e1e30cc1c98c71051a07340ef802b0282006402a86e10f361cac36f87b10e721b743e086f7055e00ac00280ff1cc2307a638cc3303fe082401581410032015436e87c10e1e306c1468209005615d40e94c3383fe082401581410032015436d87bf0e9600ec00b867b1866326c1d385cb179212d42e88c9309760ed2636c5cb0b9e178429d4c3383fe082401581410032015436f87b10e721b743e0870f0dee1b6c3df874b051a00ec1a08c33040a0cf40e94c33802e00646198b8b87320e9c650420580320bcc79d83ae83ff00ec33d8e350076005c1028b8b03fe0e442da838d1d8205bc76381a30d6231b20ffcb8b0422050401d802b002e006402a86df0dc21ec43cd87390dde1cac0ff816f18ba0acc62d8e9707462f8c25c808107fa105405680d118c10ace16882b305f3005c00c8c32856705bc108839918be0acc74d41ff971608440a0803b14f6058417c803b02820844015801900aa1b7c3d886ef03fe2efe00b8019188a3a5c1d18be1097202041fe8415015a034462541ff802e1a4c3478f1d074612e425a81ff06d50be6108814105f23a1c62342f980560be45df8c40986712e41fe82f2977f05a47a042f985a2006402a86df0f621ce400b85231d360be41fe84b90732068c63741618056006402a803b002e19ec33e81691e2a07740ef8bbf0d62058464346b18d261a3c1d184b9096a017420a807b09bd058636e87c10d621b6c3df86d3005600646188bc7001a05825dfc02b0032015436e87c10d621b6c3df86d3177e00340ce8c4717820b446384bbf8dba1f0435886db0f7e1b4c015801918662efc168800918e33da401a4a7b842200ac0a0801900aa1b7c3d88739002e317461f8c3d18b63a5c1d18a7b17c530f600b801905a2148c17c8e9b07fa317c5ebc39909712e2e01d820512b129ee25c808104b20ff4761495998ce05bc4ac8c54840b05040158017003219ec1d384b509762e2c0b785330b96316c5eb85d114f61cd439c87bf0f621d2c36f83b500aa08140414b8b802e0e9c3718c71187a2f5c5c58c3f0346315a5ebce81190e316c1c08bd719113a061778389070631745eb8c9298e308141068c40987b005c37181410056006402a86df0f621ce453d8f23074e12e41fe814100563a5c5c58c3f04062f8a5c5c68f0d2219ec2e585cf0a5e07fc2fc4a7b802e0e9c25c83fd00323bec35e46e3874e177e25c84b50d26189430e868f0cf6172c2e785e30bc214ec1b5c41509bd080e04082591d8500ee33d85df0076080c7238c8d0dc60dac0608c7f1e4e1f9e654820b072200ac00b80190cfa015436f87b10dde069c62682bf049e09743a1cc250d7e2fc2060c36b0056050414680c086d70184035836a818319ec7238ca9191a0e44105801900aa1b6c3df86c90dbe1ec439c870b01821b843cd872b05610abe1578f30818332a41058c8d0722005c00c8c4d0a46064c17a82f7049e096400183fd17e2008c06280c08dc700ec76442038076080c0338c24897f0c3c29b433b8a4629ea101c5df007632a464b838d005603c400b80190cfa080c63f8e8f18c6082c0d38c4d057e093c12e8c2501b21d0c49580528407177c01d8ca9040605bc1c98c628407177c01d8ca9071a00ac0a080190422015436e87c10e1e080c6318575051a074a101c03b189a177c654838d0056050400c821100aa080c0d18c7084071b743e086b10db61efc369803b0056006433d867d1e2a07745e881df0012058679c803506763da201dc7e71722177c790802b028600ec3f382031d563044105801900aa1b7c3d886ef0e721b6c3df874b002e19f415a8161097e31ec15f85bb049e09742e9c0d91dee2fb225fc2b50cf6391c349868f0cfa2a0c25f84778cf60d142d985d2868b006433d8f4882c300ac0a1820b0032015436d87bf0e0611cc23b80f9051e0a1c0b08c3d0b75058600c80550db61efc381867b1c8e0d1400c80550db61efc3a5867b02c2148428f82d50ba70ec41ab835285ab185430e86730d1e19ec2d985d31c1e18cc31b8b851d022bf20b0c01900aa1b6c3df87030dbe1ec439c86e30eee1e7433982d505ee12ac0b08b8a9d57050c015828d002e3aac02f806700d601741ca8c209e9f0f1402e4f4985ee12ac7b583529d573c841048eaa84071f9c1018b9180ce01ac2ddc2b51841080e2ef8f210056050c01d82031822082c00c80550dbe1ec438586db0f7e1d2c30e867b0fce391c312853f0d261a3c33e82b50b762e4453f8a830b663d2425fcc1d09b612fa7a4c5231e4a304a5c8c02b0286082c00c80550db61efc381847308ee03e414782871722320a79ec0d902c516ee2dd8c8897231b6c3df870317220d161a28f2d898a)) (q (ReplayFast.packedGroup 6 0x6402a86e10f361dd401d8f771d1e05a42048bdf033a2f8235ec6df0f621ce436e87c10dee1b6c3df874b0d9205041c1803b0056006433d82f305ee000c0028353004604140808357051a0ebc4ac815b0a46304a16ac3a102820e0c1d5803b00560064349868f0d22136c16a80550412083435e8c4d187e304c78a84c506f22f041ac8aa285ab0e841c18017003218a430e867b0dba1b7c3e087b10dee1ce405582f31e620ff428b85c70bc20b543a6851d189a10245f0474d994e10245f947358c52187416ac263018502ae0a0803b005600141688105051a1af201dc017007602ac02f806700d63084079c39900b902ae36382d501e600ec00b80ab096a12e414786930d1e0dac64446f181023d6a376c4df082a316c5f4820b1dbd1b5600b861d0cfa189c2998c77057e09742e2c44f0851148625a84b90d2618a430e868f0cfa0afc26f841704cd147e63b8e97082a2f9c63e8081027e034402a8957015911ee00b85de87270f041a8433f85a20cee7a68c92839b157c29d40f38d8e0bbc01d8017015612d425c81cd0056006430e867d0c4e03cc7a682d5067630442da834b04160ed402a839318f20cfc64943b581e219f409b8ebb1832097415f439385a20ff400c86df0f623c5a1a5c16f096a12e430e867d0c4e317c62c833f89a60afc12e842886771a4c347867b0b96178c0b042d5815600ec00b84b9096a0eac349868f02c3113c26f40fb870619ec2e585cf0ba2145c16a40f385de02ac0e6803b0056005c00c81ff18220e440b0834b050e1ce43d886df00aa04dc07985bb183d03ce0e682ef015607fc60883910056005c0b0834b003200ec14387390f621b7c02a80f301f604dc39a87bf0da603c4349867b0cfa0cdc19d833f0062002401b833d026222d2143c39105de005c25c83fd00320a1c1688f4d1d6e0bda1a5c20f05f33124147c07b00b90a1e1c882f882c3073417780ab03fe3044143834b003202ac01d801709720ff425a84bb039a0bbc0ff8c11050e0a3c1c8861d0c4a14fc01582f71d4e1cd407d80f90f7e0154381816086970bbc33d83551d6d0b5617b8e2107690a3e1c882ef0cf61b6c36f87bf0f621d2c39c83af05ee0d5c1a58eb6850f073417780ab03fe30441c8803b002e12d425d84b907fa00ac00c82d105e61cd439c87bf0f621c0c3a586df075e0cf471280fb01f201540b0c20f190502ae00b867d039a00ec1d180ab18ee0afc12783a718220dfc0158019183a04dc06c828702de097462d816117d10a1e01d83a30156055e0d38c448157005c33e81cd00760e640558c7b057e093c1d38c1106fe00ac00c8c21026e03640ab816f04ba317c5f68161841624aa0abc0ab00760e6407ec1a7189102ae0e6803b074e3044055820b073e0dfc01580f1002e006433e816101fa31e415f825d049e3aec5f580cf125503f607e81cd00760e9c6088157015503f60b0803b073e073400b867d01f203f41438c79057e093c12e8c1f17ca2faa143c37f0056073401d83a7182202ac105801901f6015436f87b10e721b6c3df874b050e0a3c23d847505a23a6c179851f0a420ff425884bb05aa0ed20b0c03b01560e7c0b08c1b00760e9c0e68157182105860e6803b074e3044055820b073e0dfc0158017003219f407d80f900aa1b6c36f87bf0f621c0c39c870b1906148c74d8193145a31e2055c6c700760e7c1bf8059039a005c00c867d02c205bc62e8c5905a20afc127825d182a3b645f180cf01022f940558113022e1bb43788bc30f7e1e6c022874b0e760d5c1024161839a00ec1d38c11073e0e8c1cc837f00560064312861d0a7e0e4c36a85c502c23c5461f820f187a3b64751416182c204dc5de45c58d261a44018835906f2171236aceb71d4d171633e8a548727073401d83a718220dfc02c802b002e006407d80f90b8a0e4c0b08f15187e083c60a80d9172905860e6803b074e30441cf837f178605845e045c5839a00ec1d38c11073e0dfc62e8c4702c3083c0b0439380120b441ac80370dae1b543d887c10e721d3410241d387320e8c64441cd839a017c00b805d00760e7c0e9433b85de189430e867b0cfa07fc29f8c1f1852304c2ba833a867f305478a8bbc86732f3478a8c5e855f319c78a8bd283ff189430e867b18d9074e0e6806b00c201a401d83991716324c6378bcd1e2a0e4c62f41cd807607341cf8f4c839b050401d8017003207341bf84b9096a0ff425d81d303fe321c74b841517d6325404080d1015a1bb43df870302c6307a0ffc03b03fe07340e9801706fe12d425d84b9051a0504010867b0cfa0e341c08339067e29442e282af0b6a0ecc74b841517931bb43df8c2917de1c0c0b142af8806084c15745c58cf619f400b837f055a18a430e8f350bbe16d46198c551d2e09641358a02855f1a3c348867b0b96173c1e38c890a5e17e20e9c2ef07120e0c2da8bc9192507360ff8209028200ec01580170032015436f87b10dde07340e98393190e3a5c1d18beb097202041fe8415015a034464a41d3839a07fc104802b0282006402a86df0f621bbc36d87bf0e9600ec00b82af09720ff41d98531177e074c1018c871d2e2faa298c017096a12ec33d85330b9e0b4c6358531037a323a1d9c017055e12e41fe8019192230cc20a8081015a034465242d3842619ec20185cb0ba20ed20e9c03b002e) (ReplayFast.packedGroup 6 0xc00581c5034e312415a8c4705a20bd41058eb282af0bdc1d580030c3a18a433e8017057e099c01d86930d1e069c6228c131d2e055a17bc2f7026e069c60942f78016000c0e2803b034e304c06c8287073e311c16882f5041630fc78a8bc1022e308a17ac0031826005c06c800b038a016401d802b003201545ca86dd022e1f045e0873f1e2a3d7461f428798260eac349868f02af136c07ecc4d098a2ce2005c39b01fa0e9c13583a50016055a135c1431e4d002e1cd80030d1e1a4c1d384db0c3a18a433e8017057e099c01d8019034e313460984c501b2212c0b180b70e0e2c143d883ff0d9a312c01180e300162f62101cc1501b7131479e4003807619ec00180db18f6080c1bf82591dd609ac61542038006036c63d803b0056005c00c820318fe30641cc813704b212e4357826b07fa015463b86df1d2e1ec45f386ef0de1080e00180db18f601ec00b814304060172135cc1106d6310a12cc67b1df1080e00180db18f6310c0158019072a0e5c1cd8c7918ee1abc60882d10a463a7a06dc0030076005c314861d0cf6050406d837f040612e425a86e309760a1c16a8e471d2e1054135870505ea3b1c12c8a3085eb00845e483b285ab0dfc00b84b50cf616d41c98c88850f0dfc00b84b50cf60bbc1c885b507263282101c37f0cf6074c7908ca907220e347528a5483a70dfc33d81ff0b96391c2f18c9d0716324a06dc141000600ac00b801905aa074c37186af00aa1b7c3d887390dde0bd41438bbf05aa000c0e981410056006400b86e30d5e015436f87b10e721bbc17a82870db61efc38184b5097612e41fe84a90042080c63884d301b63a5c5ee8bef02c5036e60e8c8b01b6057c0ce8113022e30c47808bc685eb005c25c83fd00320bdc1d941d38076189430e839907460e9c5c581d31256312216ac003002e0b5417c800305aa11ec01d867d05ea1bec33d8e4705de005c387851f0bda3b52387c28f1939147e00b805d01e21a4c03d807306723084098811711c90bd601d80170c4a187429f82f514a911ee33d85cb0bc62e4c62442d5800600ec33e82d50d5e11ec1788397189229bc1468c5f02d2067461a447b828200ac00c80550dc21e6c3ba803b0c4a1874177853f08f631346248c55095e2d041ff851918960c8c629447b80760bd63a6803b0cfa1bec4ac42d58282000c015801907420e6c1d28c9318923224168820d00aa1b7c3d8873905ea013e33d85170a3a171c2f08c9e8007000c027837f07060e1c1c0847b12a9013e0278c43000600ec015801700320b5425c847b07fa1abc608851f06d7189430e82ef12550b5601d802b07460e9c1cf8c77182231e429182d11d36294439b82058f821cfa027c003002e013c1c1838707021b8c4aa404f80060eac00b86930d1e013c25c84b50dc61abc1b5801709720ff4371802b0282006402a86df0f621ce410286dd0f821cfc38786f70db61efc3a584b5097619ec6228c91075e0d5c16a8351190d0b5601d802b12ae0d647ae8bc71e2a316a102c01905ed013e0a08003007600ac00c83a3074e0e7c35780550db61b7436f87bf0f821ec43a5873f0e72013c6228c4718aa0b4439a8204809f00ac0a0801900aa1b743e0873f0e1e1bdc30e83a70c4a0e8c29f839f0076013c643872912ae0d0a027c02b0282006402a86df0f621ce436e87c10dee1b6c3df86c90076005c33e804f051a041453480050002020429182f300463c1c5fa404f8056050400c80550dbe1ec439c895914f6148c0b48e9b009d000e16a83410006069c62143418cf60e141c08e9280070504001803b005600641a086af00aa1b843cd8775034e28b252ac6250c3a19ec33e8c910a7e2d045378b450b660a345a4821f18b50d0601d80170cf619f42e5821f034e1bec61f421f8cf619f40ee821f00b9000e16a803b0056006433d837f068231fc63b81431c8e0e9463c86af1822015436d86dd0f7e1f04369873f14a2000c52a8f4318b1295633d867d1e2a07745e281df06b200e2528cf5d068631641ac8f1517890d061bf82d5007600ac00c814106821abc02a86e10f361dd40d3814106fe28b662684ad098a304a178c03b0cfa3114537828d05e10d060a0837f005619ec33e83a1074a321c622820d00aa1b6c36e87bf0f821b4c37b870f0e7e1ca41a180030682316c78a81dd178e077c01c4729841a0164015835706b22f1c78a8c5b0e52011a4abc14100560d04178cc5b033a05a461842d58076189430e82ef05aa07fc29f82f118861d3460842f185de0b540ff86af070600ac00c814105e2015239acf5d06b20d1e61f8f1517810bc600c838305de07fc36f87b10e720bdc36e87c10e7e1bdc36d87bf0e961b240a0861d0c4a14fc33d873506aa0eac347869309b60e0c177803b00560bc47988eb70a460d1c6268c130b663c9239ac3ab0d1e1a4c26d803b0cfa32a46148959098a299a178c03b00560064001800505a20bc40118101183e056c59942f785de0bcc17b82d11e9a3adc64d42d585de00ec312861d05aa31fc62181430e6a3044495c53f0e9b148c5a04735870600ec01580190cf60e8463c82d10e6a3a6c28b851d0b8e178464047358e6e1ce43e087b10e7e1b7c1a1805506b2081c35ecbc51e2a316216ac38305de0eac015801902820b5435783a900aa1af41fe874d002e1cd23a6c02b0282)))) (q (q (q (ReplayFast.packedGroup 6 0x189c25480f7885a3dfa068c0830006005c33e82bf04ba002c0b7803b005600645f68be3056a082c5f580c180aa0ffc10286dc81570bbc015861d0cf6189c1d3839b01b610b462f8bed06d602042048b0903963b0a041c00b000605bc01d802b003202ac0418e9500aa1b743e0873f01fa03dc0158019000605bc00580ab01063a5406840838426006433d85cb0b9e0964041851718f60cfc1048e9e8157002c001816f0056006405580db1d2a01540608c7b073231fa060c6dd0f821cfc00580db000605bc01d802b05ee03041cc839f17160ffc64940db874e0e6c64e40ab8016000c0b7803b005600640558e9500aa1b743e0873f01b603f662c8c7b18220ad41ff8c7881b700ac00c80d180aa00ec33e86fb0dc21e6c3ba86dd0f821cfc005800302de00ec01586730cf619f44ac8c5f171e12bc15a8a6f168a12b4203840518ba0a2c14285710ada0b441a184911c1d02ae33e839b18f61bec62f400b8006005c0ab80ab0756000c0b7802b002e1a4c347867d00160ab415f824f04ba036c06880fd038a041425c84b507fa1bb2082c02b0032318c0a1820b190903f600b8533191a12e436a84b481b7002c00180170cfa0afc12e80ab0c3a189c177839301a2036c3f384b90b8a12d206dc67b0b9603ec79740d18016000c00b867d057e097412782ad015605bc33d80db182202c672c85ca801702ac001802b002e006400586b500aa1b6c36f87bf0f621d2c37780b101fa034463f86b118ed03460b7803b002e19ec33e810309720ecc7a680d1051a29ac2ba86b1190d03461fe801918b6107c20a8be318c2020406880ac820719ec33e8c8d18c632a4723828d1e96325a07ec5330a623232058c02b003202ac001800b0d6a015436d87bf0e9605bc01d867b01fa02c408140fd8156000c2998f2d05a5002e055800302de00ec0158019001603f474a80550dba1f0439f80f718b230441ff8f4d18f103de36f87b10e721b743e0873f0dee000c0b7803b0056005c00c80c109720ff47a682f30566001407b40c1807600ac6548c6301820ffc64b40fd800605bc07d80fd18fd03ee00b8019097212d41fe84bb01f503f633d8c631e8e3cda005c0ab000605bc01d802b003219ec0058e9500aa1b743e0873f0162316460883ff1dd902c6370879b0eea000c0b7803b05f1002e01d800b183212a417a400b800602ac33d85cf0a2e172c2e8816f0056006433d80b101fa01541aa800a81631d3c79240ab800605bc0158017003219f405582ad057e0ed4127825d016204140e280db0716082c02a86df0f621bbc0a183a304072fa435f8c1c828700643a140db805600640a1820b00aa1b6c36f87bf0f621c0c3778ebf01b5050e00c8203182a2f8c6348706820b00641d383a5191a2fa460e80cf098a3bdc5ea8162816302ac00180170cfa0afc12e824f055a0ed40b7803b005600640a181c5020a0e441cf83930416015436d86dd0dbe1efc3e087b10e061cfc39c86ef01620ff425884bb07fe307c5f580c902c50ffe1688f5c81630bcc00282d101622faa1c9c003002e19f415f825d049e05bc60a8be3019202044b78c0887231f9c631410585de00ec01580190c3a189c2548105085a082c02a86db0f7e1c0c586840901b7036c5ee41438156000c00b867d057e097412783a7028630945f880c90102302408981171ef5050e0558003002e19f415f825d074e0ab41da816f007600ac00c867b020a050c02a836b03962d121b5c67d14dd050e1d080ab0006005c33e82bf04ba0ab41da80190dbe1ec43778143183e2fac0648081081202b20a1c6df0f621ce436e87c10e7e02ac00180170cfa0afc12e8059007600ac00c867b05a23a6c17983430a2e10241ab83590b8e2ee40a0c21d008d0416313861d05de10b41d5868f0d26136c60a8be3098a102458240ab820a02ac0a08143074631da055c105000605bc055803b0cf60dac081cc5918ee3044723810286d7000c0b780ab1d2a00ac00c80550dc21e6c3ba8105007619f41b586fb0717318c1d18c5a86d705bc17cc67d14de12b414684c5182904160018017020a055e0a083b4820b000c0b780ab1d2a00ec015801900aa055c36e87c10e7e041463f8c11073e31e41688a50820b000c0b780ab1d2a00ac00c80550dc21e6c39586df0f621ce436e87c10dee055c01d82f7051a04140028f6485ef05bc631839f05671b843cd872b0dbe1ec439c816f12b20acc62e41578156000c0ab81b302ce30ba0abc02b0032015401d867d0df61b843cd8775000600ec25784ad080a12f42dc40ab800605bc01d867d074e0e940a180ab18ee1bec62d41438282050c63f40ab874e000c0b7802b0032055c02a80ab005600640ab8055074e000c0b7803b01fa0bd61d586930d1e131426d8b3882af000c0b7867b0742002c28b85c70bc2055c0e981bf1901074e01d871082af19ec1d0800b0a2e171c2f081bf18c903f67aa8c18815731fc1048c6280171b7c3d887390dba1f0437b8e9b1e6202ac63c4003802e18a430e867d00060afc133800b06fe03f40ab81ff1d2e074a0abc1c51e420e441c68eb1056a16d474b8c9681fb0dfc1d583830a420d02005c017001603f40d382f881fb002c001801700761a4c34783ab0a42136c0d380fd1825002e0ab800b026e09ac1cc8c208017055c00581a718920e5c622400b82ae) (ReplayFast.packedGroup 6 0x1e6c3754023874e07fa001c6c7002e19f408880170076002c5c8804d056a19f415f825d049e05bc33d8e470006043c00c8c030dce2ff45ed80ab019e008c02a820b039602c4607402380321b6c36f87bf0f621b243778e23004500ee00b867d00760444027403b8016013400b867d057e09740b780af0cfa020c00b8003021e19ec01d8bfd0402072c5ff80d1016302c46038bf717b61a4c30e868f0cfa189c1d383a5181610b426d8a5f180502be060800b009a005c33e82bf04ba05bc0018c0500761b9c5ed80cf015e06e45ff40af802e002c33e82bf049e000c00c80d117ee301c1c080550db61b7c3df87b10e061bbc0b180af0976131478240519dca099c78c404f80ce000c5fb404d8016000c00b86290c3a19f415f82671dca069c5fd4039809e2fd2006c3c909bd002e7738003002e19f4028800b002e19ec006803902de3a241aa803a8073003433d8355007100ee0018f5e801b003401d800b02de0304001810f180e303c15a8ee28077000c006804d002e19f401d8111180e0e5c601404d8006005c33e8399028500ee30e800b0c4a0bbc29f800d0006189c01c82b51942301c6248c9d0a463b945f6842d08122c8a01cc00b002e19f40888003021e303c5fd8b8d1dc500360058003002e19f401d80db009a00e40b78f2b001903de17e83a88073000c01d80db009a002c357803881b7005c35881028073005c33e800d822201ac1bf8003021e006433d867d1806303c7238ee3180a05a478a81dd005e2fe45dd81df00aa00341ac8ea9007100ee005803b018319f4041c0170221013e2ba8be2807701ac1bf8003021e00643398b89181e084401d816f0dce2ff477185730ade0e7c0268c0b00aa1b6c36f86e10f7e1ec43cd874b0e721cac3ba8477056212b42578283051212f420384051c1d00ee0018c0f05de043c312861d0a7e2fec291804f1dc60e7c01d8b40809f000c5c6403b8006303c5fd852305de1874312853f042201ac1d5837f003201341d48c0b0fe2015436d86df0f7e1ec43a587390689002e00180170cfa014433d800b0b96005c72c400b809e0344001861d0c4e0e9c1d2803b0016301c06d8ee501ee2fb201dc3a50205002e00183a7074a0e84027861d0c4e002c6028c971dca03dc5f5400b802e19f4088808302de000c1d3804d06fe016406881450cf62ff4104803b00160d5c1ac8517177605042e340838742030400b867d0222000c1d3804d06fe03440a2867b17f6083400585170a3a171c2f08c0c809f000c00b867d009e01460888c00809f034400180170cfa050c06881450106000c00b867d00a2013c29980fc809f19ec0688145010607fc72380510b96013c104802d0006005c00c85df009a0d0402a86db0f7e1d2c60d85d101a20514001810f067a0ec2028c67b01a2051404185cb0ba2173c28b804f041200b40018019070603ec026805500a21b6c36f87bf0f621d2c39c8f1f07623dbc64b414580ce01ac610408380060e9c02683a507420dfc027820901a2005c33e81030106050e0888c068107000c00b867d00a2020a027c0d10006005c33e804f02de04445fe41058d661b22068c39b04b1013e00b867b009e172c10f86b6809f041400183a1074e0e94068810301820134106804e820b01840358338809f00bc1bf80030032015436f87b10e72014460380db009e3b9474c8bec8207000c00b867d01fb044460140d18006005c33e811117f5030600180170cfa020e0888c0480a3000c087833d007501360a2814917e23b94605403b805e006433d800b00aa145c36d85c70f7e1744613400b803200bc7518e9a80071b1c005800300d601840338051009a017c01d802b002e006433e85bb057e308460f8bbd049e3c5402e8c15072e0e6c60e81c507fe1d043d886ef034e304c12e8ebf17b9002e001800b00ce3062034c523167d002e0e9803b000601a4030806b018203f40818c7518ae05bc620800b18d6020c5a0851b01a1020e001806902060304035803b00c203f462b816f0016020c63541038006018403386bd020605bc60a4103800601841a380c1055e005c02f805d0076000c034806100d6030407e86250c3a0e5c29f874d05e103f633e8c6f18f61bec19c40d1861e31ca060c0c10736096477340c1800601ac030806918de31ec0e983388107189430e84be80170bbc30e86250a7e31043a68c7480071b1c00b8213000605bc005837f010602ac20180c118220e34147833a81833c8401d801702061ac416a40ab81060dfc177838906760ad412c85b481070dfc1c18387070225542998f4d190d002e001801702ae002c001816f042600ac00b80190cfa020c06882bf049e09740558403038a030410580550dbe1ec4377828f0209030600b80fc815700ac00c80c10156082c02a86df0f621bbc08283970405041600c85d318410346041800b000605bc01d801701a2041438880fc820b0a3c63d40fd851e317a068c0c10e2231ec1cb8c76815702ac65083971921030662f839718b502ae1cd83a51911020e005800302de00ec01580170cfa0bbc04182ad057e093c12e80ab01820714068808101fa0e4425c834b07fa082c76140c18cf6172c12c85e1037e327a055c0830006005c33e82bf04ba093c005816f007600ac00c80ab038a034407e839107320e7c62f8c930416030207ec2ef0c3a)) (q (ReplayFast.packedGroup 6 0x18dc1f144058c6a1412201c63509f90ffe31a84fe804718ec01143fb8f721eb21fcc7b90f210fde3dc876287eb1ee43c242b58f8e0ad21f9c7c70e2d0ed63e386fc87671ec4374428b8f7e0a2a1d8c72f0e4d0e4e397872087231cbc38d438b8efe1df21c0c77f0ee10dae3bf876486971dfc3ad43478efe1d221a2c77f0e010d0e3d3879886831e9c3a3433f8f4e1e1a14dc7d105350cee3e8879286731f443c643258e5a1e7a187c72d0ecd0be6396875085ef1ddc3ce42f58f361c22178c7c10e650b563e7868c85a71f3434642b58f8a1a32159c7c30d190ac63e5868c855f1f24346429d8f5e184214dc7a90c21001e35c800685171ab4003404d826e0132144c6771de90a1e32887bc850b18ec33842838c7638b2135c63b1c5d096631e850e84af19ec2bf424d8cfa0a72125c63b0cd1092631f83f4843f19ec2c142118c7a1432106c63d0a29082631e8510840b18f428942038c7e0fea100c63f07ed074e31f83f283a318fc1fc41cb8cf616020e3c67b0b09071633d857c82af190412541458c8209320a1c63b0cd5050631d866e820719f414d4013866e004a001c0031d9504063288e6481ff190472040f380062ed206dc003175d03460018baa8183000c5d440b180062e92055c0031745020e0018ba080ab000c5ce405380062e62028c00317650136015807f022a03fa01cc7a70e31008e22a86530cd1004e77786290c3a014434980391e2a04c400981010e25004e77780230cfa0afc02d867b00723a4410e85cb005e04d40a8815502d23c540ef80130156071402680f28027000c0098b98809b3bbc33e8023057e016c33d80391d2208742e581c51e2a05a40aa8151000612cc06080ab010601545fd825517b500e60118039009a014c777867d057e054433d8a2b00d2055406880ab167e06445888287064a3122055c6250c3a14dc18a853e80d3000c5cc82551741014e01c87131dde19f401182bf02a2055400186930c2a1874347867b0966014c23c8c25189a032c12a8823140603e4453812f012a039c4c7866d04f62912026c0390e26008c349867b02622d14777867d057e05540a8867b00a611e46268141016100e6777867d00460afc0aa8151026a01340348039015603447af40399dde008c33e82bf026a0544026806902aa1a4c30e86271dae040c09780e7084e03440e2803901b615d461f8c6104aa100451040d19dde19f415f805b126e1a4c348867b01a207fc2e5830b043a050a081c67d057e016c49b867b1e02010c10e85cb038a15d461f819b185902ae23c8c4d01b63c4c0d48ca680d33bbc33e8023057e084c0348bfb1ebe06a47a2406980461a4c777813100d219f415f813502a2013402d867b015615d412b85cb043a040a055c0ab18290506612811717a1040e1b581c912b901a6777867d057e05540a886930d220cf40298479184a313406d8bd104aa034408b8379114101360018b99174209540a240238d261854314861d0d1e19ec133804d00ee008c0b48f150262002c01380c1176e039433688fd0c5218541248069067a222413d88c880d3223c13d88e280ab11e4626819b186d008e026861d0c52099c02a802300d1040633d8b451c4a19ec07c88fc80d31a4c09880770cf6002c781405580ee187431482670d260154021800b025d0156314862503e605e2011ceef0c3a18a413381510d261894348813100aa3a5c011853f038a3d7c2ba8c3f182a2f0c62d81170a46237c027833d06f2231202ac6930262013403b861d0c52099c347869100aa2fdc6058f5f177603441bc8c0709b613141ac88c100162eda02aceef04d6013403b861d0c52099c0a8802f00ba0dfc0348c13184a30545de801d040e11e42ba825701a20e940818c21183a01541ac82d10dca0d0c396874480d33bbc135804d0c3a18a4133815100d20402079c0f316910406777861d0c52099c0a8804d00ee01743498131005e19f4055857504ae03441d281031d3a002c5db88ad03962e540628e4881571a4c3488c3f1786045c0d48c65064e317c1bc8359117d01a603b826b005e11e46268c6317a20074103811700c62e540628026809b000c5d0804d02d2066c5cf404d80062e8400e8b9b1dde2e7409b861d0c52099c0a8824f005e2e8c1038157020201cc0a0805d038a0dfc026804f0d62005c5d38055129a3b4a026ceef038a000c5d086250c3a19ec259804d01562e9c29f8068809b000c5d88b9d0d261a3c33d8bab09b60132080c003173a2e6c34986910cf604c45cb8101022e12cc0278bab06f20d64463415780062e6c5ce8137028905261e183728203000c5ce87130d2619ec0988b97022e2382009c00317362e742598b9f172e0204009811700c600d408086d30f7e1bd20a2c00317422e8c103857502822ed2060c6930d2203041bc40db81b6318a0a1c373008d0506017801d000603445d580170702015436f87b10e16064c001867b0a2e171c2e785e1074a2ecc28e8ba6821f0bfc2144103820630840328bbc820701bc0318bcc81fb071c0e840fb874614fa079c5b31681036e2ba8ca881830c6c1bd40b184aa229a057c46909bd020e0418eb90b66292a055c07b072e0172041c67b1452290419e8a0a809f01ec079404d898a2cd200bc003173a01bc5d5400b81c2009a001c0c10016013400b867d057e097475d80028077) (ReplayFast.packedGroup 6 0x1a940a149578d4a11947354955895623924a6c55b042124de32684e71c1d24ae6be82551b7d23ae35282c691cb02a46b780d91991237e68b82551a55231e11182ca918b1ddc26548bf8e021d02456c4550df9229e2338e6a88a3114437e4879857e0b1a425c34b07c51f9e1a5829c8fa30cf47004379894a0de23e7c46304911f363168e448f97195c08742f785ee3bca3e4cd47022e34423e3c4e507fd1f162a883fe8f8710fc3e0c3d507c91efe1e9843507c91d761c9875c8f7b0ac436185d48f730d0c24046b78d6e1202148c67905460a423d8c67905691e6634c82c68e471e643918d4b0236348a3ccc7991b151ebe34e81308d8b1b141f247ad8d860ac23d4c43d07aa1ae635c82ae8f4f1c041f1479f8c66198c3da879d8f060ad430283fe8f37194c22c8e6c8f33350c08f8d1c8e47045408b8d148523163c0e482b30e460a420bac17502ee18c23c9c6950d1e08e43188177053d1e4603d83ce8f1b1e3426084c71b351e366f184c51b311e1e03981ef008d1e163c28cfd034e36ea3c2c1bb034206e467a477f8b221d1a3bec4e5039d0416082801e8eef0e2c16947758b42095a3b8c0590b951d9e10d85ad007e07ea3b2c14b01851d8e0fb875b80e6011a3a7c2b7046a040a3a4c4a5008204ca399c7330aaa15444f6473393f6154c4f5472f8e5e195439947458e960b2a397c72f0e7311b4135473593520a9c499472f8e9e1a941638655057e055439c80970e8a1cbc39a80850ca615a42b38a6514ea29744d48a7903021d223a7c7450e9e1d4615488ba8e9f1d1439789a8850b11ac14247458e5e0a941508745012e22723a6c49b0e1d1d2e02784de8e8b1cbc15082a5113a1cd439786a50542021432a82c705960afc02d81550e72265415082a3123608ac10986a50ca6194410e85cd13ae190c4f389cd0e8a139c34586890c3e184c30e874113f227f43ac87530b4607142a586c30ed21a7c19b85db094a38041d68aa88e8b1a2c342868307a60a6c3a9874113cd1cfe34584311ced1cbe39f82ab054a24cc32987350132188c72286a50e7e0a943978a5d02f6062c16580850d1208743a48a610a8e1d143a347498d161a243a08a8714f21d642a8833f0e8f138c1ff47458d161e241a58a650e830f4c21883e48e5f195439f82a50d4a0b1c15f815502a21cbc53a473f8d4a188c722817b01321cb439a80850caa194c32182c705960afc0aa81510e5e22ec15188d90e82233c452887907a608ac0c5821d11ce23ac2a5873e8e831d0446b474386721e023a0c2a30d161a1434183d30862220c45583e5031608ac3a988f309c60a6a397c46b0e5e0a1239fc6890d0a1a0c2718eae8e6b19443118735054a1cfc39688f88e7f0a844fa473988d61cde24f84d88e6b194453f47338d4a0b1c15f815108da03aa397c4dd064e03b2396c09502ad1cae04c81568e53126c34f4727893619a2390c49b03a51c6e35081428e330b9c10843b5876a1de238bc62b04211c4e352869e8e23167434f470f89be1364165804f058d1c2e350869e8e1316942fc470585621b0c2ed470380ea011a380c34b05a51bf63298e6a8df7121c26546f78d56137a37ac7550f06100c30583e28de3159410846ef8462055a376c2eb03a110b605b865b08591bae32d82648dd30f6410046e785d2080a006c6a700191b96158834309051b8e22d81d28dc30bac10246df8cb602dc13246dd8d561b6e320869e8db31a9c34f46d589da0712369c6ab058d0d161a282d28d9b115c21346c98ef21322363c65b016e113421346bf805600bc35983d50d7b1db435cc75707c90d8e1d6859306c51ade19d82b28d6b184c34f46b389121852358c21d05951abe0ec82568d5b0acc114872305291a3677f86628ce708c4081467184520a52337c09b028919b63db87968cd7139424146698d561a7a30ac3d5083d0a6614c8ee88c23395c02e45ef9d6a1cda2f6c49f026504160828f328bd7052c08445e9831a026c17644dd88d2135e26e869909ad15be11182c10add105e05d80c3082e03ba2f2c18d0bbf08cc0ab45d385ca0dca2e2c22f1c8916ee11185b98d520b1a2dac3a3060516160a8805c86bf00241af8f330b073c2c01b45818b42087a2bfc4ed042115f62f082228af70ca4075457982ba1c1c7668f328aef17bc2f4869e8ae701840048f328ae3082c750456f8b4e1a7a27fc2b900b900d627f8034809f0554027456d82aa38c2299c2c10d3d14c622483d91d051486166801e8a3f16fc02e451782a23b7228ac3a70b99144e12f825b0c610ece01a809307661b5a288c59d043d143e1af80368a1b128412445058bd6179434f415f898610040af8bd5003500ee34b82ca800f00ec0034397872e0c0a281c3c90bf114061e185f886d70dac14e44ff8db20bd40ae437180ea0dc402344fd8b4607ea269c6a11c4d12fe169838b099109a61a382d284c309843118268897b00a478644b38d5239a2257c1391eb512b631d8e28890719d42bd44818cea15e223fc6750aed11f633b848088f719dc23e42f38c6a14020e7c6350a05064e01681ce806b00a401a401f803e0bca056c01d0325006e00d80ac806f00a401b4477875a37fa122c63904890fa631b83e887cf18dc1f343e58c6e0f92148c6790521107e33b8482882b19dc23f44078cee380a14ac67905290a4e33c829287c7))) (q (q (ReplayFast.packedGroup 6 0x322e4f98c89878639ca643c3c30be132162af85f098bf318c4fa436189ca0cfc1a08343148a0d8462f847e990716c42f84c8196061d3c63fc271143d31f61fa83ff0a8225621b2c6a90be10406217810083cb0b742c6863705a60abc356834707ea0d940f28bae98871aa46214c7b832234ba63cc6a10ac617c263bc55718b6059c29c4c75886610f4587460f8c6e060c62482450c1e19841f24c678b16319a639c58f0b1a2422638c3c90be131be155891a98db25e4523818318d7089c1224c69846a0adc1264ab1956216642cb89389563259c2cd8ab098cf163c2c689349183159412c48bd9182319c45e8491119d319e24984991519230624a848f092e2302632c8d509322a52630c7890f160e4c1a58c610489318e2a28a6098c3183c1f34c5f8b620eac62ec5410be1316e275855704b1316613d8b8498af1a842b48e268dcb163437247018e020fa262ac4570845314e32b8534989b0e741a74c4b87aa0f4c5834c498cea13942c58c479c760ffa40ac67509ca162c40a4c458742310e2b285f0983f195c29f466d945219b460f4c41903a09dc4ca4c3f86aa0e541be4c3d8c6618d44f64c3b8f36391c73c842506aa016c05d46c98ed61b2261bc27f103930d653089f498670f4c1fd466b8b1619aa618c0b7177d30be07886b2916b0a944d44897916a225a616c653084530ae0cd852698530f9c613c34b0f1130960bb8c2382d20962610c3a11ce5307e2a48a60983b0b9c4a64c1b84ca30660a5810a982f183c1f24c158a9e175a609cc0307c930461548902981f0e842e54c058ab213ac6024b8d8ab22e32606c70107cd302e15488f88dcb139c3724c098ab225ba2dbc4ab0b6d301e2b38210857b0af41324c058ca214d25ffcbff0655300e047808d0ffd30061ea86b31cce0f8a5ffc32f08da009a385c63b0e152ff635384da973708741aa83b907422e6a5fdc0c301d91c4e31d871297f3089c49b4bf78d520b125fac5b315ed2fce0b4820497e3198c32389d697df23fc0478afe97db18cc31b89ca97d713ac2ad8258934b08745cd48af85420aa445746e58cea1b9245ac2a1055222d244cc899054a26925f4c58916dd2f9e3da866297cb023c47d475185421d425f0c0eb063e03a2186c323061920ce1a58740861b0c3429c478d886e20ca356c6750b161ab2263c2a1098d1ab627286e4898f19e435644c1970216445b543e1885e2f8426084c70f1a0f846a74be197c237842618d9693ab19244ca4893933e0a9444949a3887a10c44ea489793460a9444b4be38cea27e25f0c3e11ad2130c6a649e997c227a42c489ea97c316442c589f694d3127c53442198cfa086220bc153082d057e09e815e864b01ac19247c58b221f125d7c58b175d049e152812686df123c1b747c389121f0a52fc63f14bd143e032850e97bf01ec78d45038d4e140a280c5a70a010d7e032835e897b002425e46e389361b8a5cbc14f172d2f760a7810a960b12945824bdb8d521ac23bec58b0ef928a62c48a288eff150c3bf4741891e1d0235fc4890d7d12b635184ac8fe300ac33d802f180a391c601802d17fa05bc5fd8c17181e189430e87f08ce30a8433846d58b3e1b52228c6a308a12f66317829e8ce300ac01686708fe3148c29f87f097ab0eb426441e9830607a25e9c45b09bd2f463b4841e979b08d41314bc9811a1efa3e2c1810f892f1e10982ca978b11240e94bc383a618841254bc18f42175a5dfc45708492ef62a3817f0b321d1a5ddc59108052ee6276859f04b12ede3178266976b08c41264bb3874e2ec60aa84b494cb23641528a64975f0b743be4bab97562ebc2c9859115612ebe5d58b690b2e2b025d5c5890b1a162c5594ba985520aac48c4ba78c96191c5bf4ba58cb213ac29a4ba395ea0b7455e4ba180e20112093c48d024d2e7e2798630973b209440e827110dd2e6e35485f497330a7c15f4b97873e12d25cacb9510e2060443d4b9582fa05fc44946178c3e185c312862b02e110d621a843908762b9a5c9c59708052e4624483d507c51dde3bb84ce806b018c01a4b8f87b618c20a3c1470812006a5c6c4eb0421030600980c0971712243e04b8989ca162c1ff4b3f89d60962599c62b0c3e10a22fbc5f719e92c463208e169613138c201453d8d52299a29cc53d0c3e14e2376c3d909421bb2582c5ad00820df2365c6cb197232b408b8cb68d971b2c658811b19991b2e08f8115195d17be2d2821085e3003c79982e305e21b2a01bc5ef006d29ee329895894eb0f4c1f14a6b9a0e069c6e741998332067467d40d381a6330a39dc0cb1969031e66180c71971035e06c80d7019e34e22dbc48f0b6d1c5632a89588bef066467e45f389d614ea2dbc3d306de397c72a436f811a1d02192c6cf0e763c4400f42f786de0d3210cc0431c2e011a056c207015908562f986970bed064e0178575042a064c38a8ead064a3c3c10c85b6842b085c10a82f70b6d29a60888130902b0ac41a1847e8ff7205453487fb011a2342534c089011e20da40ac8151126022c4e14a678cfa1a7a530c6450cc5297e1ec8a558cb618c21cbc331072e0cd2528c4611d05291627284029483127c26d42c98d2e0b22516c04702612536275894c88ef0ac41a0836684d312441348476945316cc273847e944316b402081fa941702140a24a0387ea1e8a4b7c65112b3) (ReplayFast.packedGroup 6 0x23845a18c8b180e074c27786670421301e3158c0696d303c4634496796d216542c88966998719dc16983811c022ca25b4cb690b3225d2470c493090e238265bc097040532a64bc859916d921fe15482a710fd30b62258c2c994b329424584871559329659b8491154d183672d860d0489323e153897e991b0a9c4404c899922040a5e8c67505662f445a54c83844e2932640c659173d31e6039804298ab315459b848d11d93156243849311c530864d8848b13b104061a98a1302012ff64ee848713cd2e6e09481d0911f223c448848d13b1223e2438493111d1be637c848709222aa2509c63f0b4e128429e46f9955e122c59c468d8c661a320e7ce5b07ea091437c81ce8aaf16942758557042123be3228abe9187195c31846f985ae02140e8455d8aba232424888ec8abb12642498aac87730ee4248849311850ee6555849911cd0db61b68aaf093223ba1b6c4910926232a1b4c3691362126444843698922124c444410182022bf41b683530b4e0ee450983530b4e0db435081010cfa2ff438983691736157437c85f0973719f42d3871306d212145cd83a10b9d2e6e35085f10a821c6a509cb9b06a51c6e31c8aef08fe252a309c5690e350db608086130c7a169429e835306da273459a8c808c2704041a98bfd16061be407a8612919f0ae408146138b4e1aa45cd87a9020217c42a088cf090a14f43098c9d04e2284c2438a14919f308413888ce984308d43a78c69056e05bc1aa805b0216322c30982629737169c5cd4bfd820227325fccc7f1399233e31c8a1708fe247a466c8cd090e123446748cd95ae124c46649a589122692522ca451097212c3c44bf387aa2c2e1e98b0a91b7125c46d4aa5894a39f24d2c2dd1801205624484951549040608085a706a50f1e5088bf9157d0d861388a3e82030d841e381010d4218ec47e8c8b17f90f1e0808361102a1a9c1e38a4111f920561b08101134a205431e83530d52322c47e4b3589de2fca40ace47066e20543548b350c6e2d145b689f912f22e145ad88fd0cee0f541538599087a386464582d30c260d2c1c083e51c0202345948c5510d520565588b35168a2db44fc8979170a2d6c562867707aa0a9c21e8814966b12242478b34981b165c40ac2dd0f4d0d861b0810118420ee440a87a906a50ee61aa835307720e8463c48158d4218ec6068c8b102a0da429e48db8912123c46d4815866e23cc350889d0c6e310c4418c89054e15046418814991719f470b4c2186c22e6c606c6a117fb0d441ca8c2086c30d845fe863d06a6127429e4bfd86c20f1c08089a517fa30321e3c395078d2ff6645849d17f9322e1a883a10d4e17c42a08c8b091212545544c8b8d4e18dc5208c8991e611fc4414c0d86c21ea41b086a702020d441ca8a4111390d866068360990f03c40e1829e98df0f543d34361820226941b0492184e2248262cc2dd0de90d863548637066e310c1b0827b16e625fc153847f18b220542a085b1190d317e13889288cd703c4097447f854e31ba1b0cc430d520cdc44e8ca913de27744ff89e709ca0f5421e83611376394c252853d0c3619ac3b6876f0f6e0d0c631847f13ea16c4642466b887a277472383370d66380407889d71cae0a7c12681c302de0ae402e866b07421e5c60f87b718bd0d8616e83610eb20f8a62ec23f1c1d31665b9897f03ca2b22622c489091e2762551c489092a123c5514c438912123c59c4101820230361aa835307720e84621460f98b227e2080c9a50202125c31b89f9011e0aa43078caf0e3f2d145b6897918da19dc38f460f93f20aa404784970c6e2d145b6860f12f22e1433b83d50f5216646458b5a878f0f1c1a849a597362692307c4970c6e2d145b689f9158a19dc1ea808f0b2e0b7460644d59252254c054880a820313541a98b9b0d52183c62282a9011e19d424b86370cfa0cdc62e858f055e0acc3ab833b078632242d8881508fe2dcc30584e707ca04045b34c898c6e19d42c782af1cb61aa42f8854119122dcc657817d18d628fa62ec6a90c6e0cdc4b6897f102a1c4c2d8836918ba3222307c7a90d52311430747a9893a3292307c3370552023c33a84970c6e1ea42c782af0566396c3ab876904e2183c51f8b3d185f30bc63447a98cea18dc4b6895d12ca162c3d44c8b887a1ae2644c6371892060c6444c6f830631224d2c35107420e544d2498d8116207226ac4970cfa13541a98b9b1916323c63786a90cea18dc19b82af102a0fd42d8898d177a3232647c4d506a627bc31e853d06aa0da41d08c7913fd322e354858f195224642b1871306aa0da41d085f0931b321464544d5892e0cdc3548353173632dc6618c6f0c6e205464785b1190a18dc33a82af0f6e13544c6849d087a279a661c3530d5227bc622c63d0a7a0d541b48c44996f163c48d41e58cea079265ac1c30cd532c61e484dc995f08d43a782b70caa05bc1314cad8caa098a0f2c49503c9229624788a49953162c2c7891093c310f44f04ca789de0962652c3c717f932863168e4a993f196413347a78c6e1e9a64dc63719360b4a64ec74f056e324238fc5990e3d305e60b824499370d2c5e44c89991225fa64bce59059513564c6842f087a279c1e384d4931b318c13a898c992b0f1c2f84c938cae0bfc2114c9182de2f32647c6370d5a070c3a74c8587863212646cc891231)) (q (ReplayFast.packedGroup 6 0x18ac31786e11943392c0948bc4883f16a41c584a30406074421783d10c5618bc60386e10422392c2a0832301e20dcc19b818913fe2ff461a87b513ba1dac20f4c6b8b4a15942778210987f166c4da49af8922121c4d7495b92b60a244a84c098cee19d45a14bc5987e0dea5e1c6470c92288a515c675144e322450482b30ed2381240fc271103d0e2e174838a92fb12c41ec8e3311fb18f433e823909de18c21c5c38b096221361ec84a3178914162328e26875711842b38bc2871723f41c583ab08e20bac282447188e216342c7893e88e325e42cd8ac4875728ac2c7858912f90e2e23882e904f60eac37c838b16961bb44278caf04de28c2376c4a310990e2e31c84a3071610bc0e9820307b2025c3768c09054e254c21c880a981310bc0e983d90c560f4433b82b30ed230246508b2f1c0a03c472685670411302625584391c2a20c2376cb29087221aa1c5c4a30dda0e2c153897912fe25f449f844b075a0cf463f895287171bb433b863909460ac41698343071631ac6618ca1067a341c2258b2d145230245914d07970e2cbc5148e3916fe21bc4ba826f1499330e33b82b30ed20abc1fb84a3095638041eb8289067a03c4634812f1422025c72a883099432b242258aa098d72e145c18ac508960eb459484ab09911bb633b8639094619f42d28c6f0dda2b245c282b3067a1da47008b2f0ccf0f645e243ab84f623f4251867d0b520dec33383ab0ddb0a9c389897e8757121c33b85a9094618e433e82d505a60e4c1c583ab09561c4c59784ef166a1bb43708a4d010a05ec6354667980a16a425186671695324613e880a98ff12ac3648e00973b09f45ce4939927216342c7858912752f36683858f0b1225ea5cdcb9b0b1a163c49e4b9b92ee166c561466789de199c37081291c990eae25185a91ca20dec1d584c9085e074c101862b0c5e04a472586e0971b128c04b846304051566634874f01e205bc1448bcd0cb6196458e45058b4a128c31e867d1ca20dec2828211041a18ac3168b9b1c9511c61748b5b12ca163c1538675167223f431c84a30cfa09ec5b08c6f16be11c437c8aaf05620cf41a18a2916ae15643288b8d0d2e050a238c67d094631bc5af8b5b12ca163c33a85a9180a39441bd8b8d0cce0eac2e38b57025216cc2384c6f8b4a1c2a2eac2b7179911c623882b10d8617542a08475842232841064473980e171a238c4711bea11cc6c8447188e211d46c9466784060744333871697971a5c163444b87b2112c0e94b6985d2155a47ec8fd073e2e5c25a81551cb923f611d8bca84332f2c4a582190b1e0a9c5e586750c72040419b8e4715d22da45808adf090e0ac41a18a2911fa2bda5b4c10104322f2c574858f054e19d431c833716022b7c581848705620acc1a187691452380457b8ad509d6195c63f863d0cfa0cdc11a863107a22da420f4c078b523072602c63d0b52322a5e5cc0517960d4a602cc0512fe30bc62f4c0598de391c10c86750c72040419b82a70b1e330c6038bcb06a20e8460286f905620acc1a1876919212f2e251863d0cfa16a417584ef0d3e084433380f503a6080c1be81291795330e10c8c6f185e163c15386750c720cdc68882b105aa0acc1a183930ed234547008cc29a2b040419b8d1514520d4c33e85a905d613bc102817b1a2e089c1228271010a1bb45974d178c7a289452183d90cae38da68aca4b170e2cb413b8e3910d934462438cc3969632de1388a30992332445148b411c022c8a648cb491c022cb2637c4a30cfa31bc38985a906a53226513848b141131be6178c6d96c209c451b481f84fa207a617c35305d616a459acb350e9d23f66078c0490ff08d4644484d88ca32da38fc2b704d31d3c32d8c908433040410c8269109a2bf45ad848f10fe259c31c833711fa30ec04782b3168a1c7c3b48c2e987719dc5a2484d84322d6c57e8c3b185a09a44268b6d05ba2b1261dcc2d094a0cdc080821904d2259c5ad8afd091e18e45b68b450cee0abc1598e5b0ed21acc0788c6918da02140974c138ac225ba426c10104d2259c5a2848f066e2384426842f087a30ec5c242838ac20a0a134cd1110fe10b416b863902020cdc609893900960d3c1ca8b5b11fa2e0c4bc8ac5075a09a2609c2e70859238633b8c6e885b0404688821914562d6c43f842d15fa2e145a288e10c720cdc33b83d5055e330c3ab8c3b0f3610bc609442d9c8e21fc19b842d17960d5402d810a9a2309ec1a98c9d8c7a19f42d484a5193a1a7a683cb810b2a25da515ca2b170532763528b84885b2b6c31c827104fa2d14523886b085a330a56dc48f090e2b6a5e5c62b0c5e392c1a985a904092b060c18e3c92eb196464e426984d200cc5e5493992722b042cd897494a30adc1634a2b8b2a25e210cc21906a52136243863919850866080827b04322d6c4268a51170921360808967066e18846838b43195e255c515826f1099341e1ec8639090e30b46614cfd8eda0fdc72a421984320bac1a9421984320d4a616c2a712f124e62c98595127108665ad82191689301e1ec8c2c8433301c250821903a633f46888595054e341a688c46112ed341e33b8e470c720cdc15987691c022e146168b2899fb11845c04ccd87ee1db210cc4a10b5218fc315820504220d5402c839506fa010c10c8e4d0252080c3338b84980f12842d4863f090e) (ReplayFast.packedGroup 6 0x186443243c784fe21b2116c2310e59008e1e3822d0046278c5ac83ab9cea214c65782731465008e1168c9d045a2e145a28567078e008c5cb89f88047159c0e88adb078e16dc4da89c713ee0eb43528caf0e72008c40c89d3087e0eaa2dbc56703a22b6c1188e7515fa2b145c1886b075a10fc35280231c8a2ca472580f10d9108b61168b4b078e277473a884f195e09cc518422d845a2d841e389e71cea21646578273146d08b60e8822d180a1a9401e8b0304621cb460286a50d522f342d48c1d12fe21bc5bf8b87042e152c2d985d70f421d5423a422d83a216dc58185b7007a08c43968b9b159225fc43784ef087e17641168bc5170d08b6361833d090e0eb410b8c7f165e08b42a085da8bb310fc3ac876f0f862e4442289d8845b0d0c3618a290bb208b45bf447588ea1f0a2dbc3c703a2159c3528caf0e72008c3e0841f139a0f544dd89d7132a207419e85b68f831a94243867d0462050c722815704d619447258085085e03c40958c6f13aa1db43b7875706861f044ed4bc58aca2e5e27785a503120962567c27f0e5a213a546c2170bad2a2e13f872d10b1260e13f872d107d186632b86190c61219e0958156908b0b5c04280f1151520be1188e4b01fd1b963b4841488eb02140ab43c7878e0a9c0e8823b007a1a94372898300461ce423a894a8b6f33f470044758e2a25744a989290b6e202a1e3c1d1047600f43528c05101e1b944c183c708e2211423a84730c720abc3ab82b50ef20acc3af86a5180a1c545a2882f04d52116078863908e60acc3b486a500462d141448b28878f11cc1e381d1047600f43528c05101e1b9438a89830c72163415987690046211419e8e0104da2892422c26d14610f1e0e8823b007a1a94602880f0dca1a946028ac50d4a30144b784730e2a11c41e382a7127d0f1e54b8aa90c720f541e3483b8b662afa417c42f004611b4417883b07aa0f94046884510ce12ac5ea483b94362b3c41d8a0d87ae12ac72a482f9522283454d85b7105d27561448aa113aa2b524edca9715be2bdc580833d1451260e01e8caf04da28da372c567007911d62d286a10ac61854311814285c716cc5ab42df85ce0dca16cc39f069d00f6171803d13b908b617f85b118a500f6171803d13fd024e2758b34807b00f417181d117da279c5f1880f13f22e5c21e809313760cf44fe83ad18fe275c33689f505fe195c275855b0a76314c0b785cb181e1d3c1cd8c4108ae37c2049c43d07aa044c2d285650dca260c19e87e90fd62654546864901e2276c4c7876d05ae0b7c16c875708ea001e13b83e5045a001c049498384ea260a5cbc1d113991bc62d286f0966f02343e14a8d8aca169411c86148e63195c546447588ea084407884e11cc63812372cc250e9d0b8e01e827b1696323c171442385fe0cca171c1d1101e30241718b37170a10bc1ea863917360b4c1c08b610862276407884231592385464184a9165e1cc4526442398122e6c169838113b203c411a829f03862b241ea833d1c2a1b942548423165d2cde17181d1101e18e46048b9b05a60d2c1ea83e5011a021447082d707022e145b089d901e22a2c112823515920cf470a8e0109522cbc526886f08ae1cc649b842388462dfa171c1d116050a2e145873105c508262758208966b0bfc629442389de156c17f86570a76108c0b78bd895af19645464aa38b4a316a106c5a504192a3617f853a901f2a8c4074a8b89de392c102869d025d24566398c3f1229276e35989bb067a27e2203c3d5080d27663598ac9067a2e124eac3d51c09203e4078491090e2a2a407ca8d09162b5a38cc6030f4d18562778e4b04b111ce33a8c3a8603391c211403d807a13bc2d482e71c9a081201ec5a909de1c64277803d05ce0c02216cae9088620fa1f0c21703cd0c062d4820502d225f201ec2e7007908664ea8662807b13bc08384a50c7a16a429e880f040a059c5e2803d0252017423982190602307a10cc541094a18f42d4853d03a20edc1b98b97085a276c15b821907c231b2216c33701e2074430a8b97066e03c431c842d043209ec4ec49db939a0f844f34615939a27fc5fe8c350f6a27743b5861493b32f344d88b4b07aa323c5e849b1891e122459b49918c8a27d2407c2e7101d263e2448c0092fb08e408148fd890e2b7240dc12f0eca03aa407c5a903a2301c59a865d07b623f23bdcc69056e041c05e826083a30ba40e843ab895631fc264833d0ef60fdc1d546c9851212ac36443ab93a620644c783ab0fa30f5c72a471789ce16cc240444b8c92191c4c343ab93b612ac4e941d183a208c41c5c09b02ad07460e884a3071610bc0e9862b0ace0eac34b821087170744251838b0a8211841d581d30d2e1c5a1c5c38b0946074422589e7083e25f423085671bf5107e4ee84ab13ad07462518667071631ac20f81d10136025c4ff879313fa15543e847938f26204c21d89ce8fa327fc4f38bf10f6a1dac4fc89dd13761f444eb4793888610dc40743d184ea26420e8c4a303a218bc09780f102ae0e2c63584a3040607441e8841f0f2627fc2178bf10aaa09fc40d47938f6a1dac3c989d9136238144f149ad80e6088a3c9c7b50ed627e44ee82891c0a26b220fc4a30b52107c3c98211041a18b46504793980a128c20f8d0703a6301c2d4832306e60df461781290cba1e4a683c5a90946))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a420687590ea60cfc3b4877d0d161aca207c5990b1625da206c085012a1f0c437440b80622c0a1fdc74f056e05bc43f865b0ef50f1e3b4840686df302431a836f09ca25dc5a183ab854e214a1b7c3ab054e256c1b7892687570abc16983fb07020a24517436f87f61db21b5c5990b16251a171c6631c1a1f1a14ec44108662102143c4ab0479089e3278227053909060c18576847b103420a406f80462d4a018c03100462d4c018806f047a278c657826d146508f603780310755073e17f853880df39bc272858b0cea00c4657806f039e1a94018863b004608c44178157013604ac53382cb0b5e179c135842f16722abc30a8ae8839f32bc272858b0cea00c40e7806f8c6a2ce44b28a3713ce01bc15382af03ca09041378858839f19f4252870b006208c473a8e4502ae05ec042809b039e07966218ae8839f162c58b8b5f10b22ba43df8759067e1f1c3bf854112de2d5a054cc870d5901be51b8b17081e279a026c3f50efd00f61718b5e806339bc01e8caf0046044c1408031015211cc58d8b3d16da25b44f78a3f07ae12ac243858f0c72089c15a82b3126e1d843b48b671caa0a243288861009a255c5774031847a18d401e8caf0d4a18ec011867d08e600c42518a670b0e09040f289c70df20ad41578761039e0a1c31d86a50946299c2c3863509ca330c03741cf968a13940e741e583ca121c518826f109d07962398635056a07943b08b45050f2ca45238a0d10d50906251824083cb139431a86a5056a0ac41578761067e073c03783d7095607941fd8929104a11fc2a0850483cb39544948a4b03061dfc1438a4280df254c0378a24839f2574518806f8306089c63e8621039d00c62398635195e044c33e828107ee00c44e385d905660abc3b4875700de18d41fb82af0eae0acc3b484e5078e10e44ea83d5166e07940268e1515410796255847912a60794550403187ee11cc31a811312ce0acc15787690eae00c4037cb4516522bf414484ab06de0132018c63507ee0ac401c82b30ed20ad43b082af0d4a044c272836b078e102c06282cb042610e41ea84071c2a03c402689531542060c2528030809b0abc3ab82b50ef210c43a088c50992013409b806f1d8910e656a8a1f081f0f5c1fd440b8eae102c1ea8b37109220941fdc2270c9e0fea205cad5143e1f4441f43f7891e121c56f436b89ca18d4157875706d60f1c2558953137e11fa1e3cb0d14622b7c113864f18650dae1b584ab10922cdc56a436b961a2b7c1b7884e868715a439c423d8c6a00f4657823d17c6275c4fc858b13ba107c5fe83d7056a0acc1578e150ec21da43ab89bb078e0a2425288190cd508f631a803d0d4a18ec118882f02ae021404d812b08e6299c2c383f7161a2b7c24788be807b39bc011803d0152078e4b682a713dd02a665786a5004639d405f84b10596392459e8b1b147e2554430403d8d1232bc20783f701521a14341845909ca00f40f182a712a624fc49483d7067a089c3278e631c01078e272868913ae246c4dd833d1c021db43b783f50686120c0f1877d175e0b5c37689cc807b102c3428683007a0a9c4a9892910160f5c113864f06d6395201ec9d713760f5c19e803d078d02a6344840f07ee11642528689081e0fdc2588023081608f4054824192ae188423240a9847a32bc05f80a904820a9c494826f101509064eb881d087211846c1423d89ca13542db8caf031a08f44eb89cd086211b46d7423d8d0a1a0c1538241047a254c4a589290e820f5c32787e689ab32bc05480bf09aa35cc2dbc17f0aef060448d44d5995e02a472680f1014234f412089d7132a20741eb85b68153135415389d7132a02a440e440b8956107c153895287ef12c465786a50c76008c33e82311cea20bc722815701e21d940bd80850256026c53382cb1c9223943af85af044215dc2f385e912b209ac5ff8643085e0bbc4ea876d07ea0fdc4e983d70956102a4e9caa1175e2b52472cb29148e2554435475f8cfa1c2c3af84ab05121db43ab8741143e239441f475f95aa2cb442487c30eb20cfc3bf87c7164615044b7440f881e1d7a4e3c4a50e1526fe2a087388ebf257415389dc881f32bc3528e75105e041c1658e49081d1a2e16b833706e9103e118815701360214722817b1cea1a2c3448b0d168a28c44278adf0c9e10e405483d30f7e1d643a9833f0ebe2ebc3e3877d081e2aa42a082d705de0edc1974459985a27e20a0c459028126d621f8614930705ec722496792ce16242c7858b12d1219e5a482891659214e7088288908b055c04287be88cb025c2328248806307ac01881309033021404b874113991c2e2d3870a8f83123c2438ad88f73123c24389be8d930ac427287b88cdb139c32685b30a4f0644293461985ca2e32206cccd08190ede1db8f4e8c2b0cf416e8b91131e1d640788343196a0a7a2eccc67156116de67e8288896b18d46244427884e10a41d184b4878f275c40e8995083e39520e8c05b079d00f66668e0080470744011865f007a08c454541d183a2008c32f803d0b520b9c277818904090746011865f007a0744118872d04fe21aa0e8c0230cbe00f4118863d03a215942d2861510ce14f20e8c0230cbe00f41188acf03a2203c011865f007a08c44c182310e5a0f1c2db827f106116de21e82310cfa0cf41d6866d18fe13bc13f863d1092) (ReplayFast.packedGroup 6 0x236e12982511aed14a63a185288d8b1b1433148cd88da39e2357c5a30d5d207e174894c8fa316743e8414989420522370c6ab148112be46d88cc871716a437043778b56207a1bac63918790c9632a838a820b1aac3a6400586ee1a741ba400181920c9472184af000a000408246858d0a001a472c2ff08ae0cca3cec6350f39238610d805c8aef03e420a45498a9215da37fc48d07aa022c1f286ff024d231622f84d8918323045c08593158523062c4858d158d22fe13f827b1019229e02d85ca90ab2ca45ad84ab168901c6038804690a726bc610484389122382420c62d0c3e0992417c6590a75207e277818704b1206e27787cc8ac32e9c2b0481982ce11e20f3c1c903cd02c677080b08d0b19f434248118cf219d454147e98cee19e453747d18b7a095a3e7c7cf15ce124454a47cf891e125455647cd8b4a23023e3c399096d1f0e34f8e890261143e0a580bc802b005428747c1829602ea3d9c14d02211dee3bd81308f2f09ec61b478784f6279a3c2c2a30542246a3bdc6c11ddd1d8613382630ebf054405e443b80ae10ea38fc63917d91c2e385897e8e3708bc52a406f80de2c2c56e43f78cb208dc31841e587ee0792385cb8503922a22376c7cd04b11b962768c23043d1b660a980ec8d5b106c345c4130c6108564b2895d0956254a107c5cf0429064e1078192825304a40774685893e1b621bcc04106f11a0e05b82608cd702540a246518c5e098a263c639098d185642784ab1091174e3c281bf037606a467445af93e6152c4fd45778b261a322b0c6451645156624f86688a8b0a9c560453d87aa122422c45058c8e2cb2272c6231cd5120e3558a5088ff196429b4475830625fa232c46900190586355849f02c1116637282b28497194435184670ac2092a21dc05909710e2e351846b1cd50d8635188a6850f0a1c244848b15290a1e56e8495154d09a6589877e83c70f04057406f87aa0f5c569403189460922011c85108762c3a003c00700de008c0038b6d000e008c0f18031046a08c41b041e3850e0adc13482870e9e05bc0f185d50c42128c083877a850f0a1c0118031000e0d82143c38b03c509de21b828683c7001c01187c103c61c7c13b443984f6262a0f1c0310c66001c0118277087231a4078867512da2c6c59e81e30b1e214a13bc007004600c41b08023000e00c43968a3f04ee21821b0c36113dd0a1e2218842847b191c58d4239886e2b32018c023000e00c45b94107812e1f3a080c275132902a63548c96807b10dc4a940078472001c5ad803d0e3e041c01e8e3908b2001c40f823c807b001c4b28023020e18fc251828708b208f400380a90e9e05bc2ea86590962070c15b803d0ef6025c0998787058500f60c184e50476284c01e84810f2e0fd43e3827d0a9e0402054c9210c6a060c15382711446289c1eb84650a9e28d45098a09191228ac19e80a888cb2f0c25182e3103e10bc04b881a88b3001c23241018946040430c88548897195c5cf41498b4e0b940a44107820e09ec11e43fb8ea60f92170c433162d09be21d8858847b08f400389e70e5a216421c8277146d08f6003803113ca0e2c08340a7810a11d2003c00704f609ba003c26f014e110c1708007047a38e440e423d886e275a053c2e113f2029c170891a814f116413782e1000e0fec2518097025e03c471c848708960adc3a7887f02de107c4eb864304c20f5c053823c8897121c22543fb87f60b84620826e8897162c2a9844a88b3116438f826f05c2116465b82750e3e262222cc26f08b210dc586445985c209bc00380230c7e128c14389dd12ba2d1458681830c8e0b8c1388545146225d45a043ab886e10f44a041018786169c08085d286df1864408426f85c200c4083836f0e3e38e4526886f04de27fa1b7c4590062103c170836f18d203c424386770c6a2cbc4ff83ab12fd0dbe22c803105c211fc4ff80f1165e121c20783d706dd11fe725824d053e12c459789ff12fe293415c816f0956060c0618da504aa35ca23ac2d7040511660188b4a8817186465242e18716001a143c5870a7a259a10cc58b05c5073e2af81ce800f041c31980230816123c21e848308ea11cc00382b704322d1422c82b505661ed43b48c630ab108660038c6901e21d3c0b782b7087a123c10c895d07aa1c7c13085d512a6029c321828685b709ec48d4219800e31a4078874f02de0adc21e848f0c66154c23f89dd07aa1c7c13085d5083e275c05386430479001e2828473087a123c319811309ca13542a9847f13ba1fa43f5899504320f5432487b50f66291414d875505b60b840034505948e09c44fc44d598be246a225c63308fe05fc22582e288eb008c241840b08ea041a241c58b195111d621c872d08ea291c13b886a88eb10e4396843d0aa6120c07f817b0f8e0b8c3c48649069611d44124483909e09dc518440b820e008c57e83f70816273438d82710a8a287c4ba8af688170dac57e872d087220fc50f84430c92154c4c182e2820f00c40118b7300622d84018897f0816041c018840f090513262d38c848907123c31a8c0913fe0a9c0c182d5072209b4526874f056e070c161821303cd11e632d8e7e820f041c232c03116c110e6118872d07f5041e205803104622e145a58e45020e392a206c1690ce5041e083817b04621cb443789b515920edc0ab80f1094a)) (q (ReplayFast.packedGroup 6 0x7fc777801305de000c0aa852086c719142a4410588be0412120c23b0481064e00e819283c7190438d415f893a078a0a7c49106c504fe11b8c80803704fc00d412b829e04ac08540cd819a057a5dbc621176d30b62d285c105fa31da16fc49d0b520f0416f44e58d4a1392611c32706422c1237ac49105ba10f437a4c218946025c373c4630dcd133e24884ce979b138c5e68543184e2b4a60ecc1d000d134e23684d2983b16b4645428b89c60a2a60ac167194d28d618285388df71aa411085a50aca28d2144c28902321bea602c4eb141a14d2601c19502f1117631b86b88493117412447458d56127c3a286d288b3123407c84589803127c26f4b49892a3162293c4e30a4d231624d88c4836f18fc0db43e18b2a0f82480cb4901f224025ffcb7f170e16cc5c24bfd855600cc24c8e0903d52fde17386f0838b17340e24bed8942074a0a0c653028119b62a5866c97cf08a415082448fcf0f4c3f38740876b05c41334127824e0ed437d44e589ca39125ecc07101d104861c0876b05a61de409084ca97ab16846454bd1856e08d436f456f80e615ba46dc59f11b5206611b8818979f25dc2e242e3886e0b8a5e6c43115cd2e5e2518132970339645fb483989ea1442410cb971701205e13f855304ea2082000c38300011c0615582a5126106f631b8700811706f441c808b011e205a41cc8390112271220ac67908292f0e1aa8004975f15945dc442b88563874196471783921c5a201c2af0c0a100a358c6a70d611c4e2d187128613196c1ec863f06160c2411b805102e211e21a2c2a5068a049a1d0c6a70e21043e22b810e85ef087c0fe83a105ed2e5e0d485f6970317dc0d3819b19c51ca621e868c836f1a9c394419f833e37646da819d1a1d067e0cf8cf7036e36a25b1ccf3098a33ba58accd9098a342a388c67b0e210af6059823505792b4e16e8b9295971a641be48578c0617fc24b86b8908f08bc23c483d85fe17ca41ac49b09bd1a2e4bd8963075a24f221ac4350d1611042218aca8d1710d43458b148f1b0f04715468b886a10fc569429d853a215c41e8431108d0a76345829d10691a2e21e878c852b0a546b780cf19ad0a5606c80cb19910996310862f04c9037631d86551cf232b413286170d16143a069c0dd01a507a6114858b0552060c14a81c903d2046c12247178b121c5a28dc2e50a352d6e2d58204968b1aa436d4ae787a60b7424a83e29543055425b49b19542125c2498ae691fb26c447e8ae680eb01d4021453d8cee18dc29e43798b5a0de24c6c62d0c3e098a49fc699026524ae2e385cd0742087a056ced10159236e276820490eb01ec76e473d83da088a1c6c1510185058e03580d902c5064e1c68192801b1a9c2fc869d0019148603b805c82a7054c05e44458e7a1482187c30f0889201604f8e708ffb16642cb893e81bf11042218ae081a7034c66a80cf1ad9034e06f80d28fef06ac41f46eb846e1baa39dc73b0fee21d404688708fef0224045890a8e7720143fb808f100105ce0b987cd05d91c960b7816703f91af62de87248bef17dc6d381bf19b517de0d981b519e911ee46d892a837b1ff4469808d112904360a7810c8357300c4c6889c833f067c0d58ce483630f5435e847a81af17dc0d881bd01ae17dc0d881bd19b906c62fb81b1036e067c67440d7834a336a063c0d70e76031a461c3d911852ce624f846496530b9c55444cf875a133a589c3d308660f92587c45b00192c2e174866695bf126c22d86e695bb163c0dd81e695b70b5c333436780660d9a3e4c7c91a7d2b3e68f8d870236351a0dec1ab037a06dc6d04acd82363482560cdbd0a3a377a558cce70aea33da557c5a9194d2aa62d482109543235424788ec91a3124c24788d0808b01cc0224a8b8b2230520b1c4c5027a058a541ce49059529be706877e94cf12f45e74a5585f610a20ecc9df02fe243a0b2c18102fa257a032cf331d9e059201bc1d90e9d007e032801f06b200da522c07101dd28d61e685f894670f2c26f46158c2a216214ac22903920a52517c5a309e2095a293c64d0a4d079e15181e68deb1bd45f34a2b84663912514c5ab04b10bae25082eb03a517de51485f719c528a651481a3033a36b2514cda7035e36ea513c3d91447196c05b84289427127c08546c787b21b1a506c3a70b951f4627887d09413047c08a8d1a8ca3188432849f793ee06ec0da81a91b4127de4fb819b035a36ea4fbcdad0342369a28dc4a10405146628c8dc71bce148c6fb45198a36370c28c8dc88a37147428d8de893c7344c6a081171a91276e4f189da93e705f40bf89ec93c715342a9855516c5276e4ed8b6f0a962d924edc5470aa22dea4ecca4904da27ea06ec0cb01b20374663401b8102006a064c139019215e2149c22b05251cee06a80d70e75275612e82c293a71a8c26f49bf9dfa02ea4dac39d060526be30b8167040925062cf89408aef12342bb498b8cae0bfc29f4989816e03b24c1c2fd0b091bee25586fa92ef08bc40c454f8a9e16444bac6350f3e18042ff8c4692b7026c73849578cf6168438949558c4639124a6c2ad1e7d251e250837c8e4b13c429b46c985760b0a20ac2a505690c0671a830087131c9420a42d18c6a1b2200fc38905a2007a0bbc1dd02ee07124a0c4ed04ad24de07c8288820f128c083457980ce15e2490c2e90de1) (ReplayFast.packedGroup 6 0x1d2c4894901867a34d244fc901150d04ce2518e39012e04cc44f812e8bdb18fc203437198020dc42f64cb5892e178a602c60707c506f63d381bd07a6023c4c34a35946a17c2122c2a904892f5615c840c914b125c4524b93854607243d3860b0d6d2e0e15082a7125914de279853696eb0f6c71b4a9397aa27e24cec99d0b262a4a448c8911116124c4e04b3f8c5a0ed255dcb3f16ea163455d491392260a8c15589a1000e225259fc5890b262ae23a5c2a705420aa4497800710f90c5e163874b09b10c161048305062e2cfc34e869704122ee426f8ccd09b50c1659f869d0d2e08245dc84df09b20c1460249f181c22eda2a6c057044503de07b8cb50aaa15345be46e584f627c22f9c2370cb206543b040f781ee150432c819517062e4c65a8cd50a1617cc17e8c070dc92e0e07b8cb5032a150432c85f309d62e0a66ac5410cb217cc275853705fa2ee42e54b83970614da5c9c0f70a8213ac0ff8cb5032a2e4a666c307180933263c882ca998f113c21146e5869a1b9265ac0f7108232d22dfc5bf0699295622b8a54992f0aec64b4cb5996a330e2a68cb784f627d265ac54101ee30b411b86fb00ba0aec2d28659182a098a5d9c68f01821c22574c1670be52b56574843715a92e062778bf6908306242e245e38552023c22e45b990a210f441b450f8a1e098213ec9f504fa2192167c49515c103de07b81cb8aa615345b3417782ee072a07bc0f712ae0b3c2f186c917010b3e4ab80f71082255c07b82cf176506d60da81bf19c10b3e2a08659193a02cc16740f792ae1aa45d985410b720aec05485c10be21a7423285b912ae15045d982bb0152170435485f10b4e328408784b101ed20d622f88348b7316e44ab4cad85760b1a654c22f0b8a059c1314bb38f2e2b5e32c85410b8a059c2798ad717652e0642083bd17013296479896d00662ada650c59d0b7a17c2420c2bb193902c606080b08a6b154c59842cf90820b3c29a4c9d877a0f3402e431184f627ba07bc3530b8203da11cc23915c10b3e18882ce992f02cc1304c95804e0cca268c6a70d3a13442f84c918d4e169c64a4b178b820bf429c44438b0a03b2137c26f162e110c424426f886e09ba645c5c10b092ece11b87609123125c448410f85fe196c05b8457021e30c45998265176614d2644cae509bd306e11a82b7183631a24abc55312ad2e5e04b8b9697fb166c5fe49bf887626fa643c4690e6d1246248848f151d2e4e32c8537105e2e0e17e85ca92af15545b8424587a6023c12283e49097234424b88e68f5308bc0c28e448e8b111c5c14703893e1b4c5ed82bf02aa053437087a90e0604c239fc095028a2f6c2f247378e8a1cda37ac5c300b915de0858e4a88970f5c2bb440787b2112a1e3c14d025d09a6271864b04d1048624a82dd0dea1804301884b172504762528956823312ac08e8b8b0e7e1d4c08c83c6823b0474090840683cf079c5c44c858eb20cfc5c4478b8b5a01040fe41e783ce1e2a1fdc08507f5320e04286ee8c6313d43184c8195a6309c5734c718d4e31c223fc19508fd033e66580d91ae1032e06780cb19b131fe07f82be8d8b17fc30386c498fb0f4c22e4c77831616ac3764c738b42127436e44298c5e10a2637c1b3034e3692149c2a505252d162d38b44987f32ec0d38d5297b3088c5a6c6ab05952c3e2338e78941706e458747af82f6282a3b1c7630f5d1bd62cb86f4961f06846774acf83423372538c25304a235e2274cc3f1b810a2e274828a835f06bc678494f89362c3a4a1c2a3054a220248ecdb7034e33e244fc76517b11f2648e82ab113d1cae119872a87570eac4a78433128507665a681c914e105960b281d8822b1f24567811f022a346220fc41f13cd31b624d83da83cf0e440f3412d825a001c0884c6b8736172a633c6971d1a0b2a632ce49007510d631a863715d90a7621a829c85c7191c1714345854a0d1208dc0110235318e3a78110803f004408f801e98bf0b9c4a0834e98b7038477e80bc98b3367c6ce85231b290fb61f683da98a70a94150889a989319e45444ad195a22d74595843115fd2e962ad8ba49887100400d4297829a0a5c0844c3f84aa35fa61ecc65092e12544644c3b93ae10cc4e64c379922246a2ddcb03087e2d821d9c05702a216ea08dc07f02360eca61ac14b025924f63d9812c881f103c55a859b12d5103e2cc859712790e2e207896b0b1e2daa175c2eb0c560e2a37fc4630a3505e60eb84f502f11ae60ad843f0dfd14f631a859108290d161ea80f90cf214f435c84c3068930ce1d685da8713115c1c44af9887a2e2a549caf90b1a2a4a617c2ff0ac1307618d898897ab16242c689b68fef06ac3fb88d7011227321c4c0b7014603aa149c49701f20f541c48292861f0c3c3794b8387b21c82448c48f11212a462c889b6933b2a442c48a92916f2a5404788c88ebb2e0c2c58b708853188c214461b87d21d745f342458eba09120bac6230c3605d244cc89905420aa445b499b85520a944cd41758c5218bc0ba48af915e224445782a513392d262cb8b48944f2f5460e410f8cae043a0d8c4890361230e31f88c283cf163c0f3424989360922462c6ab11891cde3558736937f0f2c26e47138cf61c4a4d6c1ef13591c6e070809c8aff03844df4561889a289a2a4c65f0ac107fe2cf857e8297052c0884003874e))) (q (q (ReplayFast.packedGroup 6 0x25ec2c8896a92c316642c889608db31b645fd49c989e205a410f49c594ee07244b5486790ce2d7a292c4e30a4a1d0c1ff488795f6221c52d49b580b217324d5cb0117ea2bf23cfc79f0d19267e33b8a30930316442cb8ac68f3f1e7c4c049858c6a18dc41b49818d8a2bba4b4c51f11a5254e31a8c4692870c0c196439d9de22cf21a7c6630d1a1ed43c1834e838f0e740e3434f8e6a1dfc1a7493b8882216221fcb5110be10fc57645bb8b7621ba49ac67914f124ce49985950b26164449a4933926625a42cd8ab29267165c2cc893a925f16542cc8b6e925b2d845a584ab165d16862d088d6924b0614515470192861c0445c46cb8d96069c24846bb8cae13cc29f4053826e04e47848ee500a515d66f985751bb517e602c822280ff01fc35d438f8b3a17e20e2c34d03890e161c783851a01230e33d84f11185244e0e9869d040924462e28c7e920f2f5416849059e020b2a1bdc4a106f523a668581a71ba9239e0b488d291bb066c67948d79256095a469c4f504ad06be35282ca834725544ac4199835e066466f81a31b5506be6dc81af1b4521de311898680031024000406380c621da067c0cf0342069c67d40cf99e206e46dc40cb8196033a465c3d1058d15d62ba8dfc809f013c26c48c791a6231c0d488ca91a706fc0d3891d1bb215d46e348d1834e3762467c1b90366069c6d043458c6e0d12465cab119d9231e6818cf90aea343a459c059118d221e0e48948910b0f4c43ec4970cf20a9422e487b85960b1c2a682be8bf717ec34648738c8e10dc34647b7943e125c45544038f6a1edc3c1840290e3252c219895290af2bbc2198b1a90872cc424688e685bf16a42348c0705ce0b7c1e0878d136a3b6c196458d8b1a26f421b89c0907b062c5154835936a0cb214fc29f119e042a409c189155d2036406843d1025026e119809a8cdf2a3c1d68ae0813719bc04d85e4824310f4090400180ce0002049c55b012508362b2820c904f156c41e48178d5620d23bdc67b18e511fe279847e8d6f1a4c3bd44358c6610d222cc67908b119d633a86b685ef0bdc12b44038c6a100a2fdc5fb10ad1ca62478728902b0a9443944078c82101a403caef091e2d4a3c2c487092623723adc9c905422962198c331065601e4013473f812e128c09747358e6a22c4155892c8e6b0a8c152887a84ef201c1518826804709dc011470982aa0afa2bbc1f30eb515560c2822287a32fec0a880ec8007000c1e882338466062472240038aaa000c13a85768e0711a437b46ed8d56057a353c88510e20a8c44346698cd2123c24b88e88cd32b8c24988d28cc3198444584951111198624b849913550f462aa83d08c5331ac04945c1811e2c4a2dcc58f12360aac44e458f85520a9c441458d887a10cc4e743d1800603dc13d83d08aef03dc2a98a3c8aaf2a742c68b24841b0ba4106453597162c4c58642e195aa10f4170400397b6000a281c3cd044201f6012807c8923278c5048acd1b11122e40a8a8f09162b6211ccc75047102360468824859f12441678aaa8a0313bc490434f869e21f4152892e869f0aac15188b282e727844e240038006072c0b98cc285a303fc118857681bf037c2dc41bd855624ca0b9c5a50a8206243764109829a04220a4c09b0bbd04ce3c28734800706f40018b69029203dc0998816829306f400185a707860b9455281490c3215040138e47065d000e0018485037a15040b9863d0b4a301c6168aa3069e0b441e48b390a0639240b38bb30cd10b460b98c070a6905ce1688173037a03dc2e0870282e703dc0de82d1031a05cc35380f70a0114d6407800285a3000c13a8a17091e122429a4003837a0b4424f86a7079215042ab863d0b4a2a8c3848c711482059c00186688aaf155c168858f0b8303fc4838b4c8b1f0b440de80f70e05155e0de82d101ee06342c7817396720f242a08b4d0aae0bf458b8e4902e5163e07b81bd0d4e14062a08c910a0217042abc6d30e06088427f4471946e10f450f443982aa054421242d18d5206f400380f70a8210e42d2855715460b5c0c48c15146a16c416886610d122044319827504f627e44c0890517262612168c66108722a8c2ab82d103120b5c23880f704ea2fe44218a3082e705cc19744c99706267c1518910887306f4666873f01ee205a168c5410b4e06f460380070d52132428081dd0b8239641688b110c521cb421c86291c8a0ecc0b38e4900d110e65008e4901550b460de86a9099216c4603800704ea204407b891319aa2344500858f05460b4421c48a5914a235c24a88ca914b125c24c8a969143229450a8493114506f645081bd03122a8a491c27504fe20922c7c58f1246162c492458f8b1e166451d4a0191a2244c0e48cd4930f027c0ab49078a82059c0b48b17120e39624a2c6a90595228613a88a0920f0ae433948d181ee154c50048a181ee154c51f488585560a94483436b8cea291a138c36b128a163c57541bd8a8233345b48c070aae2a8c16b8167107a06f407b84d5110a2284138888a9143126413889aa910b125c24a82711111135626a8a070932228a26ac497092a22820dec0f709aa09d407b8c0104f626144428987122a2f8c21981bc907b195c41e484b91a2212c5704cd581ee154c4914ccd84ea03dc2a9843898030a9c1558884942f03dc2a98a16922703dc2a98a3a8e97) (ReplayFast.packedGroup 6 0xb5c1708549101e198c3da87bb0eaa1b0c2a48811060e1a3419d8b9114ea2c3212cc63d08ae196c05b898909be09621d2caf1041216ac04e8c8715ce07e40ba816f184a11e4190831d05c2033a1b1caf1013a321c74282e115e208242d582c309b60b1c17b8e850a922b6433187b50f761d543618ad90332084c04e881b190e203c40885490d3228ac16b83070d1a0cec1f48085025e052c5f0433b9356175c3ad43078d12267455d8a750aae0d8c2c48a9a85ef07543a7420990362bc404e8c87033228ac56c82090c7a115c32d80b71312137c01282b384b2088c01d42098a920b8400388111272203c2c7868c813b06645788a2b0cbe027417b82b710220acc2758aa30412156c5f582d705d228a42c388bd04fa0c1c217833b08460a7219dcaf103320274159820905d222f45f5858705ae0bdc15b8811145613ac2ad8a2904fa0c1c55182e1016e024c17f8a0d177d0ace515879707c6083457882f705760adc04e819914562b641ed86a70b5615244088633127209f41d287b50cc60da4159876906761b8c38b8b23086e2d5a38bc27b13f2246c38b89a88dc7227c43346a785d213bc10243e395c22bc404e83e314560e2417044df8c56189459f43e394561e5c57882f7103602740cc8a2b15b2137c27783e316b5137e45e82b7102224e413e868d071215221f1caf105ee027445e82b7033228ac56c82d707c62bac1bb43e3902224e437142f795e20bdc1748bcb09b50e96408863306d20e9217bcae115e2027417b8e8505c10c1e56c8a2b07c50bde51582f70f2d0966102832104b10bde57881990d4e0bdc2758aa304122fac2f1830705922e942fc85ca85ef1a9c04e88bd10362bc404e819914562b64161821305ee137c27785e28d4f2bc404e88bd14562b6435384eb0412156c5f5865914520b5c651858710fe1b8e13e83e28d4f0274578881b117a06645158ad90c660b0c10986e310223a142a486630f6a1eec36186a7056a225c4578899186620ec2eb44df902218cc49c827d074a1a343d084de8dc71d3c0b78c9703aa17e42908998874b24e413e82b4813b2bc451586d305760e9424d8b0b013a2b7a1d2ca2b0f2e2bc41d28a2b0712191613d8c3a8c0726fc11143a595e228ac1d2849b16162b7c30182bb013b109c04e4603874a0ba4371862b16b6116c24d820d0d56180c2a68c888c070e9417486e30c560b2410245e396b60c7451443a5874a16ac5f58b4d043a084c0cc8af114562b6436982b70bc615241c487968bc7229440886a70cc61a343dd889711321b0c2eb85b31e520a9453f43a594560e942348796874b06645788a2b15b21b4c15b827d10220e9449c88a50d1a180c321864515fe2bdc4fa85e311f1108e04984230ee2009a45fc4a30d92025c088812e901b025c5228b968d4f09ec549458f800e04ca26fc64509be23ba289c49f1459137e5ab8c3316f9136e10289af13190f8e31982d30d1a0d2c30183e304f62732208c4db0822137a220c23718050da613d8368884f23145eb881687b70f64226865b016e109a13ec58f0d4d066646d82e903310716530827c833313b42cf8baf03322fac0e288d703ae17e20ccca2b03322c4446d8bb915e20c8421784ed0cf618f432f8441053a0f6c161851301d911062178989117e110413d880c962f0adc17bc74f18d205bc60c8260833306642cf88db09da0bda0ccc59f17d62ee42b288db09da2ee42cf88d702de066248bc27b122d2c4646d82e90b3e19ec31e855911b62ee45158aeb0f2d2bfe2ad830495cf13bc5ad4199838a0c7419085f9033126de1748208922f2b9c48b859b136d2bc613a8a2b04f626521d2caa30b4a1aa41e485650df617c42e783c9074a0e9c6588c9495d70c8418e8999814603ba446c99b1119222e445841513312b9e2c9859512112b8e19386d895c328ac3cb493b8cbe2e7462048bb980a0ad2441c43d127508262ad82088847156c3148422837b220c0de88ba95b315045dc800291070a8c15288828e0709d451f404f890a22f438186ab169a1b4c234804e8b7b16742de855f18e118c62af8ca087d71c441f5867b0c612b5633d8ad483a3015c0e842f783ae0bda56ac4ed171d0df61db837c8a5714ac5994ad3845e13d452f4a6d94a60cf45364333876e0cca566c4c50e092ae607c8d189567190471b4ab18aa223fa555c3c306591ba622686e8954b2ad459d833d16d52a76118829e94c729cc52d843114c52a5e5aa854b16b92a562a88b46951f2bb42a88afe9087210c5b545fd8f2a0ad431b85fd15f6221c2404815812a051416582c70aee24f2294c64d0322151c2948bbc8f931f24151881494b32a142a88a7694af09fc3fc4a4f82fe254a1fdc16714550a6e0bd829b07f6051251ec5eb1b1928ce5938b5908622bea500ca33004d210e2a38b768f0b1e14421496192c22802260c4c10b162fa251dcc270e8128d65f983e6809b01341574a158c0a28524e2c9c516d5285e5908af508622d5250ac6770cf2181c49a8a4f139e295a46ac949152a00cc46a4a0989c6273a287c6630f6a1d543c182190e8e2c7455c8ae715e10936287824c940f147c12b43738c8e191458c407580ea0dca41ac83506e528065a7859512bd21a60e4886893c716f42788b3493c319dc5a549478b4e0f0c1728946939f0b746148ad292f71254606492f925e)) (q (ReplayFast.packedGroup 6 0x144c231817b0cb203dc1b482bd05c61a5c34e85a30182080c16b8e3d07da0bca15ecc69057a042a171c72b06d213dc32f856b0a2605ec07b84fb05c60f7e278816907bd13ee27b865f0ad61cac1b4817b01ee13cc0b483df07db0fa425a8633115d0fa613d89f887bf28bc10f85c306990306231863f0cb208dc2798195193e325c62d82cb11c2086c17e853f07361bd4607832d01820fb45cf4175816605d413342f3912e08643238a6485c725d4457889705c6266c46c405b80b6173a11fc7550b221a1c33f86890b82138c11f84fb04860fa211fc7550e3a1e0c31a82f3182e08fc1ef87aa8b832c7c47a85c115e5192607b86630f6a1e0c3a3879d0432225415289f9006e2682319c43714c911ce23980370fd102be24f80ae8c2331143dc89c0878f248c319810102e613dc33583c70c2118ce08084f702e6183449143c7820205cc04a822d0d0224fc34c81f305860f1c15f4611812a1792216c8830859183604a866b0e921792303c2af0c1a254a2c7c4a50b1d18062b582fd065917fe25285fb829604c21bcc8a710ea303c1bc45bd863a0c8c582459794ce2eb22c6c61d0d69076e0ed87748b13170c2a9c1110c2114f613d858c88e319e415082b482e7154c0b941b794de29820b9c17312461bb40db827508e106de13a8101036e1bbc04280ff02f6248c39581730dda28dc50f8a3107ce2be46428a46836f09d408089230e5605cc37688ab140a228450f82a50cf206dc5ed8a4b0b22153c3d785fa836f0404491872b143e05cc3768a37125206dc2cc872888e328dc23884370a62289226ac6350b32060c70543e383b625f21d0c825140a1ae451841b78c0217fc3248929146e22ac1d085990926293a0b9c4f7036e154c080860702e609d429e8a3682e705cc0dbc275142105ce0db895702e6000a1b5cbc717f906de13a8101024205ec0db836b09aa16240c289070f9106de0808121036e198445582a5169a28140f68a9c836f040426a8597024205ec0db83e3133e38f416e8a1e89ab126426a872b14ad06de0908101036e05ec31985bd0c0f1cac49145bd8b7a181433c8607143e273c6418a048b7b165c71e82dd143a247c26d88a2874322ac1558928836f040409083a102f606dc1b5858917b61f2413f823117aa392c50984650ff20aac40145898b2e12d471e82dd04fe286c39588228743121424c846514ad06de320867b0b3a0e842de81b7090a267c5ed85890cc30f9c3e445898b2e254c71e84e305ba28621f3c1db15390c261848744860b0b741f341cb8cf62b4a0b9c5bd0395048604e81730b8a0484188417382420274381412195e21714090827b137504860b98af101ee17140908689060a09ec13f85b90d4e162415b8235006e27e44fe881d0dbe275c323843705c6198c0d687bb0d8630ca2c4caf10242171413d88b515e2171413d889c82e72bc42e2812117b616e2090caf10b8a09ec4dd830515e217141b4866104f605cc2c480f70d8a21cc3cb8121185e275a090c0f710e604841c489bc8d8b0c1457886a78b8a1e1a330caf10b8a0274289827b17b61b1229ec121143d05ce182809d02e62bc42e28bdb07f3144c1b487870f2e09ec1fc867917c600dc4d443f981ee21cc2ab83db13ad0fd627183f507f230ac3a3451384f614f2120c5b712e905ce570830515e2171413d836913ce03dc2c48241086e03dc12086c50c660abc1fa81730a260f6e05b83db05761baa289c90d177a27420b9c173177a144a120c6c51322090434685898cee27722abc9e7139a04844dd453d8aae1a9a182cae1020a0c1222fcbf113fa22744d4853d0f6910ee22f8c1d0e890c161828ae115e2171404e827b087509061208974887727bc201c3890d56294407b8557080622343238c3b0cc218cc33187b511162d242c4440387121aac52880f71876100a182c94f04f62bc42e2809d13de2bc42e28ae107122f6c2348cb10876012448d8c3b0b6e0c1469244038c662fc420189fc8d8b16642cb890888f311e444944038f6a19842c8840311160b742c446a793d6164c4d9410184f60402340c22d102914a627185288a4f151c29346318d021b12220c4f3088118a62af89e2823319dc08c4309861215822dfc55b0c51167e2ad8ae884d318d41344459854a1162171c58b05c50dc63558370848b125c12241f78d3a07dc2c7c7b3026116264448415132d155e2cb8a908a27243c48481211215136e10b8bfc88f30aa415088b087c718fc1f1444d8ad60cba211c16f0ad627da1f1c67b0b461c9a1b1cb890e8e2b141b18abe8797118c40643b58c7e0f6432d80b7046e0ed219dc49b0c7e0cea1d2c21718650d8e1e486308677176449983078d521c42182c89d006626ea03ec3cb00f9054e0a984d8841318f41ec844d016e0ba426f891283bb13b42cf821f0b7e25020e2c633038a1ed433185ff0e3107163aa88ba8333187c316861704c502765788199013a0714275855b1452082400381dd0881082632c855b15460c120e2c20905d22b9c10482e9013a2134610820d03322bc45158ad906760aec1b183070df207121b1c4a30d56116c644433b84120ba42778bcb04090c1e13d879284b31ecc289416195ca0582104c20915c1071649c8007102218cc0e281331dfd0826578809d190e206c0cc8a2b15b208242d58363056e0e94109825915ce) (ReplayFast.packedGroup 6 0x2a7c5568a53119224dc553400b801613dc01e809b0d56025c2c38599186e08bc2e2816701b6261c482833b05ca1e3206dc6ab0e6e113c08c409781361aac01e800b012e08bc2e28a8302f605a40b3874f01b610bc39b89870fd206c40de827f027d06c62e2816d02ce08bc32d83d90396297c0a9c301016104fe217873701ee1d84310872105ae04fc71e40db8016025c2e281690e9e059c1178641013600f406d8987169a1cdc369849f089e0aec3b08a690c3a15bc2bb40db807a026c04b85c502da059c3558a83045e126c22d80db14be054c13082bb191104fe3ff848d109d026e005803d01361664745409b812e1714005816d02d21d3c0bd803d013604fa0c1ca5f0d26199a04dc22f01ee10b4137809b0a62297c0de836d0fd21a4c56d8e3c827f025c2e281690e9e05ec01e800b01ee04fc4ad827f10b2202c415883f0546123c4ba413f837a09fc42c87ff092625d2053c18303de029c0fc40978f2e00f600580f709ee00f43208e711cf61714395808502f605a40b3874f108e325c04b86ab169a1bb42348213062e099402787fd1c3e180c34e8c6d142a04fc4df896903ae21c40de81b112a612d421984e31639075e3fe81d70362252a0ebc5350eb20cfc20282dd06c506c652e81e715f9025e005803d0b8a059c423816902da39c4042872b012e162c2cc87fd075608544ae8979129606c419b8580812f00f473d800b0b8a059c0b4874f108e05ec39580f705c206f42578974807b002c27b8097007a06343768120807b002c131803d047e090201ec00b04c613dc00581d7012e06340908241051200f421780f70b721bfc74180850c420af40f887e905c7060c0fc4241812e0a2400580f70b720902144c27b111d00f601e8964812f321c04b426580f601741df8222812f002c04b82638b320b6a0fcc6350c0d025e0fc842f0016025c11fc27b13ce10f44e64097812e146c40641f983f2002c07b821b048204cc15b83e3000d086e13d861083f3002c0fac619079507c64f389d7135219e443941ef8b3215120ebc5311c7203dc184845f024102ce02c83c5128500fe5a0828911f1002e3d48797001600fc0598c87024102ce376800a807f002c35582c705762d345288bdb03e604143768a6904f6100a005c03f0166002c0f7804103ae0adc2c741ef85c62e5c2b081ef088100fe00580b3007e2f6c0fa81ed0e9e07c423f819506f2325c2c441f183e211ca0fac0b303e205a4510847283e32e5c39f81f303e21b2463140b3801600fc087800b17b602cc1db41d78cb208dc0ca82628167002c01f8bdb08c602cc09084a10aae11fc22081d718d502ce005803f036e02cc10d84fa836f13ec0b487668167118c32c8bdb09f6009416580ed0d2e27541ef87710a6d002e005803f09ee02cc32d80b708ae20641c489891d0a0aec0db82c10a42295470d845705f630c41cc82ed065506de05b845713123a1415d80250cb60b2c02e869703f229540b78bb6816702cc0db800b05e612943c58041026205bc64b81d5022106de0058bdb036e084c0fa821984f627f20fac0f70a9214f433187bb0d862f6c5458cb70b660fa401b837c836f02cc09085ad17b6197c27b842303f102ce005853d17b603dc0bd8549043202cc0db81f503da05b446b83e8836f13dc2a48bdb02f603dc165869702da05a446b8a210a0a143a059c0f70a92002c29e86630f6a1e0c5ed817b01661b943a38549160208fc4fe40b381ee06dc2a7400b87b600fc1b483ed001604845cb8b8d012e2f8439f81ef0166318a005c21b08c618fc2d686ff09423a0c1728627072e14cc005826487db118c2b081210b5a128417281f9072e05bc1014369807e2f6c27b817b0a9213f428983ed03da07cc3a78b9706d20fe4457827b0c9210dc44643ed807e13dc27e8bdb0ac20da4289854902f60fb413d86488ac30b0c15b88be89fb118c25082e5072e059c10143ed807e0fb40b385d287db0da40bd80f7174205a43a784fd07d9153e334854f181627d22abc2e5066a065410144fb89e6196411b819504ce098c4c1882e84072fb44f8820288bf1b1c2b083a31762059c341403f8f5200fa0fbc49f169a1b4c0fb86dd03e61b040984119845e127c2c68760807f1e5c08c8bcf007e0464229865f09ee2d3439b821d071230bc2b54119807e197c27b86ab169a08742b586590dda321c2348121062e1a4c34d8c6d1c6d00fe5ed81190b8a00fa08cc185007f1e5c27b865f0ad600fc060c2ff08ae02dc5118195176d00fe06085c509ee197c0608119007e15ac1db80410f1616f461180ed03aa17fa1dbc659183603dc1bec5570a7a09ec22f4175888208dc0b78178807f16b42b5865908c61bfc25082e51d0618bc220816f193e05d41be8c5b076e00fc300805c823303040908e7b02320bca25ecd25097a337a171c4730241046623182e28183061406080c509ee197c2b5865903be13ec29e8119022601042de8c230b2e036c5ba411982f6196407b82bd0231155e13d88908a0b09ec4f441198a7a04642c885050cc61ed43b586e2823312bc29e863512ea22bc5328751139a227408c89dc89f715ac23186ff05ca3a0c3178169032a1d9c64b8c9f18b601741db860088e739ec17940c181820614179c0f704f6155a060c46301820b8e5cb8b8d064204a439f40c189ee1cac32f856b08e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d24042861b09f231f2056c107015a1cfa0bbc00b0002098c01b803d13c215042a881770d5208a44bf8a89007223f41808291170906d62ce851f0be105de0058001170d00f658b803704c6000427b803d02ea2f6c005800104c600dc01e84f7039631242a0863502ee0e2c1ed89b105aa0e441c983b10a8e043c42181ef12e207a453e41778cf60ed41c441758a82043c4ed403d801600040e5803702ea00f45ed81b709ee13045588c490c6a124c1698381156213dc52c8a95126e1544595403d82ea002c00081cb189200dc13184f7031a06d401e896314e605dc5ac41b589ee0e2c23a863513620b54157839107260ec43ab81b5110222e456e88fa836b06d452d894903d22bea0dac08f182e2f9c531403d80160004624803d110222e447d81778376072462a84d4807b002c000817709ee0e2c23a8c490c6a124c1698381189218d4258892d12fe06ec0da8bfd1db6251c01e417782ee06da0bac03704c6000400582c517b605d40dbc55116b905d6000803709ee002c13182c517b6296455881cb1892124c27b854117b6276c27885a30c6a2a5449680f902ea260416984c70702070c23e8337043d05d60db8174858b072c2a084f7031a0b142a8854716ba0c045aa42c58a8205dc180803883df151c47b417788ea312431a84f714b224bc558849305aa0b4c1c9838117ce02140478a8f0dfe25fc258892d007a012c0198d268073151c5bf40378002002c4ff80370d52098c000800b00720b2c6568bdb14a227841108e5908ea06f4114817711fa07ba0bbc4f70b3a147c0bb8349072a23f420785f112a638f4271855f174508a65ed81f4807300dc131800100162f6c01c41ef896a2e1201ccb6106f611d43548039136207bc5e8874f056e0de40e182c5042613544bf41ef93620dec23a8c4903de08a4122c59912fd08a625a81f912a6138c0f5862911f6023c57d41ef88ea07bc2cc8881126225444a48229048907be4d8837b08ea07e44a9836309c607ac2af830083d72bd404788f680731aa45288c4906f611d427b818d18aa25fc2cc81ef12a6157c2718b7e806f002c00089ff00720bdc000800b03d6098c01c80370676000400588fd04c600e401b833b001600041b482a115110da6005800113c2060471e81f9010a1d2404b433b8e7e041c17b80ad9c0e044201bc001001607ac056800b000200e406e826306762f4401b818118220d8e4d88953096a182c47d8a33196a2bea1afc08f18f90cee000800b015a00e406e89030002002c4d881cb030207e40478b02815b002c000803901ba098c0f58c55015907ae2c88b8681bb312401b8c08815b00040058181182218d40fc89531c7a021430582d712062c5c374892d014f2a2422c8b4a80730cec053826300020d8c06e800b0002278423a84f7125e0314127836911fa1e7408986350562254c71e803909c62e1c00ac7a10e1a085c1f085db03d600541af86d7015a07021b4c001001625fa1b1c0a706c6098a1b0c93106c219e40fc4363801600041bd89b108ea0d8c5e8874f06f2070c1b4437b975232321b4c47509ee24bc1b4897e86f318245b08b2f1606240c122c43104890da631a81f905622fbc01c83e086c726c423a84f7125e18d40de8c4903f212d41588953007213841b08bef07c20d8c5f2888686c726c415886c300720f8410b83630386175c2d88775116d0d864a4808f1101029e0058001014e27fa171c40b18a9029e13180a70e9e0adc58b8b97135a0b0a053c26303ea002c00081bd08ea13dc49782630c6a25fc1b08c4908c6315461780a712a61e74169892d0942182c3d08381007a0d8c1718a8486c7085c1d28bfd11d90b8e47f8459168d07be61c82e303de021416b86e9096224b46d94361837a25fc23a84f7125e06342b58c3908c631544a9879d014e138c3d084a116aa2dec1d28abc8677000417943018cb21f440b786bc85f721a44144291839208a415386350522253426a42f3801627fa131c00b000206aa126c471178106ae4ff827910dd046611a874f056e05bc12640018caa0d8400082e103c9000646680010f520b84000811913ce195430981191cf210bc35288ad01b2304c38a89cd13ea275c4fe89a907a62f342c889bb0b7a06ac43e889c823339e421787150a821a9445680d9182619543098279107e2124436882b10ca0f4c2c886790542138c08c40d98cfa036211fc22f0b8a05fe0b38760800339e4236800082cb259c08e893280031a9432a8001045e17140b388ad0ec1000638a856900020b8435282cb058e088c0398caf04c5000638a8569035e1c5473c832909ee063435285f90a9a0b840528165115a0c8c18980bd096e1fdc69d8d471ab632ec6ac80011aad059605284f702ca2e5411f817f0366056c39d8cb885c3118473c42bd9aaa06e465d4261857602e4130426f835a06cc65e424398de3382120c2410485071e27886f500ba071c29f4263814224f2121c8cf159e336a120c1ad033606cc674423f82fe06044004215831a1b2c5ca8c3e83cf120c0de40dd8016323a06cc235056e037463440d581b2035465f41d7896224b46fd41cb98a6269c15488b8837b06f448c82a3134d06f615382a1126106c60478be6827f0f4c62e8c7c8233254c121845c81b727944d189ca81372cbc2188b02812f2b2416e8b0280eb128403a837a807b) (ReplayFast.packedGroup 6 0x242053cc070ab613ac32c82e91842118c4db881f1c9e167c34b869d0c5e0bf43738cc902ce0cd438d8c9e810f000400a80d916e6029c38f8b8713fe1fd44bf87f3165e2dfc5818c8f042e2e9c2a5843107a6278404340a798422c5c49689ff165e240c5a5863907ae029a06cc015035502f65c2870b017a2dfa068c4ed11ad032e33187b50ed6031e58d88f314f224dc59e40bd89ce19d205cc819041102ae144861106de214a04bc9ed04f2217a048c92d13c212fa043c13f18fa1e9c382808701220eb414540838b2a1eb45464015802a1c542b3818c802b19543098e7908da1c542b382e101b21a940418cad1cf210bc38a85410002059402784c9126a115419481af042617e425b80bd012e154c00a82cf0156005416782b50eee1de45b884cf0cde20b454c8c9b1365020e38a85671cf21c54352800108da118419480d9116602943fd88eb0576017404180730172031c43040b984ba17ac10a40ab959a2dc204bc29510c102261218c6f11b9020e13782bc809f277c13c8850807318dc31c89cc802b18dc31c89c28017107c30a88f3011223cc53c8b53167a218458d815b024d000600a8083179e00040418039002a19043558b4d08d20c5c279869318da0fda000c015010600e4000800b0f521aac2348b4d062e1a7452885c502d239c436989bf02ce325c57284dd0ada234c395806f1cf61bb4027808502f6180c380800d0a8212d457d8b7714122b0a041c039002a020c04b80ab016317141178167193e02e40b040ab812e020c01c8015045e261c32c822f0936101c1ec88c3088e1a3c50085c502ce054a04fc5c5023207da04bc083022a0052041c039002a020c11785c50d56059c22782610e6e261c24d8c88810700e400a822f0c82000400584f70b8a39c43558a8302ce0b1c15b82bb0ebe2b94133861d00aa020c5a681f70ab229040b485b5012e027c19782ed0156169c4ed40ab8196247417d8808813f179c2b540978ef616742f4844c8107201400a40558d560b1c15d8ae509362f4a01cc01509ee171404f8167002e00542e2809f02ce1aa4000800b012e0b1c2a082bb02da00e441782fd0151005e0838bdb04c208bc32d8c9d04ce175435485c5179e2a0c738816902da044400b85e900a60d4c058822f0c82078c356841d0659014e354859d059608845034017993a1aa42e88357094a169c72b86db00ba02ac3f8808301a20dfc00e820700aa005c0298c98820f08bc32d86a90b8a2f3c5418e710c82261c1f5844907b2054c5594097813e1aa400a85c5045e025c73d81070cb2157c087cca902ce241423f8c9f0a06322a083c09f17b6025c04f86a9002a17140b38c971cf6000400584f702d224140b68503020e161c503838a820f005404b8e7b001600042e28e710e5602140874097813e1aa400a85c5150600040058167012e256c237829d096224b453540978b8a08bc27b809717b61aa44c38905128e103a04bc5c502ce2f6c35485c502f608bc0b48987120a05b43a7894718921c042ae809681830c1c28883ef07e210aa04fc0150002002c31a84f7013e39ec3958bcf020e030455889db0cb2306c54a892d00de116452c410789ee1ea449740c18016005404f8e7b0002030432c8c1b0e5601bc4968e7b0c6a037605389028183000400a809f1cf6002c39589b11ce202142e2817b021e0374060810702d21d3a060c6350181043e4d8817b0c6a05a43a78c490e0203064a982af0c16138c3ab8af5142e0f9204fc0150002002c27b810f0182027a08ac659047d043e27b8925125d027e0bb8015013e0004005895b13c204540ba810e8307071c2e18e57069a27243b1803a82eb196c00a85c5030a00542e280010016059c2ea8174821f39c404285c502f6254c30585bb021d05de00a809f00021714117800b09ee05dc32c817e82ef256c14e846f0ad6075a0baca89054625fa08ac95b11f9027e0008015013e13dc060cad713b5027e00a8e710182027a087c45d1605030600a85c5030a0302083c0010016041c1528902820f00040058a888183005400085c502f608bc00584f702ce05a4497816d0e9e31243808c55012f254c71e84e305ae060c3b0865916fd0056000800b002a27fa01bcc610809005601b8263190e098c01b86ab002a04145ed800100162944624863509ee072c3768981187a0b541c98181012e296455881b1151d025e61e8981012e38f200ac03704c6321c13180370002002c00a80c10a820032060c47503ce1aac5288c4909ee253c23286ed001a1214207855f03f2254c27181ea802b00dc131800109ee00544ed80c1015b180c5a64015806e098c00a83090711005613180ad0002002c27b892f08ea00dc0f3818d0d56294462480c50c6a093c23486ed084e30f416a82b503f2254c71e8361072202145f784e301d603bc2f58edb022a0052056c54d0d910036355846907921194658800d09a20b1c110856c807b0e2421d8816806f0004179803d006e098c00084f7015a19f411a8bd10e9e0adc52882c30d2a1aa44d689db172e19642798b8e815b00f4005800113c200dc2a0826309ee02b471c817517b61aa41658cad044239640838547021e210c4b88a7d11fa0a42083c541077a06d2056c263007a002c00089e1006e13dc0bb8bdb14b202b454782a1030215445ae8b2b15a2123c1e9897b158e)) (q (ReplayFast.packedGroup 6 0x39ec117817f0c8603dc4ad8655007a000400a856b0c3e16844b3804b091e013c35583c1169a32b437085f90971013e237895f03b2376a025c6310d1a09fc13b404583122dca020cb4d0442096201ec42f0e6e0a72011c00b001a08cc73d85c5045e05fc32a8106801b002c01181890019008e2e2800a801b002c00085c51ce2021400688cd0e56008c35586ed169a1b4c2348167062e011415d82b702121a745728169137e137402e83a30ada0e7c469803d0d6201046528b6d167a2adc42b8900808323c453b8b3b154a271407c8d8e807b15ac5d5803d163623cc5778a7910ae221201ecb65154a1462011c00b001a1cac4668e71010a00040118bdb13b62dcc1b982390cc61ed43aa8b5316361d045774023800223343c28e710e5602142e2817b02ce05a464b874f0e6a008c35489050a062dcc07b83730472198c3cf87b50b0e1d544b4827116262e2c58340238e6a276c5b9837304721e7c0658960801b002c117898700aa003200ac27f106d003600585c5030a17140bd8e71045e1904000898702d205b4170817f0e9e188430e86430e6a24d400a83b9001a1aa454180c10bb22dcc07b80230d1900361dc89330019005649a84a11d062d1421789db12da2d4c4798b7116e6124c2ca834e801b276c5b98023010d002e005804b064a0034355803d020a2f6c03e8a51002a16ac23486ed190e0eec26b84a9073e0e9c36a804f184a183c02080f70c8a15d2027c00d0016012c00a8c87020a0292020c06f0e3e230406e400b801a00541bb800b0096003400a806b08ae0c844c4400b801a005403a8015001a0ddc006801500160c84035400b809e0034005804b17b60054610863d012e0aec04882c1008202bc076825f04ba096c0c3863d013a2b542e380a6815f00340058097002a024416084b10c7a0aec02088e117b616ac191831309de178c0f680d112560d4c1d440a7896224b45ff8dd7034e3432048c04b001a025c00a809101da09740c38240812300340488014812f1504027800d0016012c5ed801518421c7c2d582c705861a64109809101da029c035809705ce14f456880db046e1f3c0578129135a31a40688a6317fe230412640af8f9e04c439281fd01e205e40e181d51182131c53140a783da07cc3a785fa812f00540058199018a00342d5811300d60b9c11b809d012e26b4068892b17fe34240d98db0812f077c39284bd02f2171c5ff8dd3033a3422048c31d00d5012e025804f81220052020c5ad008212943e140158002013c0008e7908da005203ac55b06ed002e03a80970016029c00640ab8af603a2053c377014b2bac03540978016012c048c5670e2901f616382cb0576238203ac00d00160ba4035c5ab09de061c102404b8f2e06aa005c00b0002012c027c31116e5012e000879b002b27bc13c886080170004188810700021c5473c842f063a0ca4191846108da0c4c42580a50ff601d408c804f126a11e4258800b1896358c6b48cbf1aca0f9422e835d00d60b343aa82f10ef20354265400d80fa005401e807d0096005464386ed0242063400680ac810f08f4346407d8f2e012e00a86ab00962d346568265015e0242025c0870122012c32d80b90711012e0488087002a012c006c5650019012e00a8091012e012c5ec860300f9025e00a808705be02460d58b0f002900f622987370079021e00a86ab0002021c125837513da25ac04b817d190e1bb452888f1156a24d426d8b6f0abe0032043c0150d5606340008b0f13da25ac04b817d190e1bb452888f100962ad453b8033010e32c40868ab91675021e2b589db1a5101d64e18279106d005603a8015014e1e5c0488819013901d600a808700ea02ac10d8015010e01d4055853d01ee00040598bf10f6a1e541888b8102a6152408a812717c624544fc85b10d1a1d2c273848103861d3c09940b384f60052055c6a90452118c280818d0242169c1e182e5128e128476d8c7915560cd441a852f0be901d600a878700ea121c04380c5002a09ec0554075802a01d413d891b0b2a086203ac01500ea14f405980f7016e09ec5f887bb0d86246c10c85b902662a341d280070b6226ec27a81da816f14f407b821905b609ec0f88bf113ae27343a787b510e607140e183f317c60b5c1f0817b11b501d600a80b3010e03dc03a8c21162e245c13e827b03e102ce00a80a780020c42043c797002b0054043865b01b202dc40c81110c7a137c3e64015802a021c08380d908ae20644c4802509de0aca048c2e70b5218f432d80b709be2064102407588c6308417485a905d61284603816700ea024410180f51069021e00a8001010e02f40598c55022607d43e78b8116a2123c05340b3817a021c00a8001012e08dc5c080b30f9d02f6043801501b204445b08153024e16c45c081151736140438f813f000e06f405e413f93fe2e0408a8b9b06f604fa0a9c6fb185a01740ca8c96827f140408a8c09165e240c581843106bd049e2d285650d5217c460a8c971939045637d85650d522ebc0b38c97193a06d2088c015020f00045b940b3841a248430f817e810f021c06c801505c623f2053c00111e207d45764087802a2d8400a8087170e16544bf409188c612840e982030ca22edc0b488d30166145c41a4087802a03640008b73010e301c053871f170e27fc4bf8b2f16062b241538431075a) (ReplayFast.packedGroup 6 0x55c14184b1083e065c6e740318d4a39ac311808502ae1bf41ee801f050639e439b889d0fee03bc0758765032202c424e8ba1032e124200fc6a51c4e15a43528e6b0c4602140ab8e79132a18e437e8a250c42292c00f88ab011e0aa450f82490a1a08041b68a371422022c4cf82d701ae164c23b811f0999007e3528e6b0c4602140ab8e79132a1884018801f011a287a00fc6a50dfa007a06bc4ab1461007e3528e79003e0b1a06ac4e307a60a6c13440d187a61dfc1348789044a0d2c42240cf89c6320201bc2a9006d013e2a18bbd1406013a065c87712b1031e2b3826a80c3002403040c5892a0c12059c4990165030610c89fa80c700a403140bd89120d1205cc593074902de2c98c328167166c1b340b18d461144057c28508d60c944e98ae309b1012e0258cff034e3702053c73900f1003e004800f1a61029629387431611028647d88e3067a232204fc4690db102765368a80812f16dc4b6817d13dd01f614c81fa80f301c442c827300eb01c40008a37012e01f403c8001010628fc4b7895904d6068c7378a430c4611840bd807502ae287c04287410eb20cfc3bf8bbd14962f6c494407d8002027403e40038312000a04ec0970312068a04bc0790127000413c8994811728441d68a4a80f30004412407180f201c4256886e8107000403eca4d00f3000449140718002248c256827300ab0004526402d870e00b201cca4b148616cc523401f871a03aa003c8cd00f9000e00180070f9a185c41040079772007c31e8657104e024c5f5869102e20ddc0b780030b7e172c4538cc70bf20654164862f17320afc003810a803f2abc04e8a7b003e12145858286803f2abc04e8bb914f62ffc001801f01ae00040cb401f955e02745dc8a7b18122dfc1bb80030c7a15342fc85c9033e03cc0b78197182a0a3c32d85c50e9e1a5c34e8171037a2c2c2088039170e152c03c4003803e000c2d58c668007000c653401f9036000e00f80030b4a059c413817b14f618f4277837703122fdc49081690df6009c40c81dd0d52016c16382bf0d0a1c7c0808c0913fe09b44938a0f06d622a200fc0030b4a13bc2f7831b06c9000e02a850b0a0e0ba4173800302ce209c53d863d030e0624038816908ae009418d830b010e095c0238bff16fe059c00f80e10146206421286b705b2156428c80af0115007e5ff8b7f07fa007c1a98518803f007c04b80a706b234cc28e8d2e80f324e43de80830d1501c602a81670a16141c4138169125501560b3882703fe171c00184ef00aa0ddc1088071004a115c34e869700f21c3c1e740798bf200ea038c63d14f6059c413800303fe01542778377042201c422b832b189a062403c865b014204045ff809e80f31a446268e37083a01e4050ccb716fd01e60b5807102ce01e45ff8267013d022e0528df680f305ac0b382670201000e277800318ca0842001c02706ee016402b8e491dae059c4138a7b06160b9c174831f0a1606240b480a1136a034462f807916fe000c059808b0162359a059c371025902c6085808b1ad6357c6b08d511aba351409b819280f3009c4da80791dae0ff428c800112762ffc00f8097014e2b041ac81a51a5d007e62c80b11bde35ac00f8d368163372c6fc85231bd502be54b8097014e0eb41ac8c7b1491029e6e6851d1bd902966ec8d851bf234dc12a8359141d027e04f854b13b1027e6ec8de51a6e37dc0c8835b141d025e2a58ac681230e0c0a38409088a1bca030c57300c2160a043c001020101f632a8e6f047d01d60008273144901960338064806f023c01b401180120044660406f906221b41d68858805b00b42b8406b94e213a202ac4ef1551006e383897300360ff4258405380a627cc23a891880a727cc4b5405186f62ea444d404f8b2a2a32026c9b904da283a025c1a9037e33aa020c697159500f61c7820e80470e7458d40178b22013200ac2ab010500361cd85cc80170e9c07d40018016003400085c5002a061417f865b0b8a1894347867b02ce1aec29d855f1166172a000c00b108200340058bcf002a003432d800b0b8a0bfc00b8ab302ce000431581cc802f1ea4005400180160054006822f0bda0bfc60985c50c82196c0008ab302ce32a40b489870c56098464f85d5183e02c43d986ad0306172c3b885f9004e033c06f843e802b002c420800d001600542e289770d1e39bc0b38a83002e15ac4ed8050802b0054006800b0b8a059c00b4015801a196c005822f0c8217147378bcf0ad6059c13082670baa00544028e37083a104c0a5802305da0cc2011ce57004e0cca00ac65b0c820f6471b400d801a1964005822f0b8a005473d80230abe1aa40874023801617140c4800b1ce200543958e7b010a0034609800100462dcc4258239162e2bbc01e8c4b07c900f63a98769018e2d4a011c7a9015900562f9800d809e008c07b800b001a39ec2e2822f1ce205fc32a86430c3e1874042895b00021aa40c482c7056e014c02a8bdb002a00f42ec8041059e012a02ac4a51689014e3548cad0b8a05a4029404f801608cc011800b001a39ec2e2822f1ce205fc32180f712b6195401e86630f6a1d540428001002a013c04f88070a69013e000800b0046003473d895b002a17141178e7102fe195401e80f70c8602140b4874f009e24cc245804a809f002c00685c51ce205a43a780850046))) (q (q (ReplayFast.packedGroup 6 0x177415688790e562dcc041892d08ae10e40e782ef16fe14a44bf408380b200e413a88df11aa020c04e82930141020e6c082551b89004e320869f0b1a189c00986cd125a3cda03ec053005200e413a827310de03fc11886a900a205a414f40758d5201440008cb10da60554168870880a7014c01c808d04ea15a44ff405380a612cc02ac03904ea02344ff4053807209cc046881d005209d400084d313da2dfc5ed85470322063402981971b4d00a601c827504e6023402a886f103a06240144055807209d4046803f178a27fa028c60d0d0100e601c8055000201441e38a3e80a3020c0438a2b107a01d403e80950d0224fc2bb804700a20b0a03ec00100fa22aa041c087000201f403a88131156025411684a50156052c097407d810e08cc01c800100aa044c0b98a3e80eb020c01cc001007200fc03a8569149500e603e85d1010e000401f8c13002e119c2308a1f146e28440478039023a22ac1f383a0811f000400b8467007e39bc609846100ea159c0438a43144a192c51f8591143e20940f2854107ea1e8c2eb81ad133e034203ec00100fa39bc6098017011e10bc2308a1f148628fc0678a248127103407f408f8aa2152c51c408b811a00ee01d808b1039021e0468001011e021c4c9408f811a013e01d804e811b09ec046826d04f2000401f8824811b09b402a408b807e021c4ff407d807e159c03a40298d42158c014406f8192365202cc001146201645a58273007e213a02cc00104ea28c2028ce710dde1e92026cb4311f62a042258b26807b0004026402f84ea09b42d7402b80a219cc38040078002001c13a87ec805325540a14007800e00f43fa40078fde1fd400b8007002e00fc02c8029007611843ed40298fd600bc01586b30ee60ec43b783410eda1d5c00b842f131e0b5c1c086bf07aa18dc33b86a50c7600a459b808f0ce21f5c3e98caf144e1f543ec89a5029e1f843f184550de21f74270822680b300fc01d87de809f005c236881c800f001c23687e504e61fb201fc46d002d00f62338016807709cc0494031858600ec03e40238046151c2a5885c8047216c2a88862803f01641e682210079005e3528e270ad2007c00b818509c9007e00b86a51cd613940bd8e270ace007c01f85410c3e0a0c73c81690062008c51f8929146e1dfc3c1804f0f4216c401c80b90eea2842011c1af0062005c3528e6b09ca389c2b3816902f60a0c73c801f007e187c37e85f90b9a0c0c0378e8d004600dc3bf87810672022c66482ed0659022e3ba866d04e621aa011ce790d4a005c2728e6b0c463a34018806f03ca0a0c37e8e270ace17e418185cd0a9a12dc061816902f60fec00f85410c3e0f44081847b0e5e022c19682d705da1dd44088e3f0045022e3c88775004612d442a406f85061a9437e80171c4e159c27285f9060639ac73c854d018600c40bd801f007e18843958e8302922a0c01b8cc90efe0cb4069878905ae202c3ff883100de0d1c0594031802e1a9473586230e6e00c43a68986806f28fc1398860802f005c01b8e79132900de01f8017032239e4352801f1c4e159c4f785910c6a1bf4139881d0a8239ac32180370b6216cc4fc808b0e1a023419f80991236025c10b81c10042232a04cc61f0d5e1c4c39789a9090a19e4158408d802e00fc3528e6b0c86389c2a080370b6627e42d8859109c618d437e89d70c3e2ef448d86af0e261cbc4d484850cf208ac70783d713b9022e31a861f0f062ef448d86af0e261cbc4d484850f6100de2c8852707ea1e3c3d187830bae06b43bf401f9cf2007c525827310d9007e01b803f003e1a9471385410116027c272872b0132159c0bd84e3011a1d745808a3b07fd022e04586a51cd6188c04f872d07cd027e00b89fc8117022c04cc6a51c4e159c5b8408b802e022c39589fc811700fc27186a51cd600dc00f86431cf2022c046c01713fa00c45af408b8c6a292c5438b010cf208ac3f340378d4a1bf459640318d4a39ac311815709ca1bf473c80310da602bc0aa82bf0256392a00bc26d002e315c73c8a4a802f09b43528e270ace39e451f803f09c6005c16b86a51c4e15045dd86fd1cf2289411d801f05060c8418c8197006e28dc0498825013e00c201bc7830f421e241a585d10e82287c1728a110116282c05b40178c7200fc00f86a51c4e150473586210dfa39e41368a25018e28fc271859103021f143c4834b006e023451b8741143e074c251899f11560aa400b40378e6e1c8445587b7143e00dc5e482dd104a1bb4508408d890a074c0f2403f807e0a0c73c826d148500fe14189f50d4a39ac3118157007e0a0c73c8a4315ee02641398864807f1a9414186fd1646023435282831c4e150400f85690ace13940bd803f07a62df45b38b570b221cdc47c849701621e241a587bf018a21940af8abe816310145c482dd16f21dec55f403f8862123c3a087590ea61d5419f87690ef22df45b38591080a2e241ff82dd16f2181455f8c7d023a00fa046c28313e900c63528e270dfa39e426b83271195007e3528e6b0c460a0c0428157003e02344fa401f8062007c3528e6b0c4602140ab80b10d4a39ac31080850402007c31181571c4e09b4139881d064203ba058c26d139900c6018808d84da007a018c6a51cd6188c04281570062007c0c886fd13ae279c21886a50dfa39e47358623010a) (ReplayFast.packedGroup 6 0x119c04981e5105600e41158679000a00e4139886d007209cc4c2884910ca218441f864f01a9001e475808b0006001c00282330ad5001e01c8275000a2e1c01c827504e621bc04580030a820024369855b000e021404a82c30426024c2798c49086a07945818b7315122d844818591082a0a943d082af0bae1d5c2d8874113162cba003c08b028a000c2ad85e50586022c0ab862d0c5e0004377803904ea09cc4378145000e07cc0058c350eca240c24882510e45002e05a845711c2002c6494009807209d4139872b10dd001e01c827504e621bc04580030c46001c32b852d0e5600e413a854102ae391436982c70ab602140bd81690d2e234c5c28b7317121e245978b0310662d82003c08b000a000c2b580010cba106c210883d0c46055c722857f0a120cb45ef82c28007001401c8003035206841288009000e012c7468ddc800f000c0d481a1007209540038d7b02a2064413a800101760e340a0801316fd001e0028003035200e400482550322069c13a80010a9a17e4111852100be01cc03d8ccb1966003405d80e30186005c003400d8006069c0d48cd9007209cc0468cc10022047c0068cd1026e01fa006c0030352069c6828cd900720954665818f003a09cc00087650f82105c07788e9162a106409e838500c5002601c800304aa066c0d4827504e602340008009104235d42bf8145103a039400b89fe801306140454007803e2dfa001c003037e36540018021000e012c01c81bf00d6174c2fb8273027600340398d2d001205a400786730af2044c08b8a3c801f00e413982750006001c0068057037e01ac0468001103a030c0a089fe801b000c01085d30bee06fc002873d001e077c0f9800d1a59003e00280030042088c2e9400d800600240108007009604ec01c81bf00d609cc01a8113022e36344be85ea800f000c01085d30bee06fc002803904e6365400a8959014e006c6e5807b0446077c00381f31a5a00240074007800e000c0df80050042174c00a896f000217dc4ac80a70036372c00688d100f61cf46db820b0446077c25d86531b2a019c160801910f21f1c655828109fe3754463837f027a03f200dc4bb1b2a13147198dd4802b000c0df80210ba636541608005007209d4139800110de015400d887b044608b4039807b1a5a372c2b986cf05ea058c6ea801511fe045c5ee8d8c802b00e41398275000a000c0df80210ba6365400d822300e634b403d8dcb0ae625fc36882f91d9a019c6278c51036606e400c8015001201941d68060802b16540928123006600547058387005a05641d7401b80aa00e413a827310de000c0df80210ba6365403382c10bee023400081df03e607b40c58d2d00a20024011800f048e0a7c43c400f826a053401a81171b19000e0018cf5007209d413980010116003c4378d950036051472280ff0cd615fc073806b1af2374414b87091b1a375420084c3061e310a00dc08b000633d401c827504e6003c4378001004a1aac01380950afe039c0358d791ba20b0400d81851db5006e6ca8dbb00da00e413a8273000234b400d8d8d00620a646db81e112fd006e09c8081022e03340ae801b1ba9009e2ef808a804b022c0018cf5007209d4139800f10de009400285550595008e0ab8d5d052e046c6c6401389e61cc2001c003001e0154007803904ea00145c3803904ea003c2a880451455003e352803f1505000e01c8001001e012c1298cc500062564329803f017d000e01c827504e621bc007804b04a633142e985f7000a015400980b5003e000c4ed401f91ca0bfc43a8538802700e41298cc5000a09d4000876501862ed466783b302d220f4673828d14b1003e2e98005007209d4139808d0002003c4378013018200bc39984eb0e62301c1e8803d08d2279c1d68cef03a221d41864013807209d42fb800f000a2e1c2a88044801f00fc4ac86530c3e174c669896f000a00e4139808d103a01c403c802318ee2ca42fc879115422d8a002c03904e6000401480530d5200141a184b30ad20fec00f802710ca06440078cf50a8e00da007c01300720014029801708c209cc25983430ad2184c432819107f61aa400f802917b6187406589c705da011c08981bf001e01ba009c039000a014c737827309660d0c2b4886503221aa400f8027000202fc1fd8cc5037e35e2002c05307f6004c3cc807d00023af400281510151001602980290d5200e413a827310de014403e80011d7a2f6c084801300ea1cac515817b02d225143848049010e16c42f0800506aa1f445bf8043048a2dca021c64d03222dcc2a380a5008636346bc8dd51b96020404840438a8e1492002c94500fa0004029803904ea00a4354827310de0144395807518aa004c3d28bdb145605b42f280850092021c2f082bf02d2010c0bd883900b61cc45b98083000a24b416b8b03146a1d643a9833f0ed21df4026408780fa014c00087a500521aa401c827504e621bc0288ebd17b6004c51580430d3a239c2f880871786020a043c31d064203b2041c03904ea014c00986a9005209cc437805100ea1cac25340498786129a009c00100fa00a4029803904ea09cc43780750d521904183894504420fec16387091d7a161400985a706a2014c01486a9007209d4139886f00a22514110821d00ea1904183800107f601f416387091d7a161400985a70092)) (q (ReplayFast.packedGroup 4 0x9cc4378017065201a423086650c82001c002854d16ea2442004c00b0012000c002803904ea00fc2b5883d015a2d84496803904ea001400180070016002401f8b7f0ad620f4000800d032212ec0078329002203fc38480888023000c0048005007e06242b5400f8962373a006c72b007e02b404d8b608017002400180051cde15ac005818901fd002e0018007007209d41398e6f10de00043d28ebd08ae0174221831508710026003803904ea09cc0008c1310de0024005845705fe10e415f400b800e000401c827504e6304c4378003071a02ac001803904ea00140038273182621bc004800b0e5602145c3855b16e61644000838d001a01645818b61120602f4544400b800211a41e88709064e135a004c03904ea09cc609886f000e0ae411682d0800f001c001803904ea09cc046800910de002c00689fe8017002c01c827504e6002443780070006001404682c3001e115c3e580ab01da14ac1ec898b00ee028c492857c801f1e6410985410ad62dfc585819108ae03b4010807706420c9c18a86f7084a10a462a851513fe391441e82c702f63c0439e802b0382010408189410e1a2e6c6248bff0bf9003604a80aa801700e4003827500121b4c005892d08f5002e36984b0801339bc0468003009e005c217803904e6304c01f856708c2) (ReplayFast.packedGroup 1 0x8b07f6023401d8925007209d4139800910de06bc01c80010016002405f800304ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30269 : (runProg 6 (evenMask 217) (s30269,get4 s30269 0) p30269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h81 h84 h87 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4768,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),Z5425,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z6260,Z2196,Z2196⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨Z2319,Z6596,Z2319,Z2319⟩,(R u62 Z3182 62)⟩,⟨⟨Z621,(R (R Z5055 u63 63) u127 127),Z621,Z621⟩,⟨Z1808,(R (R Z5787 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2584,Z6864,Z2584,Z2584⟩,Z3456⟩,⟨⟨(R u20 Z879 20),Z5313,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1981 7),Z5869,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2769,Z7280,Z2769,Z2769⟩,Z3775⟩⟩,⟨⟨⟨Z141,Z4807,Z141,Z141⟩,⟨(R u96 Z1228 96),(R Z5473 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,(R Z6332 u80 80),Z2235,Z2235⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4955,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 Z1507 62),(R (R Z5724 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2391 126),Z6688,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3301 126)⟩,⟨⟨Z664,Z5215,Z664,Z664⟩,⟨(R u100 Z1860 100),Z5809,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2630,(R Z6933 u80 80),Z2630,Z2630⟩,Z3570⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z5335,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2806 126),Z7490,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3827⟩⟩,⟨⟨⟨Z293,Z4869,Z293,Z293⟩,⟨(R u28 Z1300 28),Z5499,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2258,Z6408,Z2258,Z2258⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z544 u67 67),Z5005,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u96 Z1641 96),Z5747,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2459,Z6746,Z2459,Z2459⟩,Z3333⟩,⟨⟨(R u7 Z719 7),Z5268,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1888,Z1888⟩,⟨Z2666,Z7055,Z2666,Z2666⟩,Z3665⟩,⟨⟨(R u20 Z993 20),Z5375,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z2067 100),Z6052,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2857,Z7603,Z2857,Z2857⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4893 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u92 92),Z5553,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2282 100),Z6480,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u28 Z3091 28)⟩,⟨⟨Z574,(R Z5032 u109 109),Z574,Z574⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨Z2507,Z6803,Z2507,Z2507⟩,Z3386⟩,⟨⟨(R Z782 u32 32),Z5295,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1945,(R (R Z5852 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u100 Z2700 100),Z7126,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3718⟩,⟨⟨Z1079,Z5398,Z1079,Z1079⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨Z2911,Z7809,Z2911,Z2911⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6280,Z2207,Z2207⟩,(R u57 Z2944 57)⟩,⟨⟨Z452,Z4941,Z452,Z452⟩,⟨Z1458,(R (R Z5586 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u62 Z2354 62),Z6636,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5197,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u100 Z1847 100),(R Z5792 u109 109),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2602,Z6880,Z2602,Z2602⟩,Z3472⟩,⟨⟨(R u81 Z899 81),(R Z5319 u109 109),(R u81 Z899 81),(R u81 Z899 81)⟩,⟨(R u7 Z1990 7),Z5890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2774 62),(R Z7294 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5483 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z6348 u80 80),Z2239,Z2239⟩,(R u121 Z2960 121)⟩,⟨⟨Z503,Z4964,Z503,Z503⟩,⟨(R u62 Z1519 62),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z683,(R (R Z5221 u63 63) u127 127),Z683,Z683⟩,⟨(R u100 Z1864 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2637,Z6957,Z2637,Z2637⟩,Z3609⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R (R Z5339 u63 63) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2024,Z6008,Z2024,Z2024⟩,⟨(R u126 Z2815 126),Z7500,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4875 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5506,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6432,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5752 u63 63) u127 127),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R Z2475 u64 64),Z6761,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1900,Z1900⟩,⟨Z2671,(R Z7069 u80 80),Z2671,Z2671⟩,Z3677⟩,⟨⟨Z1032,Z5379,Z1032,Z1032⟩,⟨(R u100 Z2073 100),Z6080,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2874 u87 87),Z7622,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4899,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u92 92),(R Z5561 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2286 100),Z6500,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3118⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5037,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u100 Z1752 100),(R (R Z5773 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2521 57),Z6807,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3415⟩,⟨⟨(R u81 (R u65 Z843 65) 81),Z5300,(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,⟨Z1952,Z5857,Z1952,Z1952⟩,⟨(R u100 Z2709 100),Z7164,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3733⟩,⟨⟨Z1101,Z5404,Z1101,Z1101⟩,⟨Z2162,Z6208,Z2162,Z2162⟩,⟨Z2920,Z7822,Z2920,Z2920⟩,(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4791 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2216,(R Z6296 u80 80),Z2216,Z2216⟩,(R u57 Z2948 57)⟩,⟨⟨Z460,Z4945,Z460,Z460⟩,⟨Z1469,Z5713,Z1469,Z1469⟩,⟨(R u62 Z2362 62),Z6652,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z5202,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨(R u100 Z1851 100),Z5798,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2610,Z6887,Z2610,Z2610⟩,Z3521⟩,⟨⟨(R u20 Z926 20),Z5324,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),Z5918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2783 62),Z7387,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3787⟩⟩,⟨⟨⟨Z247,(R (R Z4858 u63 63) u127 127),Z247,Z247⟩,⟨(R u121 Z1268 121),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6376,Z2243,Z2243⟩,(R u121 Z2964 121)⟩,⟨⟨Z519,Z4973,Z519,Z519⟩,⟨(R (R Z1577 u32 32) u63 63),Z5739,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6716 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3319⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5233,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1868 100),(R Z5817 u109 109),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2646,Z7014,Z2646,Z2646⟩,Z3632⟩,⟨⟨(R u20 Z983 20),Z5366,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2053 u36 36),Z6020,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,Z7563,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5538,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,Z6443,Z2274,Z2274⟩,(R u121 Z3046 121)⟩,⟨⟨Z555,Z5015,Z555,Z555⟩,⟨(R u1 Z1672 1),Z5758,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6777,Z2482,Z2482⟩,Z3359⟩,⟨⟨(R u71 Z748 71),Z5283,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5841,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u20 Z2679 20),(R Z7080 u80 80),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3696⟩,⟨⟨Z1047,Z5385,Z1047,Z1047⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z2878,Z7628,Z2878,Z2878⟩,Z3881⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4921,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1398 28),Z5566,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2297,Z6524,Z2297,Z2297⟩,(R Z3123 u92 92)⟩,⟨⟨Z599,Z5045,Z599,Z599⟩,⟨Z1779,Z5779,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3427⟩,⟨⟨(R u81 (R u65 Z851 65) 81),Z5305,(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,⟨Z1963,(R (R Z5861 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2731,(R Z7200 u80 80),Z2731,Z2731⟩,Z3739⟩,⟨⟨Z1108,Z5409,Z1108,Z1108⟩,⟨Z2180,Z6224,Z2180,Z2180⟩,⟨Z2925,Z7833,Z2925,Z2925⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1201 20),Z5468,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2224,(R Z6316 u80 80),Z2224,Z2224⟩,(R u121 Z2952 121)⟩,⟨⟨Z482,Z4949,Z482,Z482⟩,⟨Z1487,Z5719,Z1487,Z1487⟩,⟨(R u62 Z2368 62),Z6668,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3202 126)⟩,⟨⟨Z655,Z5206,Z655,Z655⟩,⟨(R u100 Z1856 100),Z5802,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2619,Z6918,Z2619,Z2619⟩,Z3531⟩,⟨⟨(R u20 Z971 20),Z5330,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2012 71),Z5964,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2790 62),(R Z7464 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3806⟩⟩,⟨⟨⟨Z270,Z4863,Z270,Z270⟩,⟨(R u121 (R u81 Z1279 81) 121),Z5494,(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,⟨Z2249,Z6395,Z2249,Z2249⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z538,Z4977,Z538,Z538⟩,⟨(R u96 Z1582 96),Z5743,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6733 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3323⟩,⟨⟨(R u7 Z710 7),Z5264,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1873,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1873,Z1873⟩,⟨Z2662,(R Z7038 u80 80),Z2662,Z2662⟩,Z3645⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z5371,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2059,Z6036,Z2059,Z2059⟩,⟨(R Z2850 u63 63),Z7584,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4888 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5548,Z1358,Z1358⟩,⟨Z2278,Z6460,Z2278,Z2278⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z563 28),(R (R Z5028 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1717,(R Z5762 u109 109),Z1717,Z1717⟩,⟨(R Z2503 u80 80),(R Z6791 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3376⟩,⟨⟨Z762,(R Z5289 u109 109),Z762,Z762⟩,⟨Z1928,Z5848,Z1928,Z1928⟩,⟨Z2694,Z7090,Z2694,Z2694⟩,Z3712⟩,⟨⟨Z1058,(R Z5390 u109 109),Z1058,Z1058⟩,⟨(R u121 Z2112 121),Z6120,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2902 u64 64),Z7632,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4007⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4930,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5576 u63 63) u127 127),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2310,Z6580,Z2310,Z2310⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,(R (R Z5050 u63 63) u127 127),Z609,Z609⟩,⟨Z1791,Z5783,Z1791,Z1791⟩,⟨Z2572,Z6827,Z2572,Z2572⟩,Z3445⟩,⟨⟨(R u81 Z859 81),(R (R Z5309 u63 63) u127 127),(R u81 Z859 81),(R u81 Z859 81)⟩,⟨Z1974,(R (R Z5865 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2741,Z7225,Z2741,Z2741⟩,Z3759⟩,⟨⟨(R Z1124 u94 94),(R (R Z5414 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,Z6240,Z2187,Z2187⟩,⟨Z2930,Z7848,Z2930,Z2930⟩,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4769,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z5427,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6268,Z2198,Z2198⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z405 1),(R (R Z4936 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1449,(R (R Z5583 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2320,Z6600,Z2320,Z2320⟩,(R u62 Z3183 62)⟩,⟨⟨Z623,(R (R Z5056 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z5788 u63 63) u127 127),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2585,Z6872,Z2585,Z2585⟩,Z3469⟩,⟨⟨Z882,Z5316,Z882,Z882⟩,⟨(R u7 Z1984 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2770,Z7287,Z2770,Z2770⟩,Z3776⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4809,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5474,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2236,(R Z6336 u80 80),Z2236,Z2236⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4956,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 Z1509 62),(R Z5725 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6695,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3302 126)⟩,⟨⟨Z666,Z5216,Z666,Z666⟩,⟨(R u100 Z1861 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2632,(R Z6937 u80 80),Z2632,Z2632⟩,Z3589⟩,⟨⟨(R u20 Z976 20),Z5336,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),Z5984,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),Z7497,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4870,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u28 Z1302 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,Z3018⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5006,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5748,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2461,(R Z6749 u80 80),Z2461,Z2461⟩,Z3335⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z5833 u109 109),Z1893,Z1893⟩,⟨Z2667,Z7059,Z2667,Z2667⟩,Z3666⟩,⟨⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R u100 Z2068 100),Z6056,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2863,Z7612,Z2863,Z2863⟩,Z3873⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4895,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),Z5557,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2283 100),Z6484,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R Z3092 u64 64)⟩,⟨⟨Z576,(R Z5034 u109 109),Z576,Z576⟩,⟨(R Z1735 u36 36),Z5769,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3388⟩,⟨⟨(R Z783 u32 32),Z5296,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1948,Z5854,Z1948,Z1948⟩,⟨Z2703,Z7149,Z2703,Z2703⟩,Z3719⟩,⟨⟨Z1081,Z5399,Z1081,Z1081⟩,⟨Z2157,Z6188,Z2157,Z2157⟩,⟨Z2914,Z7812,Z2914,Z2914⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4783 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z5459,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6284,Z2210,Z2210⟩,(R u57 Z2945 57)⟩,⟨⟨Z453,Z4942,Z453,Z453⟩,⟨Z1459,(R Z5709 u109 109),Z1459,Z1459⟩,⟨(R u62 Z2356 62),Z6640,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u62 Z3193 62)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z5198,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨(R u100 Z1848 100),(R Z5794 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,Z6881,Z2605,Z2605⟩,Z3501⟩,⟨⟨Z908,Z5321,Z908,Z908⟩,⟨(R u7 Z1992 7),(R Z5894 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),(R Z7298 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4825 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5484 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,(R u121 Z2961 121)⟩,⟨⟨Z514,(R (R Z4965 u63 63) u127 127),Z514,Z514⟩,⟨(R u62 Z1520 62),Z5732,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z6712,Z2402,Z2402⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z685,(R Z5227 u109 109),Z685,Z685⟩,⟨(R u100 Z1865 100),Z5814,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2642,Z6968,Z2642,Z2642⟩,Z3610⟩,⟨⟨(R u20 Z980 20),Z5363,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u126 Z2816 126),Z7518,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4876 u109 109),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5507 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,Z6436,Z2271,Z2271⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z552 28),(R (R Z5011 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5754,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2477 u64 64),Z6762,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3352⟩,⟨⟨(R u71 Z742 71),(R (R Z5276 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1918 u97 97) u109 109),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1918 u97 97) u109 109),(R (R Z1918 u97 97) u109 109)⟩,⟨(R u20 Z2673 20),(R Z7073 u80 80),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3689⟩,⟨⟨Z1038,Z5380,Z1038,Z1038⟩,⟨(R u100 Z2074 100),Z6083,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7625,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4900 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5562 u109 109),Z1393,Z1393⟩,⟨Z2287,Z6508,Z2287,Z2287⟩,(R Z3119 u92 92)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5039,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1755,Z5775,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3417⟩,⟨⟨(R u81 (R u65 Z845 65) 81),Z5301,(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨(R Z2714 u84 84),Z7172,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3735⟩,⟨⟨Z1102,Z5405,Z1102,Z1102⟩,⟨Z2169,Z6212,Z2169,Z2169⟩,⟨Z2921,Z7825,Z2921,Z2921⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z5465 u109 109),Z1182,Z1182⟩,⟨Z2219,(R Z6300 u80 80),Z2219,Z2219⟩,(R u121 Z2949 121)⟩,⟨⟨Z461,Z4946,Z461,Z461⟩,⟨Z1470,Z5714,Z1470,Z1470⟩,⟨(R u62 Z2364 62),Z6656,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3198 126)⟩,⟨⟨Z652,Z5203,Z652,Z652⟩,⟨(R u100 Z1852 100),Z5799,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2611,Z6888,Z2611,Z2611⟩,Z3524⟩,⟨⟨(R Z943 u17 17),Z5325,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u7 Z1997 7),Z5930,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2786 62),Z7396,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3801⟩⟩,⟨⟨⟨Z267,Z4859,Z267,Z267⟩,⟨(R u121 (R u81 Z1270 81) 121),Z5490,(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,⟨Z2245,Z6380,Z2245,Z2245⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z525,Z4974,Z525,Z525⟩,⟨(R (R Z1578 u32 32) u63 63),Z5740,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6729,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3320⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5234 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1869 100),(R Z5818 u109 109),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2658,Z7021,Z2658,Z2658⟩,Z3633⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z5367,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2054,Z6024,Z2054,Z2054⟩,⟨Z2826,Z7564,Z2826,Z2826⟩,Z3858⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1347 28),Z5540,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2275,Z6444,Z2275,Z2275⟩,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z556 28),Z5016,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1674 1),Z5759,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,(R Z6780 u80 80),Z2485,Z2485⟩,Z3372⟩,⟨⟨(R u71 Z749 71),(R (R Z5284 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u109 109),(R (R Z5842 u63 63) u127 127),(R (R (R Z1922 u69 69) u97 97) u109 109),(R (R (R Z1922 u69 69) u97 97) u109 109)⟩,⟨(R u20 Z2681 20),Z7082,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3707⟩,⟨⟨(R Z1049 u17 17),Z5386,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2881,Z7629,Z2881,Z2881⟩,Z3975⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4922,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5570,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2299,Z6528,Z2299,Z2299⟩,Z3124⟩,⟨⟨Z603,(R (R Z5046 u63 63) u127 127),Z603,Z603⟩,⟨(R Z1787 u36 36),Z5780,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u81 Z2548 81) 121),Z6815,(R u121 (R u81 Z2548 81) 121),(R u121 (R u81 Z2548 81) 121)⟩,Z3430⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R (R Z5306 u63 63) u127 127),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,⟨Z1971,(R (R Z5862 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2732,Z7212,Z2732,Z2732⟩,Z3741⟩,⟨⟨Z1114,Z5410,Z1114,Z1114⟩,⟨Z2183,Z6228,Z2183,Z2183⟩,⟨Z2927,Z7838,Z2927,Z2927⟩,(R (R Z4729 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4796,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1222 96),Z5469,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,(R Z6320 u80 80),Z2225,Z2225⟩,(R u121 Z2953 121)⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R Z1495 u94 94),Z5721,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2386 126),Z6672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3205 126)⟩,⟨⟨Z657,(R (R Z5207 u63 63) u127 127),Z657,Z657⟩,⟨(R u100 Z1857 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2620,Z6919,Z2620,Z2620⟩,Z3534⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5331,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2013 71),Z5968,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),(R Z7465 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩⟩,⟨⟨⟨Z271,Z4864,Z271,Z271⟩,⟨Z1288,Z5495,Z1288,Z1288⟩,⟨Z2252,Z6396,Z2252,Z2252⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z4978 u63 63) u127 127),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u96 Z1585 96),Z5744,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,Z3324⟩,⟨⟨(R u7 Z713 7),Z5265,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,(R Z5826 u109 109),Z1876,Z1876⟩,⟨Z2663,Z7039,Z2663,Z2663⟩,Z3647⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R (R Z5372 u63 63) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u100 Z2061 100),Z6040,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2851 u63 63),Z7586,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4889,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨(R u100 Z2279 100),Z6468,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z564,(R Z5029 u109 109),Z564,Z564⟩,⟨Z1720,(R Z5764 u109 109),Z1720,Z1720⟩,⟨(R Z2504 u80 80),Z6793,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3382⟩,⟨⟨Z771,(R Z5290 u109 109),Z771,Z771⟩,⟨Z1931,(R (R Z5849 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u100 Z2695 100),Z7092,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3713⟩,⟨⟨(R u81 Z1067 81),(R Z5393 u109 109),(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨(R (R (R Z2131 u73 73) u97 97) u109 109),Z6172,(R (R (R Z2131 u73 73) u97 97) u109 109),(R (R (R Z2131 u73 73) u97 97) u109 109)⟩,⟨(R Z2904 u64 64),Z7683,(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z4011⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5577,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2313,Z6584,Z2313,Z2313⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z615,Z5052,Z615,Z615⟩,⟨(R u100 Z1796 100),Z5784,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2579,Z6835,Z2579,Z2579⟩,Z3446⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨Z2744,Z7246,Z2744,Z2744⟩,Z3760⟩,⟨⟨(R Z1126 u94 94),Z5415,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z6244,Z2188,Z2188⟩,⟨(R u57 Z2933 57),Z7849,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4774,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z6272,Z2200,Z2200⟩,(R u57 Z2942 57)⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨Z1450,Z5584,Z1450,Z1450⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,(R u62 Z3190 62)⟩,⟨⟨Z625,Z5193,Z625,Z625⟩,⟨(R u100 Z1845 100),(R Z5789 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2586,Z6876,Z2586,Z2586⟩,Z3470⟩,⟨⟨(R u81 Z895 81),Z5317,(R u81 Z895 81),(R u81 Z895 81)⟩,⟨(R u7 Z1986 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2771,Z7292,Z2771,Z2771⟩,Z3778⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4812 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1235,(R (R Z5480 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2237,(R Z6340 u80 80),Z2237,Z2237⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z492 u66 66),Z4959,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u62 Z1510 62),(R Z5726 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6700,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z667,Z5218,Z667,Z667⟩,⟨(R u100 Z1862 100),Z5811,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2634,Z6955,Z2634,Z2634⟩,Z3595⟩,⟨⟨(R u20 Z977 20),Z5337,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2022 71),Z5988,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),Z7498,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4872,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1313,Z5504,Z1313,Z1313⟩,⟨(R Z2267 u36 36),Z6424,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z546,Z5007,Z546,Z546⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5749 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2463,Z6751,Z2463,Z2463⟩,Z3337⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1894,Z1894⟩,⟨Z2668,Z7066,Z2668,Z2668⟩,Z3670⟩,⟨⟨Z1025,Z5377,Z1025,Z1025⟩,⟨(R u100 Z2069 100),Z6068,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2872 u127 127),Z7620,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4897 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u92 92),(R (R Z5558 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2284,Z6488,Z2284,Z2284⟩,Z3105⟩,⟨⟨Z581,(R (R (R Z5035 u63 63) u109 109) u127 127),Z581,Z581⟩,⟨(R u100 Z1749 100),Z5771,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3390⟩,⟨⟨(R Z784 u32 32),(R (R Z5297 u63 63) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨(R u100 Z2704 100),Z7155,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3722⟩,⟨⟨Z1082,Z5401,Z1082,Z1082⟩,⟨Z2159,Z6192,Z2159,Z2159⟩,⟨Z2916,Z7817,Z2916,Z2916⟩,(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,(R u57 Z2946 57)⟩,⟨⟨Z456,Z4943,Z456,Z456⟩,⟨Z1461,Z5710,Z1461,Z1461⟩,⟨(R u62 Z2358 62),Z6644,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5199,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u100 Z1849 100),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2607,Z6882,Z2607,Z2607⟩,Z3509⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5322,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u7 Z1993 7),Z5902,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2780 62),Z7330,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4853,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5485 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2241,Z6356,Z2241,Z2241⟩,(R u121 Z2962 121)⟩,⟨⟨Z515,(R Z4971 u109 109),Z515,Z515⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R Z2425 u63 63),Z6713,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3317⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5229,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1866 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2644,Z6969,Z2644,Z2644⟩,Z3613⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z5364,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2044,Z6014,Z2044,Z2044⟩,⟨(R u126 Z2818 126),Z7520,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4879 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5508 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2272,Z6440,Z2272,Z2272⟩,(R u57 Z3033 57)⟩,⟨⟨Z553,(R Z5013 u109 109),Z553,Z553⟩,⟨(R u1 Z1663 1),Z5755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),(R Z6764 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3353⟩,⟨⟨(R u71 Z745 71),(R Z5277 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u109 109),Z5839,(R (R (R Z1919 u69 69) u97 97) u109 109),(R (R (R Z1919 u69 69) u97 97) u109 109)⟩,⟨(R u20 Z2675 20),(R Z7077 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3690⟩,⟨⟨(R Z1044 u17 17),(R (R Z5381 u63 63) u127 127),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u100 Z2075 100),Z6084,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7626,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4902 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5564 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u100 Z2288 100),Z6512,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5040,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5777,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u121 Z2538 121),Z6812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3422⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R (R Z5302 u63 63) u127 127),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,⟨Z1955,(R (R Z5859 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2722,(R Z7198 u80 80),Z2722,Z2722⟩,Z3737⟩,⟨⟨Z1103,Z5406,Z1103,Z1103⟩,⟨Z2171,Z6216,Z2171,Z2171⟩,⟨Z2923,Z7826,Z2923,Z2923⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1194 20),Z5466,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2220,(R Z6304 u80 80),Z2220,Z2220⟩,(R u121 Z2950 121)⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨Z1472,Z5715,Z1472,Z1472⟩,⟨(R u62 Z2365 62),Z6660,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3200 126)⟩,⟨⟨Z653,Z5204,Z653,Z653⟩,⟨(R u100 Z1854 100),Z5800,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2612,Z6892,Z2612,Z2612⟩,Z3525⟩,⟨⟨(R u81 Z958 81),(R (R Z5326 u63 63) u127 127),(R u81 Z958 81),(R u81 Z958 81)⟩,⟨(R u71 Z2007 71),Z5950,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2787 62),(R Z7421 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3803⟩⟩,⟨⟨⟨Z268,Z4861,Z268,Z268⟩,⟨(R u121 Z1274 121),Z5491,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,Z6384,Z2246,Z2246⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z526,Z4975,Z526,Z526⟩,⟨(R Z1579 u63 63),Z5741,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6731,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3321⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R u100 Z1870 100),(R Z5819 u109 109),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2660,Z7023,Z2660,Z2660⟩,Z3642⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z5369,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z2055 u36 36),Z6028,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2828,Z7566,Z2828,Z2828⟩,Z3859⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1349 28),(R (R Z5541 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2276 100),Z6448,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u28 Z558 28),Z5019,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1675 1),(R (R Z5760 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2501,(R Z6789 u80 80),Z2501,Z2501⟩,Z3373⟩,⟨⟨(R u71 Z751 71),(R Z5287 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u109 109),Z5845,(R (R (R Z1923 u69 69) u97 97) u109 109),(R (R (R Z1923 u69 69) u97 97) u109 109)⟩,⟨(R u20 Z2684 20),Z7084,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3708⟩,⟨⟨(R u81 Z1054 81),Z5388,(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2899 u64 64),Z7630,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z3991⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4927,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R Z5571 u63 63) u127 127),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2304,Z6532,Z2304,Z2304⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z605,Z5048,Z605,Z605⟩,⟨(R Z1788 u36 36),Z5781,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u81 Z2551 81) 121),Z6816,(R u121 (R u81 Z2551 81) 121),(R u121 (R u81 Z2551 81) 121)⟩,Z3441⟩,⟨⟨(R u81 (R u65 Z854 65) 81),Z5307,(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,⟨Z1972,Z5863,Z1972,Z1972⟩,⟨Z2735,Z7213,Z2735,Z2735⟩,Z3754⟩,⟨⟨Z1115,(R (R Z5411 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2185,Z6232,Z2185,Z2185⟩,⟨Z2928,Z7841,Z2928,Z2928⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4798 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1223 96),Z5470,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2230,(R Z6324 u80 80),Z2230,Z2230⟩,(R u121 Z2954 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z4951 u63 63) u127 127),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R Z1496 u94 94),Z5722,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2388 126),Z6680,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3207 126)⟩,⟨⟨Z658,Z5208,Z658,Z658⟩,⟨(R u100 Z1858 100),Z5807,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩,Z3564⟩,⟨⟨(R u20 Z973 20),Z5333,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2016 71),(R Z5972 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2800 126),(R Z7472 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3824⟩⟩,⟨⟨⟨Z288,Z4866,Z288,Z288⟩,⟨(R u28 Z1289 28),Z5496,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5002,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1591,Z5745,Z1591,Z1591⟩,⟨Z2456,Z6737,Z2456,Z2456⟩,Z3325⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1879,Z1879⟩,⟨Z2664,Z7050,Z2664,Z2664⟩,Z3651⟩,⟨⟨(R u20 Z989 20),Z5373,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z2062 100),(R Z6044 u80 80),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2852,Z7587,Z2852,Z2852⟩,Z3863⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z4891,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1384,(R (R Z5550 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2280,Z6472,Z2280,Z2280⟩,(R Z3069 u127 127)⟩,⟨⟨(R u28 Z565 28),(R Z5030 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1729,(R Z5766 u109 109),Z1729,Z1729⟩,⟨(R Z2505 u80 80),Z6795,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3384⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1936,Z5850,Z1936,Z1936⟩,⟨Z2697,Z7105,Z2697,Z2697⟩,Z3715⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2136,(R Z6176 u80 80),Z2136,Z2136⟩,⟨Z2908,Z7703,Z2908,Z2908⟩,Z4015⟩⟩,⟨⟨⟨(R Z386 u80 80),Z4932,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1410 28),Z5579,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2316,Z6588,Z2316,Z2316⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z618,(R (R Z5053 u63 63) u127 127),Z618,Z618⟩,⟨(R u100 Z1797 100),(R (R Z5785 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2581,Z6837,Z2581,Z2581⟩,Z3452⟩,⟨⟨(R u20 Z875 20),(R (R Z5311 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1976,(R (R Z5867 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2766,Z7262,Z2766,Z2766⟩,Z3762⟩,⟨⟨(R Z1127 u94 94),(R (R Z5416 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨(R u57 Z2935 57),Z7851,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4778,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,Z6276,Z2206,Z2206⟩,(R u57 Z2943 57)⟩,⟨⟨Z450,Z4938,Z450,Z450⟩,⟨Z1455,(R (R Z5585 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u62 Z2351 62),Z6632,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 Z3191 62)⟩,⟨⟨Z628,Z5194,Z628,Z628⟩,⟨(R u100 Z1846 100),(R Z5790 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2596,Z6878,Z2596,Z2596⟩,Z3471⟩,⟨⟨(R u81 Z897 81),Z5318,(R u81 Z897 81),(R u81 Z897 81)⟩,⟨(R u7 Z1987 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,(R Z7293 u80 80),Z2772,Z2772⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4820,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R u57 Z1239 57),(R Z5481 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z6344 u80 80),Z2238,Z2238⟩,(R u121 Z2959 121)⟩,⟨⟨Z493,Z4962,Z493,Z493⟩,⟨(R u62 Z1518 62),(R Z5730 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2396 u109 109),Z6704,(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R u126 Z3304 126)⟩,⟨⟨Z675,Z5220,Z675,Z675⟩,⟨(R u100 Z1863 100),Z5812,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2635,Z6956,Z2635,Z2635⟩,Z3596⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z5338,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u71 Z2023 71),Z6004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2812 126),Z7499,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4874,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1322,(R (R Z5505 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2269,Z6428,Z2269,Z2269⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z549 28),Z5008,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5750,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2472,Z6760,Z2472,Z2472⟩,Z3341⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R Z5835 u109 109),Z1897,Z1897⟩,⟨(R u20 Z2670 20),(R Z7068 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3675⟩,⟨⟨Z1027,Z5378,Z1027,Z1027⟩,⟨Z2070,Z6076,Z2070,Z2070⟩,⟨(R (R Z2873 u87 87) u127 127),Z7621,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4898,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u92 92),(R Z5559 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2285 100),Z6492,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3114⟩,⟨⟨Z587,Z5036,Z587,Z587⟩,⟨(R u100 Z1750 100),Z5772,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3413⟩,⟨⟨(R u81 (R u65 Z840 65) 81),Z5299,(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,⟨Z1950,(R (R Z5856 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u100 Z2706 100),Z7161,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3732⟩,⟨⟨Z1098,(R (R Z5402 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2161,Z6200,Z2161,Z2161⟩,⟨Z2917,Z7821,Z2917,Z2917⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4790,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,Z6292,Z2213,Z2213⟩,(R u57 Z2947 57)⟩,⟨⟨Z459,(R Z4944 u109 109),Z459,Z459⟩,⟨Z1464,Z5711,Z1464,Z1464⟩,⟨(R u62 Z2360 62),Z6648,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z5201,(R (R (R Z650 u69 69) u73 73) u109 109),(R (R (R Z650 u69 69) u73 73) u109 109)⟩,⟨(R u100 Z1850 100),Z5796,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2608,Z6883,Z2608,Z2608⟩,Z3519⟩,⟨⟨(R u20 Z922 20),Z5323,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1995 7),Z5906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4855,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5486 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,(R u121 Z2963 121)⟩,⟨⟨Z518,Z4972,Z518,Z518⟩,⟨(R Z1574 u32 32),(R (R Z5737 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2427 u63 63),Z6715,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3318⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5230,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1867 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2645,Z6970,Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u20 Z982 20),(R Z5365 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2052 u36 36),Z6016,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2821,Z7561,Z2821,Z2821⟩,Z3840⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,(R Z5534 u109 109),Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6441,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z554 28),Z5014,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1666 1),Z5757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z6766,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3355⟩,⟨⟨(R u71 Z746 71),Z5278,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5840,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2677,(R Z7079 u80 80),Z2677,Z2677⟩,Z3691⟩,⟨⟨(R Z1046 u17 17),Z5383,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2080,Z6086,Z2080,Z2080⟩,⟨(R (R Z2877 u87 87) u127 127),Z7627,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4903 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1397 28),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2291,Z6516,Z2291,Z2291⟩,(R Z3121 u92 92)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5041 u63 63) u127 127),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1765,(R (R Z5778 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 (R u81 Z2542 81) 121),Z6813,(R u121 (R u81 Z2542 81) 121),(R u121 (R u81 Z2542 81) 121)⟩,Z3425⟩,⟨⟨(R u81 (R u65 Z849 65) 81),Z5303,(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨Z2723,(R Z7199 u80 80),Z2723,Z2723⟩,Z3738⟩,⟨⟨Z1105,(R (R Z5407 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2175,Z6220,Z2175,Z2175⟩,⟨Z2924,Z7832,Z2924,Z2924⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1195 20),Z5467,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2222,(R Z6308 u80 80),Z2222,Z2222⟩,(R u121 Z2951 121)⟩,⟨⟨Z479,Z4948,Z479,Z479⟩,⟨Z1485,(R (R Z5716 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u62 Z2367 62),Z6664,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3201 126)⟩,⟨⟨Z654,Z5205,Z654,Z654⟩,⟨(R u100 Z1855 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2613,Z6914,Z2613,Z2613⟩,Z3528⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5329,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2010 71),Z5956,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2789 62),(R Z7463 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3805⟩⟩,⟨⟨⟨Z269,Z4862,Z269,Z269⟩,⟨(R u121 (R u81 Z1276 81) 121),(R (R Z5493 u63 63) u127 127),(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,⟨Z2248,Z6392,Z2248,Z2248⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z529,Z4976,Z529,Z529⟩,⟨(R u96 Z1580 96),(R (R Z5742 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2452 u127 127),Z6732,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3322⟩,⟨⟨(R u7 Z707 7),Z5263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z5821 u109 109),Z1871,Z1871⟩,⟨Z2661,Z7036,Z2661,Z2661⟩,Z3644⟩,⟨⟨(R u20 Z986 20),Z5370,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z2057 100),Z6032,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2848,Z7576,Z2848,Z2848⟩,Z3860⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4887,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1351 28),(R Z5543 u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u100 Z2277 100),Z6452,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z560 28),(R (R Z5020 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1712,(R Z5761 u109 109),Z1712,Z1712⟩,⟨(R Z2502 u80 80),(R Z6790 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3375⟩,⟨⟨(R Z754 u80 80),(R Z5288 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1924,(R (R Z5846 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2693,Z7088,Z2693,Z2693⟩,Z3710⟩,⟨⟨(R u81 Z1056 81),(R (R Z5389 u63 63) u127 127),(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨(R u57 Z2095 57),(R Z6112 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2900 u64 64),Z7631,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z3995⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4929 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1404 28),Z5575,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2308,Z6576,Z2308,Z2308⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z606,Z5049,Z606,Z606⟩,⟨(R Z1790 u36 36),(R (R Z5782 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2560,Z6817,Z2560,Z2560⟩,Z3443⟩,⟨⟨(R u81 (R u65 Z856 65) 81),Z5308,(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,⟨Z1973,Z5864,Z1973,Z1973⟩,⟨Z2740,Z7224,Z2740,Z2740⟩,Z3756⟩,⟨⟨Z1118,Z5412,Z1118,Z1118⟩,⟨Z2186,(R Z6236 u80 80),Z2186,Z2186⟩,⟨Z2929,Z7842,Z2929,Z2929⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1224,(R (R Z5472 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2233,(R Z6328 u80 80),Z2233,Z2233⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4952,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R Z1498 u94 94),Z5723,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2390 126),Z6684,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z663,Z5212,Z663,Z663⟩,⟨(R u100 Z1859 100),Z5808,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2625,(R Z6932 u80 80),Z2625,Z2625⟩,Z3566⟩,⟨⟨(R u20 Z974 20),Z5334,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),(R Z7488 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3825⟩⟩,⟨⟨⟨Z289,(R (R Z4867 u63 63) u127 127),Z289,Z289⟩,⟨(R u28 Z1291 28),(R (R Z5498 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z6404,Z2255,Z2255⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5004 u109 109),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5746 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2458,Z6745,Z2458,Z2458⟩,Z3328⟩,⟨⟨(R u7 Z716 7),(R (R Z5267 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,(R Z5828 u109 109),Z1885,Z1885⟩,⟨Z2665,Z7054,Z2665,Z2665⟩,Z3663⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5374 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2064,Z6048,Z2064,Z2064⟩,⟨Z2854,Z7602,Z2854,Z2854⟩,Z3866⟩⟩,⟨⟨⟨Z334,Z4892,Z334,Z334⟩,⟨Z1386,Z5552,Z1386,Z1386⟩,⟨Z2281,Z6476,Z2281,Z2281⟩,Z3071⟩,⟨⟨(R u28 Z566 28),(R Z5031 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1730,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1730,Z1730⟩,⟨(R Z2506 u80 80),Z6802,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3385⟩,⟨⟨Z780,Z5292,Z780,Z780⟩,⟨Z1937,(R (R Z5851 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u100 Z2698 100),Z7116,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3716⟩,⟨⟨Z1076,Z5397,Z1076,Z1076⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,⟨Z2910,Z7717,Z2910,Z2910⟩,(R Z4019 u109 109)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4933,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5580 u63 63) u127 127),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2318,Z6592,Z2318,Z2318⟩,(R u62 Z3181 62)⟩,⟨⟨Z620,Z5054,Z620,Z620⟩,⟨(R u100 Z1799 100),Z5786,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2582,Z6854,Z2582,Z2582⟩,Z3454⟩,⟨⟨(R u20 Z877 20),(R (R Z5312 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,(R (R Z5868 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2767,Z7263,Z2767,Z2767⟩,Z3763⟩,⟨⟨(R Z1128 u94 94),(R (R Z5417 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z6252,Z2194,Z2194⟩,(R u57 Z2938 57),(R (R Z4750 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30269 ok30269)
