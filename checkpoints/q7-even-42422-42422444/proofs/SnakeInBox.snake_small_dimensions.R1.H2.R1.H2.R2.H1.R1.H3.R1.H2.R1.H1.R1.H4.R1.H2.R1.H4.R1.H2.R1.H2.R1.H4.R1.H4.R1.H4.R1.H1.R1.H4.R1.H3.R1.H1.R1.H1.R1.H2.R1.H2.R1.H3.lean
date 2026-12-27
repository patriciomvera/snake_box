import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s9442 : Store4 := (node (node (node (node (node (lf 1335429) (lf 1941693) (lf 1335429) (lf 1335429)) (node (lf 1044931881714614408) (lf 3457387) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 55531042054213) (lf 13691240524) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 1130517865746268182) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8707709976289488486564) (lf 917528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 136354475212896) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394278) (lf 138001461362750) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 47832447000599) (lf 3522861) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 123156845821996) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054807) (lf 900822184887795736) (lf 6376054807) (lf 6376054807)) (node (lf 15906480301) (lf 91269801017382) (lf 15906480301) (lf 15906480301))) (node (node (lf 1318945) (lf 3539277) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 112163071557696) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 136347898544240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056403) (lf 111061681520676) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 3252619) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436416009) (lf 136353669906516) (lf 5436416009) (lf 5436416009)) (node (lf 1013431976714698912) (lf 138001461231678) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9731940489) (lf 3227927) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 109961632350236) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 15301853284) (lf 16040714443) (lf 16040714443)) (node (lf 136904835916005) (lf 138003608846430) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143619751945) (lf 3473717) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 11543756844) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868629) (lf 1008905280094470196) (lf 16711868629) (lf 16711868629)) (node (lf 131407344681134) (lf 111061681405988) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 123158188531856) (lf 3539285) (lf 123158188531856) (lf 123158188531856)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 138002266390536) (lf 14832853197) (lf 14832853197)) (node (lf 2007269) (lf 909831589339840548) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11074117765) (lf 1040449) (lf 11074117765) (lf 11074117765)) (node (lf 20133027876) (lf 10469212184) (lf 20133027876) (lf 20133027876)) (node (lf 1053962173398221003) (lf 125358687682646) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 57731139018789) (lf 138004682457198) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3522845) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 119857237147676) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 136355146301546) (lf 1728595) (lf 1728595)) (node (lf 24294285410) (lf 138002266832958) (lf 24294285410) (lf 24294285410))) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239497) (lf 1116998268758130752) (lf 15101239497) (lf 15101239497)) (node (lf 62129856716849) (lf 122057200336990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15235113123) (lf 3391835) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 13422690376) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 138001863770180) (lf 1826911) (lf 1826911)) (lf 2056427))) (node (node (node (lf 17717329929) (lf 925793) (lf 17717329929) (lf 17717329929)) (node (lf 130303739125901) (lf 14362001432) (lf 130303739125901) (lf 130303739125901)) (node (lf 182524299550788) (lf 14630649946) (lf 182524299550788) (lf 182524299550788)) (node (lf 9003074085041039229092) (lf 138000119136292) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46731190542357) (lf 3375405) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 109962706092076) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 16644030584) (lf 14698586323) (lf 14698586323)) (node (lf 15906726093) (lf 138004280197224) (lf 15906726093) (lf 15906726093))) (node (node (lf 156132798865428) (lf 3375437) (lf 156132798865428) (lf 156132798865428)) (node (lf 2039989) (lf 117659958689846) (lf 2039989) (lf 2039989)) (node (lf 190221820584018) (lf 963880279876485192) (lf 190221820584018) (lf 190221820584018)) (node (lf 2056437) (lf 127556905959528) (lf 2056437) (lf 2056437))) (node (node (lf 19730448423) (lf 3514795) (lf 19730448423) (lf 19730448423)) (node (lf 14161633475) (lf 123158993305676) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982670) (lf 1130491477466808342) (lf 122610177982670) (lf 122610177982670)) (lf 2056413)))) (node (node (node (node (lf 1597573) (lf 1126034063100707004) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 3506539) (lf 129205167022243) (lf 129205167022243)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 137999850618918) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 94568469331996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 15033417824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720846502) (lf 138001864015940) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 152835740336151) (lf 3178801) (lf 152835740336151) (lf 152835740336151)) (node (lf 169328347856916) (lf 128654404042796) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 109958679560216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1067481769849749676) (lf 11409768588) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 53328528777241) (lf 3375445) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559227) (lf 128655746220096) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 137998105640968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056371) (lf 13557383322) (lf 2056371) (lf 2056371)))) (node (node (node (lf 9463472261) (lf 1040505) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15638012041) (lf 14228111444) (lf 15638012041) (lf 15638012041)) (node (lf 1859683) (lf 138001863884868) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3440925) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 112160655638556) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 15435956326) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638257893) (lf 138004279935080) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544503578646) (lf 109963242962996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101255881) (lf 1008905281033994292) (lf 15101255881) (lf 15101255881)) (node (lf 62129856913457) (lf 107763549175876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476967587) (lf 3359063) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 116561655005256) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1130517864806744072) (lf 14832853149) (lf 14832853149)) (node (lf 2007253) (lf 1071967772995338276) (lf 2007253) (lf 2007253)))) (node (node (node (lf 13221601413) (lf 991345) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 11543085080) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053962173263995074) (lf 126458199326806) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1603338648727339076) (lf 138000119103520) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 123155772080156) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 15704506474) (lf 5839167571) (lf 5839167571)) (node (lf 131407546245291) (lf 1130517868833275972) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 156132798865428) (lf 3473723) (lf 156132798865428) (lf 156132798865428)) (node (lf 1581239) (lf 12080513076) (lf 1581239) (lf 1581239)) (node (lf 16711950549) (lf 105561572900928) (lf 16711950549) (lf 16711950549)) (node (lf 7583965233) (lf 111062486712368) (lf 7583965233) (lf 7583965233))) (node (node (lf 1351717) (lf 3440987) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 136352864600136) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701911) (lf 1130485979774369812) (lf 69825498701911) (lf 69825498701911)) (lf 2056411))) (node (node (node (lf 900799099506311300) (lf 925761) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 14630469656) (lf 130304007577741) (lf 130304007577741)) (node (lf 22280798285) (lf 125359358771296) (lf 22280798285) (lf 22280798285)) (node (lf 9003056068993060733092) (lf 138000119152678) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 3440941) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647124) (lf 98963563118616) (lf 186922681647124) (lf 186922681647124)) (node (lf 15906726061) (lf 138004682850414) (lf 15906726061) (lf 15906726061))) (node (node (lf 88521223397517) (lf 3440973) (lf 88521223397517) (lf 88521223397517)) (node (lf 2040001) (lf 123157516910646) (lf 2040001) (lf 2040001)) (node (lf 23220437083) (lf 1008922872280514644) (lf 23220437083) (lf 23220437083)) (node (lf 2056439) (lf 130855440842862) (lf 2056439) (lf 2056439))) (node (node (lf 19730841639) (lf 3424613) (lf 19730841639) (lf 19730841639)) (node (lf 1613893) (lf 128656551526476) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 138000119021590) (lf 6510338129) (lf 6510338129)) (lf 2056381)))) (node (node (node (node (lf 1335443) (lf 8523735103) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 3539307) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436416069) (lf 128657088397396) (lf 5436416069) (lf 5436416069)) (node (lf 15101321377) (lf 16845717658) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 98966515908636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 15301738596) (lf 14027448523) (lf 14027448523)) (node (lf 66528037642341) (lf 16845979818) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13745439023113) (lf 3244337) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347742228) (lf 11543642156) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951382) (lf 109959619084312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1957999) (lf 13557252236) (lf 1957999) (lf 1957999))) (node (node (lf 1297071879269613592) (lf 3424597) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12953559213) (lf 12885819456) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1130485978969063432) (lf 15101305051) (lf 15101305051)) (node (lf 1728691) (lf 111062084255780) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000343173) (lf 1040497) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 119861129461846) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7181475939) (lf 16845979802) (lf 7181475939) (lf 7181475939))) (node (node (lf 14026940557) (lf 3473693) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 116558702215196) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 15436071014) (lf 62127843418185) (lf 62127843418185)) (node (lf 1925227) (lf 138004682588270) (lf 1925227) (lf 1925227))) (node (node (lf 119859250954395) (lf 3424567) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292327) (lf 112162266251316) (lf 12819292327) (lf 12819292327)) (node (lf 16711950551) (lf 1035927978309894198) (lf 16711950551) (lf 16711950551)) (node (lf 7584211025) (lf 13557383308) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013838499) (lf 3408215) (lf 12013838499) (lf 12013838499)) (node (lf 105565935583406) (lf 123158724870216) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 137998642544660) (lf 15101305037) (lf 15101305037)) (node (lf 7986667575) (lf 111062486958128) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1122439) (lf 991329) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 13690830872) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173398212802) (lf 14362214486) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1603338648727339044) (lf 138002266587168) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 10469900316) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 16643981424) (lf 6107603027) (lf 6107603027)) (node (lf 130307900137643) (lf 138002669584464) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 19059179549) (lf 3506491) (lf 19059179549) (lf 19059179549)) (node (lf 16711688375) (lf 12080627764) (lf 16711688375) (lf 16711688375)) (node (lf 16711852233) (lf 1116998269160849472) (lf 16711852233) (lf 16711852233)) (node (lf 811059) (lf 111063426236478) (lf 811059) (lf 811059))) (node (node (lf 55528894341157) (lf 3473755) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 116561923440716) (lf 12953575585) (lf 12953575585)) (node (lf 69825364451415) (lf 1130491477332590612) (lf 69825364451415) (lf 69825364451415)) (lf 2056379))) (node (node (node (lf 918828891648401540) (lf 794689) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 15033171992) (lf 103915460010125) (lf 103915460010125)) (node (lf 22280773700) (lf 128657893703776) (lf 22280773700) (lf 22280773700)) (node (lf 7449927719) (lf 138002266636326) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 3457325) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 116559775957036) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 98964502642712) (lf 186922681532436) (lf 186922681532436)) (node (lf 15906676941) (lf 111060070760456) (lf 15906676941) (lf 15906676941))) (node (node (lf 8117414157133615939724) (lf 3457357) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 21072666674) (lf 12214730806) (lf 21072666674) (lf 21072666674)) (node (lf 23220412498) (lf 1008922873220038740) (lf 23220412498) (lf 23220412498)) (node (lf 2023635) (lf 999913475881549904) (lf 2023635) (lf 2023635))) (node (node (lf 1908901) (lf 3359083) (lf 1908901) (lf 1908901)) (node (lf 46734412161093) (lf 13691125836) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1130511268676403222) (lf 53332689952801) (lf 53332689952801)) (lf 2007277)))) (node (node (node (node (lf 1597587) (lf 8523604031) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 3482023) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 4899512329) (lf 14227996756) (lf 4899512329) (lf 4899512329)) (node (lf 15101206689) (lf 138000521707568) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695919) (lf 3293449) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 100066027552796) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 62129454227529) (lf 138002669322320) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143619768329) (lf 3424565) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 8264961099116549947444) (lf 14430150857) (lf 14430150857)) (node (lf 69826572574827) (lf 130852219617390) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 123708011454621) (lf 3473749) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559197) (lf 12885934144) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 138000118906888) (lf 14832853205) (lf 14832853205)) (node (lf 2040053) (lf 999892586771234852) (lf 2040053) (lf 2040053)))) (node (node (node (lf 10000375941) (lf 1040481) (lf 10000375941) (lf 10000375941)) (node (lf 20133052461) (lf 3383707) (lf 20133052461) (lf 20133052461)) (node (lf 1053955576194228418) (lf 123159664394326) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7181492323) (lf 138003608715358) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027071633) (lf 3490077) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 117658213859356) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 15704391786) (lf 62128917192781) (lf 62128917192781)) (node (lf 24294309995) (lf 1130534360165761072) (lf 24294309995) (lf 24294309995))) (node (node (lf 119859250946194) (lf 3359035) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819292311) (lf 116560312827956) (lf 12819292311) (lf 12819292311)) (node (lf 16711868617) (lf 1008908579568877626) (lf 16711868617) (lf 16711868617)) (node (lf 7584210993) (lf 114360618942544) (lf 7584210993) (lf 7584210993))) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 125357748158536) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101304989) (lf 16845717644) (lf 15101304989) (lf 15101304989)) (node (lf 16712130791) (lf 127556906205288) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 17716936713) (lf 991297) (lf 17716936713) (lf 17716936713)) (node (lf 130303739125925) (lf 14227767320) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 1603338648727093284) (lf 1130517866417356832) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (node (lf 167133284016172) (lf 10470015004) (lf 167133284016172) (lf 167133284016172)) (node (lf 6107619411) (lf 1032304) (lf 6107619411) (lf 6107619411)) (node (lf 15906726117) (lf 138003609108574) (lf 15906726117) (lf 15906726117))) (node (node (lf 19059154964) (lf 3547567) (lf 19059154964) (lf 19059154964)) (node (lf 1581237) (lf 116560447045686) (lf 1581237) (lf 1581237)) (node (lf 16711950537) (lf 963880278936961096) (lf 16711950537) (lf 16711950537)) (node (lf 679987) (lf 122059347820638) (lf 679987) (lf 679987))) (node (node (lf 8412526040113556504708) (lf 3318163) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373646) (lf 138002266488852) (lf 123160269373646) (lf 123160269373646)) (lf 2056429))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739076749) (lf 15301640216) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 15033303136) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365787996386) (lf 138000521838640) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 954862087049461892) (lf 3506477) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 117659287601196) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 900819985864507416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15906676909) (lf 111062084026376) (lf 15906676909) (lf 15906676909))) (node (node (lf 8117414157133615890572) (lf 3490125) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911211163) (lf 12483166266) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1035953266137808996) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056419) (lf 93469495476260) (lf 2056419) (lf 2056419))) (node (node (lf 1908873) (lf 3441003) (lf 1908873) (lf 1908873)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338081) (lf 138002266505238) (lf 6510338081) (lf 6510338081)) (lf 1941725)))))
set_option maxRecDepth 524288 in
private def p9442 : Prog := (q (q (ReplayFast.packedGroup 6 0x3b417983270642040c0a8830881db0a0c03e811b025a047405580c106360bb40818155060503060ab815305de040c17540af837e0ae41608157058d023e05781af050a0a0c04e807d0212023a057c0af039e023a057c23f00fa073408d4015802a06f417e820d0601005600a8325041a0ca200ac01501820bf40dc832f058a02a403a80af050903060e082fc802b03b406081010376070417d82e9015209fc0ac801504260bfa00ac14f05ee055417a80150529030603a80910476091c08681d50181043603a80910472016c054823b014606540d2811f0436036c086411f866206e417f410181da0ae415d81b9058602a413f81590202045610982c68203055415e814f057e005414940ed820203b40dd81b9057503b608081a70426086408a81c105f60be417f80a904fe028c076815305e9045616182c7058202a413f80a301da054c15e4101834e01d4048823b0472028c02d8197015204041098219022a06e4198830502a60c7208ac2f505f2054c17f410d85c606e417040f581ea0b4a084c1d30235041e10c82d281eb083416a406f80de0a32079c03b027903c60b58202805304cc00a826307e1005601d80c88017002c014801481df07d4071820281db04040c6819281a300e406440cf817600dc061404183da0102009c0130039033606680cf041a08441a840cf86c2086c1aa40cd8426082c10b8352819304cc09d40c7865a083419540b9838e06ba05ac04b00a102ce053813504e6056409d40b1807a015a057c09d012102b605e80dc815704bc08d40a9831a06c2053c13502b9027e0f38202808b027c02240a585160932051c28b04f5028612b824a813b095c120407f84ae08c203ec27904bd01ee13c822e80f30a1c1404069850e097202dc28f04f901460f98160803707cc0b14015802a006a027c1e9033501260f5813e802f005c1b34045813a080a021c24900670a1c11e402f86d2005e0198049002e01140174033802e0e3403f81f303ea013c002804d00a200cc00b81f101da03bc137808b01e2031c021404980fa005e0f981f103ea005c1c4804f000e0ec408a802700d1005e00b804900ca07c40f981f5019a0e140278007022a049c1bd83a906de016c03c4049802e01140f881f303ea0124027800701560452024c04507220e0c09080a9014a03dc1c58107017201ea022c129008e08a40524017802e01941d24017871a07cc0f181db00660344053801702f201240bb4017802e0e3401981e103b605140ef81a307760dfc1db818702820c4a00bc0a701420e3401981f303ea013c018839d06fe0ddc0648045002d01260a581850092028c0fa833f068a03ac1a0404386f6010c1c940ab8156049c053c027014d02ae01981e303b603440fa802703e207cc027800501160ea405580cf075902ae0ed81df03460eb41cd837b041203241a640a9824e0e441c1819d03b6077c0d1838f04120cb2034c1f303e207d41c480690741029e0f981f103ea0e341d2806980d2013a03ec1f5014e01f2052c1f303e20452050c1f10141028e08481830769028605881c880fb03cc076404783ea07c4056808b001207cc09481148087011c021407983f2076c0f0839306de0e9405a8141028a06241d3817d061d005e00b8277046e01e200bc227002d01960f881f50141010e0328043014608ca024c0cb006200cc03e837300920de2050c06f0152022a04ac1f103ea022400280ca80ff02cc053802e80fb011c022837500b60db2035c289044900be04a802f015e0e6a017c06b014a02540ef81db005e01f40d0807d00fd0206147824e80ff067405780f5065500be052809500d6077c0ed802f034201fc057839880ff077c0ec81f7033202040fd807f015e028405580f583960eaa055c36f07560674014800b06be00740c88123074501fe0c383b900fe01ec0e5811e80ff023413683a4805f01fc03580ab04ca02540868369030e01ec11a80b9043e042411183b5002e011c1ca80f5005d043603580ab04ca067403d8235043e090c08681d1016a0d8a0e8c06b014a0dac0e880b7011a09b41b3410d846a087c11181f303e202e400b8109020e011c0868397076609bc07b8271804e0452086c1f3016a04341b8426583e60dfc1b2819d00f602e40848107070204341be4229800e032c1c24187833a0e72090c19d0705033e0ce839a819b00cc1c240ab806602ac1c240b5824a02d205cc235043e088c00c40ab83ea02ac06780ee816b07cc0f88120815f07d40558264814b07d40f88387073e032c0558069800a022a017c02f030e01a2051c2890451025605781f5012901ae138806b075e029c0fa80b901d901ae035827103f607dc0fa81f1016a0284055808b000a032c1c84095819a03ba02dc05b009901ae0358271012a0eb2035c27100d6029c0fa80ed04e202e4035c1fb03ee07d40f880a3014a02ac035808a809b07d40f9804c84e309b41d6426f83ea03d4076426d83ea07c4136412182420442019c1f503e600ca136c0ab010d099607680d301dd00ce019804e819707d40f9804e808301040654221845605661458264828701040ac8271044209b40a1426b851e09ba131c263051e09aa1fac0c307e708ac123c28b048d0fc60f6804102850a36054808480db01b403580e0823f02dc11a828d048503860fa80e0821b03dc08f81250219) (ReplayFast.packedGroup 6 0x6e01a80d105a100560588057007200d2007c0510669001e00380db007d001e0078321062e0c8c06a804b05b6001c00a830f029200dc14e803b016500560ba80230539003e013801b053a006c007804b03ce005402a8047041e0ada00ac0e3000200540198169020e0074107830a803b00f4058822b02b204f4064801d029e0a6200ec0250529006e007804b01aa079c0208001002a011c0b480430036053c00e80630072014c115824702b200ac09d81d701860b2c07e82cc803b0a9415482ab007604ac07e813d003a046200dc031056e0a94157801b054d00c6031803900a608ac0ac80c905a200c416c4043800e0b6c00c82b28083003c02580e30082010c01b4041801e012c06a80e303ce0104021c0010065010616782d7000200c402382ac801f012c0078049001e079c0208001008e001c056825500f602c410682b68083034c02c8007064600dc16d8043015a05240758251061e0a74052804080b30864007405580960002028c20d067100fe1078338804f0ce41078320804b03f4013400d819203cc07e80248017002c0064037807e0d72018c037019e018c028400d80be0174018800c80a30fcc02c4049841a0122023c0e7008d013e11080d08097035c06c80cc808b07cc022404984320d3a023c1f301e101160b28202802307040084043817e02f41a3402d83e200b201fc20d06b500d619d820d067900ce0f581f302ce080a016c0e9037600a2006c00d007d00ae01c813c805305bc04f4027868608341a2402586ae08341ac4023826e07b40a14021817600ec061401f80ea024402180c4803b01a4133401b82e600a200cc0bb006e0fd402b401583ce03ba009c03d01650046072809e800f041c1a4820d06950016002800704e2022a004c0c303ae04ea001c38d070a01941c180470722077c0ed805a800303d40478001037606dc162832500ea024411c8081015a0b7c0098003079a0f140d980df07b600641ea40038026000404781b7064a03d400a81bb058a01d4048823f00fa047407f82f102060c1c11c8081015a0b7c13581ad022e00241f183e5000600440b8802102b6012c18c40098026000404781b7064a03d40dd82c500ea024411c8081015a0b7c0d9808300120fac1f080df07d2006610283368027000404781b7064a03d400a81bb058a01d4048823f00fa047407f82f102060c1c08d823904d606b40da8013078600640b8815f02b60c6200cc15107a205ec0574013800206d404781b7064a03d400a81bb058a01d4048823f00fa047407f82f102060c1c11c8081015a0b7c13581ad0402000c0b8815b0632057c1ef806d0013004403b4003802a0b14048823f00fa046c11c8081015a0b7c03d826b022e05440578003013a0c640bd815a80070ad40108055002205f41f34001811e03d400a8117009e0cbc000800307ae0f341e28009058a070c0198253015a0b7c06f83d5040e0cda004c3cd002a02340df809701260c941e483d3015202dc141824500fa01ac08e819101fe0f64178801902160ef2001c00101ea023c027832f002a045c0ff8079058a070c019822d04a609d405682df00120ad4001809d06320444089815d014e049407b8137060e0f3c1e58315020a051c178400980aa015c01e8061006a0c1c004812503120c7c0bf818107b90026088810f027203dc024400380de000c0138129010a021c00480710226012c02883c1078e077402d40038222043c00480f9016a0222000c0f5011e013c0ff8001000600b40158189001f0c7c107833680070cbc0018015022e07fc009801f003a003c16281c30066094c13a80ad05be006c18c815d014e04c402483068037012c00d4003802a07fc0fe81f7011a06fc022809b01320c941f283ed01520a0c05b807d048a047403580ff0322006417883ef02160efa000c0f5011e013c1978015022e00040128111021e000c039802301560082000c32f002a045c03c801f003a00040018113021e009c04280ab813a0b140e182df006602f412980dc813b08040ff804b00a207940704079865e01ce04e80148047008c01280850012043a027c08f065e03d4047804e80b706740d180c6809f005404e811700b6070a019c03300d201e4048811d036201cc07d818b031e013c0d580c680b7028c19a80ab04b2016c0d781b1038a062c0c780c703de06a40cf40ab81460cd40b8811d023602ac18380fd05e2055c0a7831f05420c5410e802905ca035416e40ab82aa054c178812b063d028e1058336813b06fc19280a9050601f408e810301fe0c1c178815102aa0c7c10a8334811f03d404e808f041a0cca04ec1b7037603d40518261013a083407640a381ea00540db811d011e02ac057811b025a028c05c80c104260c22051c015011e02ac05180ae8203083410d82e68173040c05c40ed85920ca403a8090817302e4177812d01fa046c12d8159027a00ec14f40b982ae03b2051c08f002a05440a980b9036e03b40dd8109021a04b407f811b04b6028c080410d84260bca084c1a7034a0bca080c19700ea0452076c213064d02e61098330815f00540ff831d037606dc160831b00ea024411d8239047e091c135807d023a03ec0818303015e012401a80c4815f04c409c815d062d023e00a808f015e02a405c82c9037e0ca2057c015050601f408d812d023a084c055808f015e)) (q (ReplayFast.packedGroup 3 0x72009c2a30526006415f400d809a000a000c1e700020114006829100260a6a006c03b01660034158826900fe02c2008c16d00210076155829505ee006602780b0802b001c007815301ae0b3c00c82968013035c0a98009059e0a5c00a8019855a035400c82d6802b055c06b8153011a0092004c0d701ea05340ab80d7001202340a98015004a0a4200ac14d02ae035c004808d02a600ec00f801504d20284010801d004b039c033816f0016006e00d8023800200a200ec0d5054d005601d80b302ae05340f3800d0192005200dc003012a005a00ac30d06220abc17b81bd008d002600a822b048e056400d803d0011) (ReplayFast.packedGroup 2 0x180a30001000e10980018006000408083368007084400082e502020006003800f02ae054c06b800101ce019c0b7800b003600b401181f503e6000c00b802f000a032a000c007001e035c00a80f5001a00240ab80d7029a004c07280110002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9442 : (runProg 5 (evenMask 217) (s9442,get4 s9442 0) p9442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  intro h5 h8 h23 h35 h64 h76 h79 h84 h92 h99 h108 h120 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u3 := (R u7 (R u5 Z307 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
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
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s9442 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3208 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1019 84),Z3806,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1726,(R (R u5 Z4551 5) u127 127),Z1726,Z1726⟩,⟨(R u64 Z2474 64),Z6216,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z298 u69 69),Z3331,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1124,(R (R (R u5 Z4039 5) u76 76) u120 120),Z1124,Z1124⟩,⟨Z1954,(R u5 Z4667 5),Z1954,Z1954⟩,⟨Z2661,(R Z6460 u21 21),Z2661,Z2661⟩⟩,⟨⟨Z503,Z3534,Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u5 Z4227 5),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u35 Z2207 35),(R Z4814 u76 76),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u126 Z2818 126),(R (R Z6919 u6 6) u13 13),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z758,Z3679,Z758,Z758⟩,⟨Z1498,(R u5 Z4427 5),Z1498,Z1498⟩,⟨Z2344,(R (R Z5872 u120 120) u127 127),Z2344,Z2344⟩,⟨(R u121 Z2959 121),(R (R Z7314 u13 13) u37 37),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u69 69),Z3854,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u35 Z1825 35),(R u5 Z4583 5),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2504 u128 128),(R Z6260 u13 13),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3425,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R u5 Z4075 5),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R u5 Z4691 5) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2694,(R Z6484 u21 21),Z2694,Z2694⟩⟩,⟨⟨Z557,Z3568,Z557,Z557⟩,⟨Z1358,(R (R u5 Z4251 5) u127 127),Z1358,Z1358⟩,⟨(R u108 Z2271 108),(R Z5400 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6953 u6 6) u37 37),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z3715,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u126 Z1546 126),(R u5 Z4471 5),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),(R Z6008 u37 37),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7533 u37 37),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u62 Z3268 62) 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R u5 Z3975 5) u76 76),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R Z1921 u69 69),(R u5 Z4599 5),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2576,(R Z6292 u13 13),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3458,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R u5 Z4091 5),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R u5 Z4715 5),Z2083,Z2083⟩,⟨(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R Z6580 u37 37),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61)⟩⟩,⟨⟨Z652,Z3593,Z652,Z652⟩,⟨Z1393,(R u5 Z4279 5),Z1393,Z1393⟩,⟨(R u108 Z2279 108),(R Z5650 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2888,(R (R Z6979 u6 6) u21 21),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z856 65),Z3735,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,(R (R u5 Z4503 5) u120 120),Z1606,Z1606⟩,⟨Z2401,(R Z6072 u6 6),Z2401,Z2401⟩,(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R u64 (R u62 Z3278 62) 64),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1112,(R (R u5 Z4015 5) u76 76),Z1112,Z1112⟩,⟨(R (R (R Z1946 u6 6) u37 37) u46 46),(R (R u5 Z4639 5) u120 120),(R (R (R Z1946 u6 6) u37 37) u46 46),(R (R (R Z1946 u6 6) u37 37) u46 46)⟩,⟨Z2608,(R Z6356 u21 21),Z2608,Z2608⟩⟩,⟨⟨Z453,Z3527,Z453,Z453⟩,⟨(R u84 Z1219 84),(R u5 Z4207 5),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),(R (R u5 Z4731 5) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2806 126),(R Z6668 u37 37),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R Z678 u6 6) u30 30) u46 46),Z3671,(R (R (R Z678 u6 6) u30 30) u46 46),(R (R (R Z678 u6 6) u30 30) u46 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u5 Z4335 5),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z5679 u127 127),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨(R u121 Z2950 121),(R (R Z7025 u6 6) u37 37),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),Z3763,(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u65 Z1703 65),(R u5 Z4527 5),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6176,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u126 Z3210 126) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z3808,Z1067,Z1067⟩,⟨Z1729,(R u5 Z4563 5),Z1729,Z1729⟩,⟨(R u108 Z2485 108),(R Z6244 u13 13),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3351,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,(R u5 Z4055 5),Z1126,Z1126⟩,⟨Z1957,(R (R u5 Z4671 5) u127 127),Z1957,Z1957⟩,⟨(R Z2665 u99 99),(R Z6464 u21 21),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z3545,(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u5 Z4239 5),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R (R Z4846 u76 76) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2821 u120 120),(R (R (R Z6920 u6 6) u13 13) u21 21),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z771,Z3707,Z771,Z771⟩,⟨(R u126 Z1530 126),(R u5 Z4455 5),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2345,(R Z5956 u6 6),Z2345,Z2345⟩,⟨(R u121 Z2960 121),(R (R (R Z7337 u13 13) u21 21) u37 37),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u62 Z3265 62) 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u69 69),Z3861,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u108 Z1864 108),(R (R u5 Z4587 5) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2507,(R Z6264 u13 13),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z3454,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R u5 Z4079 5),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R (R u5 Z4699 5) u120 120),Z2041,Z2041⟩,⟨(R u84 Z2696 84),(R Z6488 u21 21),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z635,Z3570,Z635,Z635⟩,⟨(R Z1364 u28 28),(R u5 Z4267 5),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2273 108),(R Z5402 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2885,(R (R Z6974 u6 6) u21 21),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z843 65),Z3716,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R u5 Z4475 5),Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z6012,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7556 u37 37),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u62 Z3275 62) 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R u5 Z3983 5) u76 76),Z1106,Z1106⟩,⟨(R Z1922 u69 69),(R u5 Z4603 5),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6304 u21 21),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z3471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R u5 Z4095 5),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R u5 Z4719 5) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2749,Z6612,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z674 u6 6) u13 13) u46 46),Z3594,(R (R (R Z674 u6 6) u13 13) u46 46),(R (R (R Z674 u6 6) u13 13) u46 46)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R u5 Z4303 5) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u108 Z2280 108),(R (R Z5651 u120 120) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 Z2898 64),(R (R Z6986 u6 6) u37 37),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z864,Z3737,Z864,Z864⟩,⟨(R u92 Z1637 92),(R u5 Z4507 5),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2407,Z6104,Z2407,Z2407⟩,(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u64 (R u62 Z3279 62) 64),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,(R (R u5 Z4019 5) u76 76),Z1118,Z1118⟩,⟨(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R u5 Z4651 5),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54)⟩,⟨Z2610,(R Z6404 u21 21),Z2610,Z2610⟩⟩,⟨⟨Z456,Z3530,Z456,Z456⟩,⟨(R u57 Z1239 57),(R u5 Z4211 5),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z4796 u76 76) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z2807 126),(R Z6672 u37 37),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z680,Z3674,Z680,Z680⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u5 Z4343 5),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61),(R Z5771 u120 120),(R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61),(R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61)⟩,⟨(R u121 Z2954 121),(R (R Z7026 u6 6) u37 37),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),Z3778,(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨Z1712,(R u5 Z4539 5),Z1712,Z1712⟩,⟨(R u64 Z2462 64),(R Z6188 u21 21),(R u64 Z2462 64),(R u64 Z2462 64)⟩,(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3220 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u69 69),Z3809,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u35 Z1819 35),(R u5 Z4575 5),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u108 Z2487 108),(R (R Z6248 u13 13) u21 21),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3353,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,(R u5 Z4059 5),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R (R u5 Z4683 5) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2677,(R (R Z6472 u21 21) u37 37),Z2677,Z2677⟩⟩,⟨⟨Z548,Z3547,Z548,Z548⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u5 Z4243 5) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),(R (R Z4848 u76 76) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2825,(R (R (R Z6926 u6 6) u13 13) u37 37),Z2825,Z2825⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z3710,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u126 Z1541 126),(R (R u5 Z4459 5) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z5964,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z2963 121),(R (R Z7506 u21 21) u37 37),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u62 Z3266 62) 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z3866,Z1076,Z1076⟩,⟨(R Z1919 u69 69),(R u5 Z4591 5),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2512 57),(R (R Z6272 u13 13) u37 37),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3455,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R u5 Z4083 5),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R (R u5 Z4707 5) u127 127),Z2042,Z2042⟩,⟨Z2719,(R Z6492 u21 21),Z2719,Z2719⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z3575,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u92 Z1372 92),(R u5 Z4271 5),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 Z2274 108),(R Z5502 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 Z2886 64),(R (R (R Z6976 u6 6) u21 21) u37 37),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z845 65),Z3718,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u127 127),(R u5 Z4487 5),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2388 126),(R Z6032 u6 6),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u57 Z3034 57),(R (R Z7637 u21 21) u37 37),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 (R u62 Z3276 62) 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R u5 Z4007 5) u76 76),Z1108,Z1108⟩,⟨(R Z1923 u69 69),(R (R u5 Z4611 5) u120 120),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6328 u37 37),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨Z1182,(R (R u5 Z4111 5) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R u5 Z4723 5) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2755,(R Z6656 u37 37),Z2755,Z2755⟩⟩,⟨⟨(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),Z3595,(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46)⟩,⟨(R u92 Z1427 92),(R (R u5 Z4311 5) u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u108 Z2282 108),(R Z5652 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u57 Z2946 57),(R (R Z7003 u6 6) u37 37),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z882,Z3738,Z882,Z882⟩,⟨(R u92 Z1638 92),(R u5 Z4515 5),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2413,Z6112,Z2413,Z2413⟩,(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R u64 (R u62 Z3280 62) 64),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1119,(R (R u5 Z4023 5) u76 76),Z1119,Z1119⟩,⟨(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),(R u5 Z4659 5),(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54)⟩,⟨(R u35 Z2632 35),(R Z6428 u37 37),(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨Z459,Z3531,Z459,Z459⟩,⟨(R u57 Z1242 57),(R u5 Z4215 5),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4798 u76 76) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z2815 126),(R (R Z6725 u6 6) u37 37),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z702,Z3675,Z702,Z702⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R u5 Z4359 5) u120 120),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,⟨(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R Z5773 u127 127),(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61)⟩,⟨(R u121 Z2956 121),(R Z7028 u6 6),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z3801,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1723,(R (R u5 Z4543 5) u120 120),Z1723,Z1723⟩,⟨Z2463,Z6204,Z2463,Z2463⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3221 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u69 69),Z3830,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u35 Z1822 35),(R (R u5 Z4579 5) u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u108 Z2498 108),(R Z6252 u13 13),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3357,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R u5 Z4063 5),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R u5 Z4687 5),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2678,(R Z6476 u21 21),Z2678,Z2678⟩⟩,⟨⟨Z551,Z3566,Z551,Z551⟩,⟨Z1341,(R u5 Z4247 5),Z1341,Z1341⟩,⟨(R u108 Z2270 108),Z5320,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2827,(R (R Z6931 u6 6) u13 13),Z2827,Z2827⟩⟩,⟨⟨Z800,Z3712,Z800,Z800⟩,⟨(R u126 Z1542 126),(R (R u5 Z4467 5) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),(R Z5984 u21 21),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7509 u21 21),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u62 Z3267 62) 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),Z3881,(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R Z1920 u69 69),(R u5 Z4595 5),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2518 57),(R Z6284 u13 13),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3456,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R u5 Z4087 5),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R (R u5 Z4711 5) u120 120),Z2044,Z2044⟩,⟨(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),Z6532,(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z3589,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u92 Z1373 92),(R u5 Z4275 5),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u108 Z2276 108),(R Z5571 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 Z2887 64),(R (R Z6977 u6 6) u21 21),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z849 65),Z3733,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R u5 Z4491 5),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u126 Z2390 126),(R (R Z6056 u6 6) u21 21),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z3046 121),(R (R Z7676 u21 21) u37 37),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R u64 (R u62 Z3277 62) 64),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1109,(R (R u5 Z4011 5) u76 76),Z1109,Z1109⟩,⟨Z1924,(R u5 Z4623 5),Z1924,Z1924⟩,⟨(R (R Z2586 u54 54) u58 58),Z6332,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z452,Z3505,Z452,Z452⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R u5 Z4119 5) u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2095 57),(R (R (R u5 Z4727 5) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2803 126),(R Z6664 u37 37),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),Z3620,(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R u5 Z4331 5),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2285 108),(R Z5677 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u57 Z2947 57),(R (R Z7024 u6 6) u37 37),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z915,Z3756,Z915,Z915⟩,⟨(R u65 Z1692 65),(R u5 Z4519 5),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6148 u37 37),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3318,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1121,(R (R u5 Z4027 5) u76 76),Z1121,Z1121⟩,⟨Z1951,(R (R u5 Z4663 5) u120 120),Z1951,Z1951⟩,⟨(R Z2660 u99 99),(R Z6452 u21 21),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R Z490 u76 76),Z3533,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1248 57),(R u5 Z4219 5),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z4801 u76 76),Z2187,Z2187⟩,⟨(R u126 Z2816 126),(R (R Z6823 u21 21) u37 37),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z704,Z3677,Z704,Z704⟩,⟨Z1487,(R (R u5 Z4411 5) u120 120),Z1487,Z1487⟩,⟨Z2336,(R Z5854 u120 120),Z2336,Z2336⟩,⟨(R u121 Z2958 121),(R (R Z7308 u13 13) u21 21),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z3805,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1724,(R u5 Z4547 5),Z1724,Z1724⟩,⟨(R u64 Z2464 64),(R Z6212 u37 37),(R u64 Z2464 64),(R u64 Z2464 64)⟩,(R u126 Z3207 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9442 ok9442)
