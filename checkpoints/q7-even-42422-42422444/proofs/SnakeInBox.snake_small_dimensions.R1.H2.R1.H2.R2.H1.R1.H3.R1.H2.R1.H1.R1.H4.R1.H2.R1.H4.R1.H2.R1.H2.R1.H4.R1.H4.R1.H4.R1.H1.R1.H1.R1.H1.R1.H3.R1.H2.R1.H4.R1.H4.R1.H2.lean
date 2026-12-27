import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s38027 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 891802892481642532) (lf 90117)) (node (lf 56628003282983) (lf 102258474024984) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 1008918473160097844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781959) (lf 1103486373316771876) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797105876965343236) (lf 9059893259) (lf 118759604600920) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 981902372551442456) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 8486457139288823463994) (lf 15101206735) (lf 15101206735)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 102263641554996) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1008911876090232872) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 9150611986836148224064) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16376496348) (lf 7969786154746709934100) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375612447) (lf 1008911876090232843) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8412580083304722071596) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938719) (lf 9371981937213971415130) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3342687) (lf 855785095410728998) (lf 1138823)) (node (lf 10994466657705893576714) (lf 1080958476085461016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104460) (lf 1026938369496236084) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040960227) (lf 1103500667102363686) (lf 16040960227) (lf 16040960227))) (node (node (lf 647199) (lf 117653515730955) (lf 647199) (lf 647199)) (node (lf 62125695639569) (lf 1080989262411497496) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 828750301761896460) (lf 974931) (lf 974931))) (node (node (lf 10256777031044749778962) (lf 123154631229492) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 434221) (lf 1035944469373550632) (lf 434221) (lf 434221)) (node (lf 66526963769369) (lf 9371909871923351961676) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 1071938082557378580) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 1008922873824018516) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 9150539918246993887276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401054597152) (lf 1103472078054785036) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 7674593220167616217120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 7674638261661448142890) (lf 1409392645)) (node (lf 3288703013) (lf 918836583665713176) (lf 3288703013) (lf 3288703013)) (node (lf 8707800064226900869260) (lf 1035953265466703924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 1103512762401538096) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 3489988619) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1026915279751708712) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 8043699256020504772672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1108019663920054450) (lf 936849886958714892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 864793392365174842) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 1080989262411497512) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794139) (lf 8412724220483030745172) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 747680007824130070) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 1080981567373705302) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 8486529189186280128556) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1103496267847827476) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 909815091967901728) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972293469110276) (lf 3375481) (lf 7969930285327948841008) (lf 1188972293469110276)) (node (lf 1062946280693907620) (lf 1035933474257109016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 8486367067296275890234) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 134703328510020) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 94567328546860) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 139646432870440) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 8412679173491640680512) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 720657310548230164) (lf 2089207) (lf 2089207))) (node (node (lf 10403094669) (lf 1080966172666970123) (lf 10403094669) (lf 10403094669)) (node (lf 106115691389105) (lf 1144008871808237612) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 8412724221582542372950) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 8781587010278994346006) (lf 3424537) (lf 3424537))) (node (node (lf 55528357437477) (lf 1117015860944044043) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 1080966172666970164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 1103475377529241626) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 7453277329477995986980) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7969930278730879074340) (lf 155659)) (node (lf 1324114368627277863) (lf 123151745089560) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 14698520779) (lf 1117004865827602484) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 1103496268921569316) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13758505101) (lf 126452897726475) (lf 936857580453101638) (lf 13758505101)) (node (lf 12819226795) (lf 1117010363385823256) (lf 12819226795) (lf 12819226795)) (node (lf 16174948557) (lf 8043744288718243676218) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792661942320) (lf 828743704692031500) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29138736029715) (lf 105557411659787) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015911211163) (lf 1144019866924613672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004270018969750) (lf 9371981922920320254016) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1720444884563640382) (lf 972878684514615316) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 1035933474257109003) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 9371810775139363586092) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 9150612004428334268512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 936833391197290522) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3490145) (lf 936849888703545382) (lf 1204363)) (node (lf 102815948431523) (lf 105557411659800) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 1144031961552699444) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 134702523826218) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 123151744958475) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1144040757645852696) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 9371954898024021098554) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 126452897726516) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705583) (lf 981902372551442472) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691900407449987481624) (lf 9371972922318135263308) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919787536) (lf 1035944469373550603) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 8486466138791496826924) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709823844512) (lf 1103486371706159116) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326257) (lf 7305703374689027883040) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 882806693846089776) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1008908577555300376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1080990361923141684) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 134703731900490) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 112159246352424) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1144008871808172072) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 9150503900445091135552) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 6051207677487115059220) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501148682) (lf 954865381221548043) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 1144050653250650152) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154224209946) (lf 9371954912317672259668) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1144031961552699403) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 8855473077860397006892) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1103469879702585366) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 7010510435711887654948) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145138219417616) (lf 3473785) (lf 104465953439806) (lf 145138219417616)) (node (lf 1433647) (lf 963882476215304216) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7822338323837052616762) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 134703462727750) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 918828887084204043) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 963872580610506792) (lf 12013854871) (lf 12013854871)) (node (lf 47834326425623) (lf 9371909865326282195008) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7010501419716539875348) (lf 2039929) (lf 2039929))) (node (node (lf 14832378005) (lf 1144016568994218042) (lf 14832378005) (lf 14832378005)) (node (lf 869299194036617376) (lf 7896044227642150830124) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843421) (lf 8486529212276024311894) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 6051252716781923729434) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 1080989263955099748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335815) (lf 954868679756480564) (lf 14564335815) (lf 14564335815)) (node (lf 56631493189671) (lf 134702523744288) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 882806693040783396) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 1071946878650400804) (lf 548883)) (node (lf 1035923583015338118) (lf 94561490010136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 1008922871206674484) (lf 14698504387) (lf 14698504387)) (node (lf 1892581) (lf 1103475378334548006) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 9060122648) (lf 1071965570348073030) (lf 112711552835717)) (node (lf 16040583343) (lf 1117012562409111576) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 8855401027962940342330) (lf 15101206673) (lf 15101206673)) (node (lf 16175194289) (lf 7453151215494289850380) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981044251920580612) (lf 116557292929076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155389082) (lf 1008918473160097832) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882133) (lf 7896161338824648720460) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114775790) (lf 7674728321559367811092) (lf 17114775790) (lf 17114775790))) (node (node (lf 10805829783) (lf 1116998268757737483) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 9150503889449974857772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 9372026976508780085344) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7010501426313609642016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3424613) (lf 7674728331454972461094) (lf 1597587)) (node (lf 12550758563) (lf 119852807651352) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1080983764853276724) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723248810) (lf 134702523875376) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 126452897726488) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 94561490010152) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 9371972912422530613306) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 828755799320117260) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 131950724382772) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719070832476190) (lf 1117010363385823272) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101272279) (lf 8043744303011894837332) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 1144030862645379156) (lf 12953329809) (lf 12953329809)) (node (lf 15369609413) (lf 8412697176895033917484) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 1103512759985618956) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 936849888300892192) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 101166881685552) (lf 13221666949)) (node (lf 95119232770189) (lf 1116994970222805016) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1144046255204073524) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897103) (lf 134706147819630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 401425) (lf 125353386082344) (lf 401425) (lf 401425)) (node (lf 3557187605) (lf 116553870114856) (lf 3557187605) (lf 3557187605)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 7453160227091591118868) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 981886982677020730) (lf 12550627475) (lf 12550627475)) (node (lf 17114325151) (lf 954857684640104492) (lf 17114325151) (lf 17114325151)) (node (lf 121510733373595) (lf 9371972926716181774420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 1080983766396960858) (lf 15235080355) (lf 15235080355)) (node (lf 1468229559387799623) (lf 864793387331960884) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 195719848542276) (lf 134702523662358) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227975) (lf 747687704405524516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3219847) (lf 1071964475802632260) (lf 352267)) (node (lf 7449485359) (lf 1144026463994478616) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 8412634134196832010298) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1103500669920936016) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 981879282806915083) (lf 3422773267) (lf 3422773267)) (node (lf 855785096216887446) (lf 1035930175722176552) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038389123694614) (lf 8855419045659984740416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 25233924184) (lf 828753600833699860) (lf 25233924184) (lf 25233924184))) (node (node (lf 120957017735316) (lf 954868679756480523) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115221553312) (lf 8855274919476792344620) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034775) (lf 9371981935014948159574) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 7674584209669826576410) (lf 3211553) (lf 3211553))) (node (node (lf 94569074278532) (lf 1117019160485757030) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712325) (lf 1026926274868150324) (lf 1712325) (lf 1712325)) (node (lf 13208400242012121219142) (lf 1103496268653133856) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 101166076379172) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 7305703377987562766374) (lf 1138821)) (node (lf 3288670245) (lf 954857684640038936) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 1117009263874179124) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974501) (lf 1103489671985922086) (lf 1974501) (lf 1974501))) (node (node (lf 385041) (lf 102258473893899) (lf 972891875030270032) (lf 385041)) (node (lf 35737416605737) (lf 1080987063388209176) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 8486484160886587736122) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 8781316788803793485836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 119852807651339) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 963886874261880872) (lf 483381) (lf 483381)) (node (lf 66526426882073) (lf 9150539935839179931724) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 7969903248337021779988) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1026932874287022156) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 9372063008604333998182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 738678306127511584) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3359079) (lf 936839988267057190) (lf 106501)) (node (lf 3288703019) (lf 131948911951896) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323533) (lf 1035951066443415604) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974509) (lf 1103492971191943216) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 136347495104523) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880044) (lf 954857684640038952) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 9372026955618059157562) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 139647037456436) (lf 2214797333) (lf 2214797333)) (node (lf 140200686117051) (lf 1144034160575987752) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904298930389) (lf 9150548947436481200212) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 1026938371845161046) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 9371927868729675431980) (lf 15369543813) (lf 15369543813)) (node (lf 6913024035) (lf 1103478675661520916) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 7674701306558673305632) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3539313) (lf 7674737344151785357360) (lf 1368199)) (node (lf 130304007577765) (lf 963875879145439256) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 7896071256936496496698) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291535) (lf 1103500668712976446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 131950455947304) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 125351036878888) (lf 12819308723) (lf 12819308723)) (node (lf 9003002017000365523092) (lf 9150539929242110165056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 6051252713483388846100) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539877081226) (lf 1026922976333217803) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592289) (lf 1026915279751774252) (lf 4362592289) (lf 4362592289)) (node (lf 120960977551514) (lf 8412697199984778100822) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227927) (lf 891795195900248086) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 981886979388424244) (lf 14430101703) (lf 14430101703)) (node (lf 195719848296484) (lf 1103496267982045206) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 7010528450110397169700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 3408255) (lf 936859785516154954) (lf 1400971)) (node (lf 4228243495) (lf 1035944469373550616) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 7896161328929044070458) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773452495) (lf 1103512765085892696) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161191059) (lf 1035922479140667403) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 918839882200645672) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441649815) (lf 9150593972437638709312) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 828755799856988180) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302559) (lf 981890280943468608) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 7822284272944942678060) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701903) (lf 8412724223781565628506) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178789) (lf 765696605356900378) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 1144050653854679160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1144019866924613684) (lf 1663051) (lf 1663051)) (node (lf 15504007335) (lf 1103473179177041956) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 855774095462613028) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 8781541981979301953572) (lf 155653)) (node (lf 1324083581899038754) (lf 105557411561496) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 120410416455883) (lf 1026932871938015284) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 1103489671851704356) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 9060024331) (lf 130854232637534) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1008923970718318616) (lf 12819243183) (lf 12819243183)) (node (lf 16174948559) (lf 8855392020763685584954) (lf 16174948559) (lf 16174948559)) (node (lf 202317723713616) (lf 6124985642184786214924) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 102258474123275) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 1026926274868150312) (lf 4228341787) (lf 4228341787)) (node (lf 972895731106496662) (lf 9371972915721065496640) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089087) (lf 792714904586289172) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1026926277217255488) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8486367059599694495788) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 9372063002007264231514) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3375457) (lf 882806693175001126) (lf 1204359)) (node (lf 10994520702000933650442) (lf 1116987273641295896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495237412451287052) (lf 1035945568885194804) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040960171) (lf 134701315244070) (lf 16040960171) (lf 16040960171))) (node (node (lf 647215) (lf 119855827861528) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1117018059967332376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 8486511182484352008250) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 828752500785184780) (lf 974899) (lf 974899))) (node (node (lf 1252047977422454807) (lf 125353386082356) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564735) (lf 1080980466318344232) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438565912) (lf 8265123241897275113548) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260675) (lf 6051252714582900473878) (lf 3260675) (lf 3260675))) (node (node (lf 10625612834976808763408) (lf 1008922871206674443) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13758931139) (lf 9371900847131911159852) (lf 13758931139) (lf 13758931139)) (node (lf 123709890896033) (lf 1103473177566429196) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 7969741125347505913888) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 101166479032362) (lf 2483134469)) (node (lf 26941055082509) (lf 954865381221548056) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1080989262411497524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 134702926594110) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581133446) (lf 102263641554984) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1035922479140667432) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 8412634137495366893632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040053) (lf 936825694615896076) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 918836583665713163) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117023) (lf 1117018059967332392) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909840411) (lf 8486511196778003169364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 1117010364392734806) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 8855464070661142249516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 1103500665894404116) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 145137145610244) (lf 3408249) (lf 936845485825196080) (lf 145137145610244)) (node (lf 1062946280693907596) (lf 1080969471201902616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 8855301948771138011194) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538181550126) (lf 1103512763743715396) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027071633) (lf 837764092583575563) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 864793387331960872) (lf 12416508055) (lf 12416508055)) (node (lf 65426915254343) (lf 8486466149786613104704) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 6125057704176870785044) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 1116994971229945914) (lf 14832328853) (lf 14832328853)) (node (lf 106115691389089) (lf 7084387488397454164012) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810651) (lf 8855446079352376918102) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 972859989193064470) (lf 3162395) (lf 3162395))) (node (node (lf 55528894308389) (lf 1117015862219309152) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027382981) (lf 1116994970222805044) (lf 14027382981) (lf 14027382981)) (node (lf 9003074083391570215076) (lf 1103472079396962336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 7674638258362913259556) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 936838888755429412) (lf 286731)) (node (lf 1324114368627269666) (lf 125351036780568) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 120410416439491) (lf 1144026463994478644) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143297191) (lf 1103500666968145956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 136348502523915) (lf 8781587036667273412678) (lf 112711552868493)) (node (lf 16040452267) (lf 1144031961552699416) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 8265105217603160948794) (lf 14027432081) (lf 14027432081)) (node (lf 202317723467824) (lf 7010429357724455305228) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29138736029701) (lf 105562444922932) (lf 29138736029701) (lf 29138736029701)) (node (lf 102816351084699) (lf 954875276826345512) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108003719927611542) (lf 9150666030031676768320) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563509310) (lf 101165002637332) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 1080969472745799744) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 7896125292435443646508) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664121374) (lf 9371972933313251541088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 6125057710773940551712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3514795) (lf 972878685722574886) (lf 1335435)) (node (lf 11611234467) (lf 112155286732824) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323595) (lf 1008926169741606964) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040681643) (lf 1103489672254357546) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 125353386082328) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 1117024657037197336) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 8781388846397831544844) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429708439) (lf 126450682724363) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705567) (lf 1008923970718318632) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622509781) (lf 9150621000632472748108) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 1117009264881107028) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 8855401020266358947884) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823778976) (lf 1103490769752735756) (lf 123709823778976) (lf 123709823778976)) (node (lf 3391797) (lf 7969786161343779700768) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 891813893100847152) (lf 11074117765)) (node (lf 97318390292645) (lf 1026922976333217816) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1117019159478976564) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 134704134553680) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 116557292929064) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 102258474123304) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 9371864829330008408128) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897410068490) (lf 963872583899070522) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866543) (lf 837764092583641132) (lf 140200551866543) (lf 140200551866543)) (node (lf 1558295504352788506) (lf 8486529211176512684116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 792716004097916950) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 1026940568519524363) (lf 15235063971) (lf 15235063971)) (node (lf 1468220762757849154) (lf 9371981911925203976236) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1859747) (lf 1103472078725873686) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7305658340891777351716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3506553) (lf 909834889216999492) (lf 1138699)) (node (lf 3288719403) (lf 981896874993221656) (lf 3288719403) (lf 3288719403)) (node (lf 1071971074416656582) (lf 7896125300132025040954) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194287) (lf 1103512763877933126) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 918828891312324652) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 981886979388424232) (lf 12819161239) (lf 12819161239)) (node (lf 52232641372183) (lf 8265123235300205346880) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 7453223277486374420500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832377997) (lf 1144016568389681163) (lf 14832377997) (lf 14832377997)) (node (lf 106115624272048) (lf 8043618180232095678508) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 8855464093750886432854) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 6272613645666841002010) (lf 3293467) (lf 3293467))) (node (node (lf 88255274414891845003001860) (lf 1117018060974129252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712327) (lf 963875879145439284) (lf 1712327) (lf 1712327)) (node (lf 65428391780423) (lf 1103486373048336416) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 891813892295540772) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 828755801064947750) (lf 548899)) (node (lf 26940786663461) (lf 837764092583575576) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1026937269984591924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974503) (lf 1103478676869480486) (lf 1974503) (lf 1974503))) (node (node (lf 13758734477) (lf 3489857547) (lf 7969930299621600002122) (lf 13758734477)) (node (lf 1450033) (lf 1144034160575987736) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 9150548933142830039098) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 7674512144379207122956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408787) (lf 116553870114827) (lf 14295408787) (lf 14295408787)) (node (lf 102816283967642) (lf 1026932871938015272) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603545) (lf 8265096220299510841420) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271870) (lf 7674737328758622568468) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819112095) (lf 1144019867529101376) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 9372063005305799114848) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 7453223284083444187168) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3457381) (lf 891803991993270310) (lf 1597603)) (node (lf 6862972516324592599178) (lf 123151745187864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 1117012562409111604) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723052202) (lf 1103486374122078256) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 126450682494987) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 837764092583575592) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 9150620990736868098106) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 136348502523956) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 1008926169741606952) (lf 12953575611) (lf 12953575611)) (node (lf 136904298930391) (lf 8265105231896812109908) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 981902375571374166) (lf 15100813457) (lf 15100813457)) (node (lf 13758931077) (lf 8486484153190006341676) (lf 13758931077) (lf 13758931077)) (node (lf 6778806339) (lf 1103464382010146836) (lf 6778806339) (lf 6778806339)) (node (lf 3162431) (lf 972878685319921696) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 1071957878195994672) (lf 13221798021)) (node (lf 130303739125925) (lf 1144016568389681176) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1144050653250650164) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897071) (lf 1103489673596534846) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 663569) (lf 125353654517800) (lf 663569) (lf 663569)) (node (lf 29140480991253) (lf 117653515960360) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 8412670166292385923136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800663) (lf 7674521155976508391444) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 1008908580172857402) (lf 14698111123) (lf 14698111123)) (node (lf 9371810785588751483038) (lf 963864884029063212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 120410684874907) (lf 9371981933915436531796) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 1117012562409111563) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511682) (lf 918836583665713204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 195719848542244) (lf 1103486372377247766) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260743) (lf 8781397866791225835556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614411) (lf 3416479) (lf 936857586492899398) (lf 614411)) (node (lf 3154468903) (lf 963886874261880856) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 8486421110491804434490) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 134704133816400) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 1080966172666970152) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441748167) (lf 9150566950839874437184) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 7674593213570546450452) (lf 16712130777) (lf 16712130777))) (node (node (lf 120957017735308) (lf 954868683447631936) (lf 120957017735308) (lf 120957017735308)) (node (lf 1597507) (lf 9150422824656682041388) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 9150666042126304673878) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 7969732114849716273178) (lf 3244321) (lf 3244321))) (node (node (lf 125355869642914) (lf 1117019159478976523) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777861) (lf 1035933474257109044) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219110) (lf 1103500666699710496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 1071957877390688292) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 7674638259462424887334) (lf 1204357)) (node (lf 1333091880732508196) (lf 963864884028997656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 1144030862041055284) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040037) (lf 1103490771497566246) (lf 2040037) (lf 2040037))) (node (node (lf 647185) (lf 102263909990424) (lf 8781623070961850581072) (lf 647185)) (node (lf 62125695672361) (lf 1117015860944044056) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 8855419042361449857082) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 828744804203675660) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830433718291) (lf 119856096297012) (lf 47830433718291) (lf 47830433718291)) (node (lf 483373) (lf 981901273039798312) (lf 483373) (lf 483373)) (node (lf 66526963769429) (lf 9371900864724097204300) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 7969930269934786052116) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1035940071326973963) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 8412670155297269645356) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315920) (lf 9372063014101892137072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 8781388857392947822624) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3408231) (lf 972868785286086694) (lf 172037)) (node (lf 26941055131661) (lf 136347495333912) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1080987063388209204) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941733) (lf 1103496269726875696) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 139647037456408) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 963864884028997672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 9372062984415078187066) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 139646432870411) (lf 5972893717) (lf 5972893717)) (node (lf 12953575599) (lf 1026943867054456872) (lf 12953575599) (lf 12953575599)) (node (lf 16711885013) (lf 9371909876321398472788) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1026938369496236043) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8412724198492798189612) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 134702523645972) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7969885240535582031904) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3359091) (lf 7969885249331675054128) (lf 1630343)) (node (lf 130304007577741) (lf 981890277923356696) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8043645209526441345082) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 1103490773510832196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715085) (lf 136348502523944) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 126450682724392) (lf 12416606375) (lf 12416606375)) (node (lf 9003002018649834291348) (lf 9371900858127027437632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 828750302298767380) (lf 2040055) (lf 2040055))) (node (node (lf 10805797013) (lf 1035930177937129530) (lf 10805797013) (lf 10805797013)) (node (lf 35738356162593) (lf 1035922479140732972) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 8855419057754612645974) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 7969903249436533407766) (lf 3277079) (lf 3277079))) (node (node (lf 29139809902627) (lf 1035951066443415563) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503843527) (lf 1008908577555300404) (lf 15503843527) (lf 15503843527)) (node (lf 15369789637) (lf 1103500666028621846) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 7674611236765148987428) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1663115) (lf 3441023) (lf 111063023206474) (lf 1663115)) (node (lf 7449468967) (lf 1080980466318344216) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540220432) (lf 8043735281518988918842) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 1080958476085461003) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 954868679756480552) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415255) (lf 9371954901322555981888) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007277) (lf 7674611227969055965204) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 981890277923356683) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 7896071249239915102252) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701855) (lf 9150593986731289870426) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 828759098794573850) (lf 3195173) (lf 3195173))) (node (node (lf 125355869642884) (lf 1144050654123114616) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 954875276826345524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577847527) (lf 1103475378200330276) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 8781505953182282924068) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 909817290991157284) (lf 286725)) (node (lf 10847144907794660253730) (lf 116553870016536) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13893214411) (lf 1035940071326974004) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 1103490771363348516) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940485) (lf 117656804573195) (lf 7969930293024530235454) (lf 9731940485)) (node (lf 16040468655) (lf 1026938369496236056) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 9150539925943575281722) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713584) (lf 6272559594774731063308) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 102263909990452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1035933474257109032) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004270019068054) (lf 8855473088855513284672) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826438225983) (lf 891813891221798932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 1026926274868150283) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 8855301941074556616748) (lf 15235326147) (lf 15235326147)) (node (lf 69825364418591) (lf 8486529217773582450784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 101165405290522) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3408225) (lf 891813892429758502) (lf 1335431)) (node (lf 102816082665643) (lf 1144008871808172056) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 1080981565829988404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906463915) (lf 1103512761730449446) (lf 15906463915) (lf 15906463915))) (node (node (lf 9961593105864873607178) (lf 119856096296984) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91882494582086001678942224) (lf 1144039658134208536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 8855446063959214129210) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091))) (node (node (lf 1252047977422446610) (lf 125351036878859) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 69823350956091) (lf 1117009263874179112) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691900403601495457816) (lf 9150593979034708475980) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 1008922874092453972) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295802051) (lf 8265105209906579554348) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 1103478675124649996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 828755800662294560) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 7969930282029413957674) (lf 4630618117)) (node (lf 3288702989) (lf 963872580610506776) (lf 3288702989) (lf 3288702989)) (node (lf 8707854107422429315212) (lf 1117018059967332404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 134703329247300) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 102263909990440) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 1080958476085461032) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 8486421113790339317824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007269) (lf 1071933684510867468) (lf 2007269) (lf 2007269))) (node (node (lf 10404224882845061103626) (lf 918836587893719098) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325103) (lf 1144039658134208552) (lf 12819325103) (lf 12819325103)) (node (lf 1558297154224275530) (lf 8855446078252865290324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1117010364661170262) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9150611975841031946284) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 134700107284500) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 972865486751203360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 145138219352068) (lf 3424633) (lf 972874282844225584) (lf 145138219352068)) (node (lf 1062944631225090188) (lf 1116998268757737496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 9150449853951027707962) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 1103496271203270726) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 837764098019508268) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 918836583665713192) (lf 16577405095) (lf 16577405095)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 14832328845) (lf 1116994970222805003) (lf 14832328845) (lf 14832328845)) (node (lf 106115691323553) (lf 7527109346167288709164) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 9150593984532266614870) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 8781623039076013375510) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 1144037459715145824) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 1144016568389681204) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 1103473178908606496) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 7969786163542802956324) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8781587017975575740452) (lf 548875)) (node (lf 11745419427) (lf 136347495235608) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 963886874261880884) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 134701181026340) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988677) (lf 9060024344) (lf 972886377472131142) (lf 11610988677)) (node (lf 12819226791) (lf 1008926169741606936) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 8412679170193105797178) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 7231790286609372577804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 112155286732811) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 963882476215304232) (lf 104466155454634) (lf 104466155454634)) (node (lf 1777753) (lf 9372026958916594040896) (lf 1777753) (lf 1777753)) (node (lf 1720444884026638398) (lf 1071957876316946452) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375858207) (lf 1080969471201902603) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8043699245025388494892) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424395685918) (lf 9371981940512506298464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 6493992592248802672672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3375461) (lf 101166210596902) (lf 1597579)) (node (lf 12550774955) (lf 116553870114840) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 1026940568519524404) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 1103490771766001706) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 125351036649483) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 1144046255204073496) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 8855464078357723643962) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 828753600296828940) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 131950455947316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732417495893935505438) (lf 1026938369496236072) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14564384981) (lf 9150666036628746534988) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 720658410059857942) (lf 3383707) (lf 3383707))) (node (node (lf 15100813471) (lf 1117009263874179083) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 9371909854331165917228) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013430876934635680) (lf 1103496267310956556) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 882806692772347936) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 936849889374634032) (lf 13221601413)) (node (lf 97318390292621) (lf 1035930175722176536) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1144040757645852724) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 134704671424600) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 117656804573224) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 105557411659816) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 7896161332227578953792) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 6493929535256949604372) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550660251) (lf 981886982408585274) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 864785690750517292) (lf 140200551866527) (lf 140200551866527)) (node (lf 12765570287405265141786) (lf 8855464092651374805076) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558850871362) (lf 9150666019036560490540) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1876069) (lf 1103473178237517846) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7674593222366639472676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3539321) (lf 936856486981271620) (lf 106507)) (node (lf 3288719399) (lf 1035940071326973976) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 8043699252721969889338) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1103496271471706186) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 1008908577555300392) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151174) (lf 8412697187890150195264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924214) (lf 7674584206371291693076) (lf 25233924214) (lf 25233924214))) (node (node (lf 14832279693) (lf 918839882200645643) (lf 14832279693) (lf 14832279693)) (node (lf 106115624272032) (lf 8264979109117012951084) (lf 106115624272032) (lf 106115624272032)) (node (lf 1810645) (lf 9150611998930776129622) (lf 1810645) (lf 1810645)) (node (lf 3326235) (lf 828750302701420570) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565667) (lf 1117018059967332363) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777863) (lf 981890277923356724) (lf 1777863) (lf 1777863)) (node (lf 61029808136231) (lf 1103489671583268896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 936849888569327652) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490139) (lf 7674611237864660615206) (lf 9518817198302440800260)) (node (lf 2751782949) (lf 864785690750451736) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1035944469373550644) (lf 1679437) (lf 1679437)) (node (lf 2040039) (lf 134702523793446) (lf 2040039) (lf 2040039))) (node (node (lf 7527046280383705464964) (lf 9328558104) (lf 972888576495386698) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 1026943867054456856) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353681) (lf 8265123232001670463546) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 7969660049559096819724) (lf 16175177937) (lf 16175177937))) (node (node (lf 14295408773) (lf 117656804573236) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 1117004865827602472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769431) (lf 8486457149184428113996) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114775742) (lf 891794096388620308) (lf 17114775742) (lf 17114775742))) (node (node (lf 10671579287) (lf 1144019866924613643) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 7896161321232462676012) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 9371981942711529554020) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326251) (lf 7674584212968361459744) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7674755353052736733222) (lf 7158066364012550996100)) (node (lf 1417261) (lf 125351036878872) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1144034160575987764) (lf 130306155323589) (lf 130306155323589)) (node (lf 129757540335786) (lf 1103489672657010736) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 131950455947288) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 864785690750451752) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 9371981919621785370682) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7674611223571009454092) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 136347495333899) (lf 2214797335) (lf 2214797335)) (node (lf 106115691405487) (lf 1026940568519524392) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885015) (lf 8412679184486756958292) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 7674584207470803320854) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 1008923973335646294) (lf 15101075617) (lf 15101075617)) (node (lf 15369674949) (lf 8855419034664868462636) (lf 15369674949) (lf 15369674949)) (node (lf 6778806307) (lf 1103472078591655956) (lf 6778806307) (lf 6778806307)) (node (lf 3211583) (lf 101165807943712) (lf 3211583) (lf 3211583)))) (node (node (node (lf 882795696851353733) (lf 3482023) (lf 7674701315354766327856) (lf 882795696851353733)) (node (lf 130303739125901) (lf 918839882200645656) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 7527136375461634375738) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 1103490773108179006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 126452897726504) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 119852807651368) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 8486457142587358347328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 1008908577555300363) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 981879282806980652) (lf 1581121) (lf 1581121)) (node (lf 120960977617098) (lf 9150666041026793046100) (lf 120960977617098) (lf 120960977617098)) (node (lf 3227925) (lf 101165136855062) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 1144034161180262490) (lf 15235113123) (lf 15235113123)) (node (lf 13893165251) (lf 954865381221548084) (lf 13893165251) (lf 13893165251)) (node (lf 1603336999258325028) (lf 1103489670912180246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 6494019616045590200356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155211) (lf 3359103) (lf 972886383511928902) (lf 1155211)) (node (lf 4228243499) (lf 1008922871206674456) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 9150503897146556252218) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1103512764549021776) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 1116994970222805032) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441748119) (lf 9371927879724791709760) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130745) (lf 7969741118750436147220) (lf 16712130745) (lf 16712130745))) (node (node (lf 120956615032972) (lf 963875882433953856) (lf 120956615032972) (lf 120956615032972)) (node (lf 4765294659) (lf 9371783753541599313964) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 9372026971011221946454) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 1026915284114751620) (lf 1144040757645852683) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777873) (lf 1080969471201902644) (lf 1777873) (lf 1777873)) (node (lf 16040911075) (lf 134700912590880) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 7453340379872779288612) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 7969786164642314584102) (lf 1335429)) (node (lf 1400875) (lf 1008900880973791256) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 981902372551442484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040049) (lf 1103492970520854566) (lf 2040049) (lf 2040049))) (node (node (lf 253963) (lf 105562176487448) (lf 1071971067906211920) (lf 253963)) (node (lf 62126769446957) (lf 1144037459110920216) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 9150566947541339553850) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 6272586616372495335436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47830836387863) (lf 123154362794036) (lf 47830836387863) (lf 47830836387863)) (node (lf 532533) (lf 1008922871206674472) (lf 532533) (lf 532533)) (node (lf 53332287332377) (lf 8265105227498765598796) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 936830092662407188) (lf 3195139) (lf 3195139))) (node (node (lf 53328528793625) (lf 963886877550231636) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953868503918561476612) (lf 8486457131592242069548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315872) (lf 1103463281961631756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 6494001599448057430048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 303109) (lf 3424615) (lf 1071947978162028582) (lf 303109)) (node (lf 24741897609229) (lf 139646432870424) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1117015860944044084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 1103500667773452336) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 94567060045864) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 981879282806915112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 46734814781461) (lf 7822338327135587500096) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 864793392096739386) (lf 5972959257) (lf 5972959257)) (node (lf 12953575583) (lf 1117015860944044072) (lf 12953575583) (lf 12953575583)) (node (lf 16711950553) (lf 8265123246295321624660) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1035945571099918422) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 9150593961442522431532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876195) (lf 1103489670777962516) (lf 1876195) (lf 1876195)) (node (lf 3326271) (lf 891800693458386976) (lf 3326271) (lf 3326271)))) (node (node (node (lf 2751668229) (lf 3391859) (lf 891809489551409200) (lf 2751668229)) (node (lf 130303739076749) (lf 1008911876090232856) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 8265006138411358617658) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 1103496271069052996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 94567060111404) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 131948911951912) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 8043744292016778559552) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7674566191972782178324) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 1035930175722176523) (lf 10805797005) (lf 10805797005)) (node (lf 4362477601) (lf 1080958476085526572) (lf 4362477601) (lf 4362477601)) (node (lf 15101305051) (lf 9150566962934502342742) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7969930271034297679894) (lf 3293463) (lf 3293463))) (node (node (lf 55528088969251) (lf 1080987064931844192) (lf 55528088969251) (lf 55528088969251)) (node (lf 15503909063) (lf 1026922976333217844) (lf 15503909063) (lf 15503909063)) (node (lf 15369789605) (lf 134700241502230) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 828759099465662500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155085) (lf 3473791) (lf 972891881070067792) (lf 1155085)) (node (lf 7449600047) (lf 1117009263874179096) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078771728) (lf 8265096210403906191418) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9372026984762097385646) (lf 5682263784414951669772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 963875879145439272) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 8486529200181396406336) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007261) (lf 828759098391920660) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 981890281211904064) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 8043645201829859950636) (lf 6644359235) (lf 6644359235)) (node (lf 52232909938767) (lf 9371954915616207143002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 7674638252865355120666) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 94560953106456) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 963882476215304244) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911047) (lf 1103478676735262756) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 7674728330355460833316) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 8781559996377811468324) (lf 548869)) (node (lf 1324114368224616482) (lf 117653515862040) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980291) (lf 1080976068271767604) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526567) (lf 1103492970386636836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611021453) (lf 123154362793995) (lf 7969930296323065118788) (lf 11611021453)) (node (lf 11745452199) (lf 1080981565829988376) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 9371900854828492554298) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792661942320) (lf 6493920523659648335884) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 105562176487476) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 1080969471201902632) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 9150620994035402981440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640414) (lf 936849887495585812) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 1035933476472012864) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 9150449846254446313516) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664186958) (lf 8855464099248444571744) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3309863) (lf 7969930273233320935450) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3440993) (lf 909828290939273254) (lf 1597575)) (node (lf 11745468587) (lf 102258474123288) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1117010363385823284) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878283) (lf 1103478677137915946) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 123154362794008) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 1117019159478976536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698586323) (lf 9150593969139103825978) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7305649320498383061004) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 125353654517812) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 1144030862041055272) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691900407449987498008) (lf 9371954907919625748556) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 1026937272333533268) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 8412679162496524402732) (lf 15369543875) (lf 15369543875)) (node (lf 123709823844560) (lf 134702523580428) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309873) (lf 828759099197227040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 855785096081817648) (lf 4630683653)) (node (lf 3020201997) (lf 981886979388424216) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 1144039658134208564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 134703463465030) (lf 15906676941) (lf 15906676941))) (node (node (lf 139277) (lf 105562176487464) (lf 139277) (lf 139277)) (node (lf 1532083) (lf 1116987273641295912) (lf 1532083) (lf 1532083)) (node (lf 1531272257522401300) (lf 8855355995265201438784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007253) (lf 5903633724897170210836) (lf 2007253) (lf 2007253))) (node (node (lf 10404368998033136959498) (lf 954865384644313146) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325087) (lf 1144046255204073512) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224275482) (lf 9150593983432754987092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1144031962157006934) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 9371972904725949218860) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 1103512760522489876) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145138219417604) (lf 3449251) (lf 936853188446388286) (lf 145138219417604)) (node (lf 1062946280693858444) (lf 1144019866924613656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 9371810782835944980538) (lf 16040714443) (lf 16040714443)) (node (lf 17114734831) (lf 1103500669249847366) (lf 17114734831) (lf 17114734831))) (node (node (lf 936845490254913676) (lf 864785690750451723) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819259543) (lf 954865381221548072) (lf 12819259543) (lf 12819259543)) (node (lf 52232641470535) (lf 9150548936441364922432) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 828752501322055700) (lf 2023639) (lf 2023639))) (node (node (lf 10805747853) (lf 1116994971498381370) (lf 10805747853) (lf 10805747853)) (node (lf 106115288670369) (lf 7822257251347178405932) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 9371954913417183887446) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 1071939182069006358) (lf 3244315) (lf 3244315))) (node (node (lf 88253503491431971867082756) (lf 1035953265466703883) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630405) (lf 918839882200645684) (lf 1630405) (lf 1630405)) (node (lf 61029808365639) (lf 1103478676466827296) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 855785095276511268) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 972867685774458916) (lf 286739)) (node (lf 15503515811) (lf 139646432772120) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 981901273039798324) (lf 14698537163) (lf 14698537163)) (node (lf 16711999717) (lf 1103512761596231716) (lf 16711999717) (lf 16711999717))) (node (node (lf 13758472325) (lf 2684551179) (lf 8781623065464292442182) (lf 13758472325)) (node (lf 16040452263) (lf 1035947767908483096) (lf 16040452263) (lf 16040452263)) (node (lf 16175079633) (lf 8486466146488078221370) (lf 16175079633) (lf 16175079633)) (node (lf 16175194321) (lf 7305577262904345001996) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182836929063844724740) (lf 112159514787892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466155454618) (lf 981896874993221672) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348821) (lf 9372062987713613070400) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388927) (lf 7453367392674450538516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8265060173910305767468) (lf 15235375299) (lf 15235375299)) (node (lf 105785658223678075989245982) (lf 9150666047623862812768) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 828752502127362080) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1071957877524906022) (lf 1335443)) (node (lf 12550791339) (lf 117653515960344) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1035947767908483124) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248842) (lf 134701583679530) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 125353654517784) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1144050653250650136) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 9150611983537613340730) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 7674593209172499939340) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 131948911951883) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719620923834398) (lf 1080981565829988392) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136903762043093) (lf 9372062994310682837068) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 1117009265149542484) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295867589) (lf 8265123224305089069100) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 1103500665357533196) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 891813892027105312) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 972878686393663536) (lf 11074183301)) (node (lf 130304007577771) (lf 1080966172666970136) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1117024657037197364) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 16443179102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 270353) (lf 123154362794024) (lf 270353) (lf 270353)) (node (lf 12550824083) (lf 112155286732840) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 8043735284817523802176) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698143899) (lf 981886979388424203) (lf 14698143899) (lf 14698143899)) (node (lf 17114325167) (lf 918828887084269612) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439179) (lf 9150611997831264501844) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 1035947767908483083) (lf 12013854883) (lf 12013854883)) (node (lf 1468229559387742274) (lf 9372026947921477763116) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 55531981545509) (lf 1103478675795738646) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3187075) (lf 107764488323140) (lf 221195)) (node (lf 4228259887) (lf 1117004865827602456) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 8265060181606887161914) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1103512764146368586) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 1026922976333217832) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038939215151126) (lf 8486484164185122619456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 6494001592850987663380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87971266199692) (lf 954868683179196480) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115624206496) (lf 8412553061706957799468) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810637) (lf 9371972927815693402198) (lf 1810637) (lf 1810637)) (node (lf 3178785) (lf 7674566195271317061658) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565637) (lf 1080990361923141643) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335813) (lf 1008911876090232884) (lf 14564335813) (lf 14564335813)) (node (lf 65427854647335) (lf 1103490771094913056) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 972878685588357156) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 828759099599880230) (lf 1106053)) (node (lf 3288670247) (lf 918828887084204056) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1080980466318344244) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081637) (lf 1103486373450989606) (lf 16712081637) (lf 16712081637))) (node (node (lf 253969) (lf 102263641554968) (lf 1071967769371328586) (lf 253969)) (node (lf 62125695688745) (lf 1035951066443415576) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966672) (lf 8412697184591615311930) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177905) (lf 666609716973174796) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558232961156) (lf 119855827861556) (lf 116558232961156) (lf 116558232961156)) (node (lf 532539) (lf 1144026463994478632) (lf 532539) (lf 532539)) (node (lf 53332287348761) (lf 8855392030659290234956) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243271870) (lf 7674755343157132083220) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095707) (lf 981896874993221643) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 8043735273822407524396) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 9372026978707803340900) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 7969732118148251156512) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7969930279830390702118) (lf 1089541)) (node (lf 26941055131685) (lf 126450682724376) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1026943867054456884) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857051963562) (lf 1103490772168654896) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 136348502523928) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 918828887084204072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 9150666026733141884986) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 765688908775505932) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 136348770959412) (lf 5972893719) (lf 5972893719)) (node (lf 106115691405471) (lf 1117012562409111592) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272277) (lf 8855401042256591503444) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 1008923973604081750) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295801989) (lf 9150566939844758159404) (lf 14295801989) (lf 14295801989)) (node (lf 6913024067) (lf 1103473178103300116) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 1071957877122252832) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3506545) (lf 7305793455477668479024) (lf 1237127)) (node (lf 97318390243469) (lf 954868679756480536) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7822284280641524072506) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 1103496270666399806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 126453166161960) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 123151745187880) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 8855392024062220468288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 675621314274443284) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 1008908580441292858) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592305) (lf 1008900880973856812) (lf 4362592305) (lf 4362592305)) (node (lf 120960977617050) (lf 9372062998708729348180) (lf 120960977617050) (lf 120960977617050)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 963872580610506804) (lf 15503777987) (lf 15503777987)) (node (lf 1603336999258325028) (lf 1103490770423824406) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 828755800930730020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1269899) (lf 3383707) (lf 108863999950918) (lf 1269899)) (node (lf 7449468971) (lf 1026937269984591896) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 9371864826031473524794) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 134704670687320) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 1026915282100977708) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 1144016568389681192) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415303) (lf 8412724209487914467392) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 747678908312502292) (lf 16711884985) (lf 16711884985))) (node (node (lf 120957017686156) (lf 963875879145439243) (lf 120957017686156) (lf 120957017686156)) (node (lf 5033730115) (lf 7527136367765052981292) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001951) (lf 9372062999808240975958) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326241) (lf 7674611231267590848538) (lf 3326241) (lf 3326241))) (node (node (lf 125355399856260) (lf 1117024658043895920) (lf 125355399856260) (lf 125355399856260)) (node (lf 118761216065732) (lf 1116998268757737524) (lf 118761216065732) (lf 118761216065732)) (node (lf 15504007367) (lf 1103512761327796256) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 7674701308757696561188) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8781442903887011250214) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1026915279751708696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 1008923970718318644) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136355549855972) (lf 1103496269055787046) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385055) (lf 117656804573208) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 1035953265466703896) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933395) (lf 9371927876426256826426) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 6272613637970259607564) (lf 974947) (lf 974947))) (node (node (lf 1252017190694215698) (lf 123151745187851) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 532525) (lf 1026937269984591912) (lf 532525) (lf 532525)) (node (lf 66526426865689) (lf 9150548943038434689100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 972858889681436692) (lf 3227907) (lf 3227907))) (node (node (lf 53328528744465) (lf 963886877818667092) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940561512599404548) (lf 8855392013067104190508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457250336) (lf 1103464381473275916) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 828753601639006240) (lf 3178801) (lf 3178801)))) (node (node (node (lf 565253) (lf 3457383) (lf 828759099868315690) (lf 565253)) (node (lf 3020251149) (lf 864793387331960856) (lf 3020251149) (lf 3020251149)) (node (lf 8117504253868195217548) (lf 1144037459110920244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941677) (lf 134701986332720) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 9060122664) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 1008900880973791272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 909828289194442764) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421454868) (lf 864793387331960843) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 17114341567) (lf 1035953265466703912) (lf 17114341567) (lf 17114341567)) (node (lf 1117015867454570708) (lf 9371927890719907987540) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1035945568885194763) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 9371954890327439704108) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1103490770289606676) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7969903254934091546656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668241) (lf 3252619) (lf 8781541988576371720240) (lf 2751668241)) (node (lf 792728653582860428) (lf 1026926274868150296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 8412580091001303466042) (lf 14027448523) (lf 14027448523)) (node (lf 13503584177088541343790) (lf 1103500669115629636) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14026940557) (lf 94561490010123) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 136347495333928) (lf 12819308711) (lf 12819308711)) (node (lf 52232775721031) (lf 8265105220901695832128) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 7969714097152671875092) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378011) (lf 1080966174210916410) (lf 14832378011) (lf 14832378011)) (node (lf 1441187619047604256) (lf 1116987273641361452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 9371927891819419615318) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 936831192174034966) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 1117015861950873696) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 1035930175722176564) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676901) (lf 1103512760656707606) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 7010555471708161441828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9887652990688889487364) (lf 3506559) (lf 114361558089808) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1144030862041055256) (lf 11879702699) (lf 11879702699)) (node (lf 14027448525) (lf 8412670162993851039802) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1144008871808172043) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 981890277923356712) (lf 16644571321) (lf 16644571321)) (node (lf 135804116066455) (lf 8855464081656258527296) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941725) (lf 7674638249566820237332) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 1008911878707740736) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8265006130714777223212) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 9371972930014716657754) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 56627600613411) (lf 3489988632) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175256455500821782538) (lf 981896874993221684) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911015) (lf 134702523777060) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 7674737337554715590692) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488e3b981a2a44304f40d251b3a366018290fc06f01da051290ec5c90069486e3238700a43309bc06a835b05452176325843c8afb15fc2be885d06610f8602d83e0a42f18fc13147bb903e1eea3efc7bf0fbd44b639d876390de1d8a3a1c26d019644b411d8742a42b01b40658243008601fa909c0eb025e047a908c1e32165483e0c880c2a41b00cc1e1478f838a07da3a6c78f044502963a680a4a41714c42d6520981ca118406152078e4e020a902c48f0b59480e340847aa4031f3439751ff80e61c948f051fd8be247ee3c3883aa33346640d451f984e644b28fbc0e522ad1f6e43887daa2af01e413f80c28e8f02943a3886f0e5e019400291c285670acc061458f8e0a163a3e8c0a522ae04823a5c0a50e8e1d2c437885f0e5e1f448fac06323e7001c1e551f181ba47be02c8281018547b633f847ca3cf061403791e6a3d7079c8f4c31d0545479e07791748917122c06151e5815e0af28f1c0390105478622583790799477e052874710de1fac23d47518ea202928eec135024142f62cb90bca3b71ccc3f7519b826a466a8ecc7470149475e382835b0a8633d28eac0a50e8e21bc8e9c72f00c9470e0fd820490bb470c052478790e62174355474380fe1d0c3c351d18d360af28e7c215007a01828e6d14d00d1472e09a80cf042e09b489d51c9807e018a8e3c59708f945760bc80ab017a1c14330832f0cfe0d5415e513ba2ba207c3c38203001e001489d515d8e6e1d748ae51c58e0a0cba8e1c74d0f73211c3dc51c18d360aea8dfc7590ecd451600a80a5228a1c723c9c81f0f2546e60c2806f23711f2642f87c8a37b071c13151bb8d2243023ebc7bf0fad46e619681450f76207c3b547278e4e02928dbc04b04a246d60e381f08e931d240525147860a02948a38144a17b029423e90bd0e8d46ce8bc81a2a3630d8417d51af949e0c6451c51ad863232b28d5c0c700fe018c8d4c7330e7d087e182821ea34f12842b88546a34b15c46c551a3893a13028d0c071043d467e8c6919d84361e2c434519b819e05f40d1811f23331d643b951978dee0bfa8cac7f50f7e1d128c9c7930e87207c3a1478b90aa1e2a894c0a52252018a8c8c49d0a3e445a8c7d0d70b39463636586ec901f21cc407518b8b3a462686b86ee90cb219c432474f8e9e0292402c805105621fa3fcc8730ff1461e0da836ea30b1b4c2ba870a90eb21dc43a91128ea71d4c4388730a307118c06151818e9a1e140528659041545fe110878f814a45143c7478d90de1e328bec31916c145ee0df85ed04151e0e42f8782a2f31dcc399c85f0e6545de09a81a2a2eb02948ab8124a2e7038c2d281b68e7b21c439e479f8f3e0a928b8d0a5105944ce2e986ab226620b28b7c071037e458c110916b8f021dfe438878e8e4f1d1c437873a8e4b1f5c05287270ea11c6e3bf87870e361c9439787d522d545b63a580a48e4302943a3874b0e361c8439787d122d7454c0325169814a0f343a5916790be1f428b2c787103e1f528b1c1bf040945861bc84eb07a5457e0779154a2bb0184001811e8f4301fc151873d10e21e828adc07b08be030a8acd157014945568aa80a48eb3217c3ac51578eb2217c3a551558e9a433c08f47a78e4a1e9a8a9c0070799454602581f08eaf21bc3ab514f80c245360529129a2521cba3b4c8470ed144de89b877ea297060c08f514990de1dfa3b2c8710ec91f3643787cca28f1d948a2c8710e91450e1b28352a2831dbc0d2513f81aa068c05291290edd44f605582b68eb71d6c4238784a277047c03091398eae44de437872ea26b21c43a9513390ee216a898c7250f0d44be06b81a283f71e1c05287250e9d07ce0f9801d03f5056603b8158a25b06fc101415981f60562895c2a30f3f02943cf912990de1d1a893c059051a0714108485390fa1a14394c72910a54496365872d0e11448e00f803303e1448603b8158a14f1b2c853511f8d96447628686eea2371b1c1d7856b09a544660e781d10d81445e261872b8ffe1bbc395886a8e5b1cb443a51158112111a889c6cb0e15444643187ab90e61eaa396c72d10c21bba887c6db0d860bf437c510d8d961bba885d0c9006944262ce849b104e441e3fd84c2a20b0a7c5e151038b3644063fc8873104943fe2508546a1fb0c745ac50fb893a130a87cc5610e011fee43387faa1ef1b5c38950f581c60dc2879c7f7101b21dc40650f1901a21dc43050ef81c20ada400c877100143b61b790eb856a0ab406150e98d5e42da873c289046543962b58647077610f2871c39d002a1f144378718a1c318f42b084090879437e383868321bb21d443b884ca1b71bac86cc59b21af21944338826a1ab126c26050d38392071c1894509870e14223d9c86f0f6543463e990cf908e1d6a866c5f70c021b02865c0b5017600d2864c1c903961b02863c0f9096d3c5678f8ed709ca3c522cfc5730b3d205e4378816a18b159c22350c38d861b5c37c50c181c20d9c15e50bf88f21f3485ec86f0fd542ee142867c8a1301ec23284128a07142435b85028b47168c380442780f60e04213845f082542e635890b78ade1c0285ac1cd046542ce37685d32163218c417c873105d42be32590ad8ace1c02855c4810922030a854c6cb0c1a1934853c6ed0e122184852c87710e9428e36785190ddd428625484ab0069427e2b884a10a89) (ReplayFast.packedGroup 6 0x25742b989cf231305542ab4889911214844594889a31226a415989f50d962224035806f00e61bac4318861101e4294981930f0a921c2c4e783230abe044c08a892b063225740aa855b26360c3a987d1891352203c98182b313ea15cc4e7855f261d4c7637386c0a623273c986c5730a914c0e03780730932129c9815189856627d4365851b2312041c28d9107139e4c34988510780de01cc96a849d220e2042986d30d0ac6165c0cd851b056627d4365815502e601243778107056627d4365888900d6218c43087f9214a130c38584990646156c18780f726370b342088034a623146c988859ca6330acc88689f4a62f0ec4223531585120d4a988c2b313ea15d44df85732622273a989c8630ddd4c462568563261f155c0aa930da5ae2572985c1a10b414c261c985d0a60f045426c45bf8b8216fc01a530588da166a975c51b09861304083839325c705dc223819b08da1682159d2eb13b615a497142ab85560aca981c54b139d4c060d981ad01854bfe31d8700a5fb10242aa52fb8a6e169a97cc3e309a54bde03780730aba159497ac9cf25aa26a2979c2b106dd4bc61168630a5db01cc036855f0ac226a44cd92e508464bb44f752eba5d64b8e97092e30e021acc49583190642257447c92ef845a0c32971c92b06320c7497152eb80de01cc036856d0ac615bc97589a9139e266c4f792d510261f9c21192ed873218644f352eb80de01cc2b685630ade26a44e7899b25aa4b94974c7e710254b9e158869ca5cb01cc03692dca5c7257419c8988a5c318fc47c92df864224aa96ec47308414b6e8d392d99022219437752d7863224aa96ac49d0a954b4e3ea9167226245b40058204a5a301d406d80c2a59f006c0f851fba3f617ca198c30506614b3602781f6a5971cf43e752c981a6031c0688ebaa58f0f34962d20100c94b0e275887121a20492960c6c503ed4afe2e1862ea57b1d3c3dd832ca57715a40bb52b9807e0f3495bd20100c54ad6141836123a14ace2568554a563192c22252af86b605fc8d952ad8312047a955c5e107860fcc2af84d4a55312b42ae8554a54f0334022841d0105498631d9260a54b06441b281b6a54700f4032521d8b964872349c2850d260af27adc56b1e331b1c3804ed19da204c409d8f5a9da33b4409b8f18a54301d40ba529f8ada1c021c5c38b07121b0294ec7d707954a6e0388275228d1d360388275060a1d32918c25b246119b63368710a53312742a252978f06080a8e7c1bb239e4a5689b8202a3a303948e85293889e20aa948c0570332030a947c6df0e294a3601c841d2517018c944d1a901014a1e39c87f508f94a1631e8634a507199c3195281850a1a4415d527f88a2477a907c057241d49f634c8700a4f70964380527984ee45b293bc6430e0149d61a982c7062549ce3228264866f0cdc06152718cfa49be2e18634a23714b4252911aa4db0dd41e5526b8cd2030a934c4dd0259499e31f8264a4cb004c1e6526385de0b9c36052618b7a18d292fc6390c6949768ed8478a4b745e40d25259883a020292bc599034949562fe83e0a4a71d6c1054015a19e005234ac6950e01494641587510e5e1f5c8f98064a49f1b0c380524d89d604928a0c82b2281492e148867ca49312fc0885247a1a607c2922c121237e051a921c81d0cbd49061bf83e0a47f00940f8523d89ba17941f0523b84ba1c0291cc301028948de86481f8a46b1ccc032520381a2480a919c375079948c621c8094a45f18fc130522d8c7a1c02915c757229548a62f081f2a44f037c21b8094a44b05ac3804385870a0e0c36052138096097421d8094a413061c415520780c244e48a552038d02114423d51ff8dbe1c428f3c8290b35478e08b856d02e54776065804304861e828ecc7010bbe09740f951cb826a452a17cc6e705e50bc617886b905f145968b283cca2bb11748ae47a180da1e823a1c06d0e85471e0369206a30309ec8c051ab81b2480a8b7c45323fd087e038821ea2c3034c23c4877889e471a2c7c45d0b1d21ce13c91e690e311548b0486f80da46aa433c17d2425217e02d920890b705f48ee485582fa472a425c44d0799212603691e2908f09cc8b74841809e07c20a2c06f0289020e0368082844301c4110414780de051a0a5c06f029501fe036807e87fb01cc1fe414980de05221fdc07307f50ffe03983fe810301b4040483f88e6107a111c071044510060398400907b219c41e480390ce200a3b0c8670ec120c643388308fc721cc3f1479990e61e6238fc85f0e3d1d5642f8754905721bc8ec471990de1c623ecc86f10811f0e43787d88f831f0c3e047b18f861ec23cec7c30f3920a64158828902b20ac40a47ff90561ffa3f4c82b0fd120e642a883e8fcf21543f3483390aa20ca355c8770d55208643b88388f7f1efc425481f8f7e2082405c7bf10151fd63df87f48f971efc3e5481d903e21223bec81f0ef92026423881c8f8f211c4044775908e1dd238ec8710e391dee43887c68e4721c43bd46ab90b61aaa00ac72300291c7e38f80148e3b1c7400a47198e3200528d9c0cf2365452e077914aa43f05ec90f50e780f2439a209c07b0825025603a809484230164108423380f208ca85ac0792169135636384d4825b015c09645e38d8a178a26dc6c709b5135e36384d689a71b1c26944d98d8e136237cc6c30df1)) (q (ReplayFast.packedGroup 6 0x219c9d288e4a78320042774eb184863ac29dfc1e10bb14e1e29a9386a75b01ec03b85630ab114ce299938690cf0c6c9d64015802a219a9dec4870b594eee8528708a50718e494153b98ffe13029dbc0750052006403b811702e919063208700a76b15bc22153b38c6a18dc31c867ca763193438453af8aba4e7a9d6c31911c14eae03a801900f200ac0fb8264a75314dc26953a780ea01e41589392a73b01d403b939ca74b0c8448253a38aca14ac88b53a18cc220743a7539f80f601dc2ac539d8ad206d40b9539b8a3a43ea9cbc07b00ee157c9cb53998936144c26151e380ea00a400c807723c605ba9cbc4a70ab54e5637f81728beb17d436053938c8a098a9c8c8330ba14e3e05980a705794e3600c802b03ed4a0e03d807925054e2e2b98546a71300e403191a910914e1e36c86f8a70b199c34e47258e4a0f2a9c1c287039a08429c0d139023d4dfe1409376a6fb013404a41d583a60754360537b8ae2203c412859ca6f301c4135874ea6ef0714108537581ca125a9b9c1bb0e314dc60708367056d4dbe22b83790bda0f4a9b6c5ed07a14dae039845510554da613c818d22d94d9e10a81bb03cd0e2627e838907c14d960249362a12b04dc0914fc18b2616327dfcfc1212a165c7df4fc18b2616647e0536381ba093404a53618da21c229afc0e126bb064c061535b8d360d9c15c535984fe092c9abc1c7046521d643a8860a6ab12742a353538bb242c4376534780ae4d1a8c4c4ad23114d4699c80c300ee0c4a9a7c419082e3a329a6c68526971ca443452b7a56e0f2a9a4ce95026e39ea405c80b0e714d1e02d8502a68b038c06d8e92a58b113496283d0a687150c1fd533f84764cfa3cac7bf0f294d060278116a67f01fc8c991a0a67b060c0778144a67746a403f5249808e492299cc0790512030a99bc509266b18f43185333897e148a088c4bf0222018a3a9c0eb01de39f2088c753022110e621c80950c8a125a998c10122414cbe38e8730a65b014c2f081f6a657014c01a53298b8a4c9e37286c0a62309ac0de8237044145660be915902454c0e18490e6857f096c06e809485730afc05682b8a5fb0db40b48700a5ef0ccc163830ca5eb15bc0498176a5db193c34252e3a26615d4970c7f7214a1c1a5bacbe506422dd296fc50f2211266e4cd850f0aea44cc19187f906da20940cd859ca5af16c42e951338936143c261503d89be130a4fac64f207927ce2f989ef904220b24cdc49b1335279e41785d293b716c489949cf8a1e15d48c2859d135320a443f499b8a1e461426187fb10f523e62b287009027159426947e7895a155a159d2e10565135e2b4924e85670acc4ed856925bd0ace15989e709ae186c4f942b3a5ae273c039806f056627d498688130fce27bc47c89a900da4b7c2b789bf133527be31c863d13de4b944cd52df89ae493c4f948f989ae27cc361856d11f14b5e26b89f30ac61b0c47c52a9894e134a6f0c6390e01257606f849691f34b7c47c892b8c7e1c02444c5730b3915362af84a709a9135e26b8863056646344fa44d789ae18e4407806f00e615344ed92f70e021ac436392d725e9153626b86390a9a203c15989f500de01cc98689cf25be23e4380806f00e224ac18c895d045a05546f0454d901e1f8c15989f500de01cc2a644d7901e1f8c15989f500de01cc26b92f713b61536976931089af27bc40787e3111201cc2a689db09ae26a498184d9072620fc1d7899a89af135c4f387e311120acc4fa86cb0a364b9437592df133621ac47c863d105226241c992e293131fe441785d10d4a13022a6c4d713ce1f8c444807300da15344cd8989135226fe1cc84229313203c981853709a9153626b89e7101e20bc44482b313ea01bc039898913524c0c26c84d5072614ac2e889bf0d4a153497e89ce8a9b15fc2a64989901e01bc03992d5139e1024954839313114aa6039880f00de4b544e792a9137e144424d87f909814c6631d9318a23f129c26c44d78c76135c431880f223e276c97b93198d8a1c0288fc4d710c61f8c88f899b25ca18644f7511fa6320e4c03984d710c6203c0378889223e26a496a89cf0c76146c43588290ac24b7c47c92e381264b8a98cc07309ae218c407806f1112447c4d492d5139e146c3fc84c109324c9c26b88630fc601cc0368422a23f0acc4fa806f00e64c0c98689cf0abe0ed426c511d8dce142a459c6e705e9135e15989f50d96447445989db11120acc4fa86cb0dde146c28a89a9137e0ed425284d69167222498c911f11660ed426d511f8566447c4fa53198aca22ce4d488b32631445e25284d49167147c4594989890e43821ddc3bb0bc522269709117139e22244ed810700de01cc2b4892b063a26240da87010d8e1b144d489e725aa127488388110a1a1fec2d684c5090e0e644cd5117a22e22244ed92d7a5ae25742ae9188a64308b41895117820e0acc4fa86cb0932129c25689a9137e144488b531f8b7a18ba987c6b30e0122260838889261e26a428d931f220e273c039806d2642218c3f18421264f266c992c56125f94c8e2b19188a6430acc4fa930f1352146c886531fa20e273c15989f5093212b426189bf0ff215d498d530f91120acc4fa930f094e129498189cf137e203c2b98515263720942cd530f91120acc4fa86cb0ada24ac45985210dde21ac41483190b36) (q (ReplayFast.packedGroup 6 0xadc32282bca93b03840db82b7057a526e2b4946ea933007c1c0940ca92f08b413049f38b624b5c32789f2a92b1ad435786bb2232524e1408210a923144c28b85191a8d523e1ba844d083a011495391c70e7e0474a33d16707954f7e36685b127be1bb2453c5b128ce1bb2281c8a700b6015c2878503113d503e2f6940ea91b1ac4356850aa15b191c36290ac8e5b1cb4383548b8f02080aa44c6f3116d521e10b88da936b4d1c4da54858d6e520e35f82faa903062c2758120a7fb4ff4380547f863a068a91fc017247d1dae023876aa4ef159c93b547d8d761362a3dc8690de151e60dd8202a8ef193c2f854758d9e1bbaa39c36723a1458e1399162a39f08548e7547190ea4632a37c6450e0151b605c80a9057951ae01180170d8e045aa34c1552829507e370941e92c70c644b141c38386070435554678d562182a32c7d322ce433c8b680090241517635d86b50a0d516613c913aa8ab02dc05481b6a8a33d3c09a8faca89f1b2c383543d881218baa1dc64b0126111aa0dd18f0de14b1e2af8700a28b04bc2ce4fa390d6066c77bc8290b3922ae05b80a9036e512a379c8ab0de6273ea11889c915722ac37b86f3016e02a40118017036e512c29d81169343004c00292c6922315bc93b46f385fa1bca466c5b10ba11bce02c861b205a1bcc4468017004a08540fb8ff08de722ac29a8fa300ae22ac37b86f300b20bdc16082f10666506c286861b1dee2684488899d1372233448a810d279d24460118017022e512c0cd8023002e045c191944b06ca24424d0c023002e045c4d0891d021a3c2a488d1451222273c49c5145802e00940fb8319283a230a7d1c53b115527a62f68684934f1cbc3e683ca93334b2c04048d980ba451246ac1f711a3192438048aba21e22aa464c10d098d22ae455943b119202e40548017004a234444e861d0c360af445a81f728ba0a7ca2748d1816e02a40db8017004a3cfc10a945128b1232636d80b7015206dc02d80570046005c446943d1e563eec09888c91dbe515c08b48c988da016c46788cd09d20fdc30e861b0c2a0e4c46c88d111aa11cc2d888c90ba20ebc41a93b9119522ae45588cf111a145ca2a86d9119922ae887943b016e02a402c8017004a1b6c0db89990c3a22ac0f1861b03ee51947c58fa30b32229a4ccc891123a145c28e891528ae2442455c46d00b60fdc30d89d713d211cc4cc83af134e1474455546583c602a405c82bd00ae085c7988137063a227295cc3752571518e48381e31305518636c9456a8bf0c74488545980ae3cdc09a8f96a8ab233ca2a851728ae23327d1c017004a07dc0118f3f1d963cbc08b945728b2145c467891d03c6275a79fc05900ae3cfc09a8fa2a8bb22444468059002e00940fb88ab03c63f3a765c05900ae04dc09d8eca9e5f016402b8f2ea8b3005c01281f700b2015c44f88cd122a26e40f18f2f826e3cbaa2bc05b00ae12942835455919e1474465544f842a3f92a1dd44f05fa50eca2a80571ec6426405b80a9036e3f1409a8059207602e4446821723a24192a2ac05728aa3d7ca2b9458a8b71dec1ce545980ae01647a080b9016e02a40db8f2d027a223410b91d11e95515e17e944ea8ab513c17e805b28aa13948448137111a016402d90330172085c8e8905ca8ab513c17e80572876016c281897528a70c7448a54518c3607daa27d43b289b1b6c37c544b80ae5126a24813502723b3aa24cedb288f04c4793544584161d6c09254438046005c08b5441826a3ed2a1fc2fd036d50f646781a1118d3bde02c80570046005c7a08131022e3bdaa1dc6f707ea41faa1cd0770bda420aa1bc993063a24e2a1ac05b20ed50ce38591e7a3ce21faa18c56302aa05c2a17c8c7063a22faa16c24b056d225e18c8896928f0c644a349239246237447bc1df03c623daa15c9471202043444b54298ac61c02a13c953284b0c6448e5423863a2242a10c3191279507e02c805706920b1c17d541d842e08547ee541b80b2015c19f82f0a1f3192c87c5419821a44ca8fac7350fa647d2a0bc71b04095056163830ea25b065427c812c8ed703340c3854324b244b43b554138ac605daa08c1bb281f09ec102540d822e15b4269540b879a028c102540988f248d691a87eea80f1f243ee54058b8618daa01c60526ed500605f80af036d4ffe143824f27fb18e415d53fb885e4cfe1c084128ed703b40a341458dc21c4a007c30504761dac0a28003001e4cfa3b5c76b0ed21e4c3a0821f000a01fa0a5c54302954cfe135933ea7f3060c0778124a7ef062c3a753f586c60c321c7c38f0d814fce05480a70702014401a53f184e6082a9f7c1890249100e2b0840325654fb618e8be0a7d714c42d3934721554fa60b992bb01ea448297cc52b0b4e129497c8500a7cf4c049ea53e58cde1c4a9f1c12d05f5248e9f188d103be248a9f1c1e503c222fa9f0c059042200ac06153df90c620bc2e853dd8dba1c429edc6cd0dd54f66252931ca7af1a9c16b53d58ad216aa9e9c6e1067e1c52888d3d31066174c34f86a70dda444416b53d38f5a21a416b86a30dd94f460c99338a79f078c16b87ad0f5e20cc3ff85d30d4a130a25ec6a5097a175a9e6c84f0d154f2e2048444a7931b9c28053c78ae615129e2c64b0126098a9e1c3a7077200d2937c07b00f249ba9d2c2930d092396418885090cf) (ReplayFast.packedGroup 6 0xc745c355b3ab662fbaaddc399131156e61908bb0970f0c845c355b7863a0c845be55b5863e2d7aad9c31f16ad56c65f695af863e2d52ad5d5ab2b5b0c741908b88ab572d8418f8bf8ab530c7452e55a7863a33aaad2c31d19f5568e74795a189d63a5aacfc1df163d131e2638834ab3b078c564559b863e2f9aaccc5750e0d565e36d82fd05e520864108860ab2b16c436690b2ab27146c61c559183c22b42ac7c2c72b1b1b9417b558b895a4f22ac4c5530d81561e18e8c44ab0b0c845c0448d891a16aaac1c6e32b030f74280557f8dae1c42abec6cd0dd955ee236864d0d390e3e1c6838eaaf3144428d8d60aaef039415b5575863a55ce1908b78aae30b1c199830eaadf126426150b18ba242c488644c78ffe131aab6c6cf19d153ee22f94faaad7078c96b55698692559e3708714a21315d488455659b12143c6b6556387324352a75c56302aa53ac2ab48ad915a1c52ab0c2c72abf0d1c186555daaba244aaa1d5431275557618c8948aab71b7c360555990c6203c84f55578dc61832878d0f10a9535662ba8d58a60f15ac1de9306aaab0c6463d55538632318a98dc80f2635554618b8bd8aa9f024caa6c51b25d61bc2aa5c31717bd55265ed831717dd551e18c8c84aa8b0c7418c8c5caa870c746334c6586323192633c31918cd550618e953f8632316aa9ec319193d54ee5ec9539862e2fb2a9bc31d14cd54d618e8cecaa670c746785531863a334a8c8c10d232154be18e8cda99eb0c7467a552d863a33caa95c2ff1bfd54a6018801f022d4bae2b7886310d61fe441492eaaa4f0fcc2d3552588da1a0aa91c567249d54863718500aa3f1ffc41a52d98d96146c96c9506aa3b5444432c86510f5546e0ec85e2aa331aa4261551790c61bb2a8ac8630de1544e1918141061d5446368864f0e0d543e96b8685042617caa86c0e50579542e78686811e0d54268268fa70b2e4142698c5730aea34c2a83c49d278d541625886c0a1e7127496a90f30981540e4c48862aa0315cca3851df81b2477aa7fc01f03ed53f60c7836ea9f7119c34e54f983c64442a7bd2d7194553d61578266a9e753cc18c831d18ad53ce5ea831717d153c605e81b6a1af168486b86f0a9df0c5c5f2487590ea1bbaa76c325192153ae3588700a9d302e401a54e7890e539629e85a6a9c7014c22354e1877e07bc2f1486590ca4632a6fc64f26c153760c780c2a9b709fc15e54d98dae1c52a6bc51514e553561d98446a96b146c2878c26a963146c28e8a3aa813034ca0453e98ad24fa2007c26f001d4aae02992aaa537061494d474d830a1d323d0c0cb0f4152b606994b4a8ef1b44a3b51f581a647d2910c0cf24414b8e36992e29f83113c7e052c581a64b12961c18b25850cc613a8330a2df034c8b754978c7e525a952c0e12549511e09c94468297061c0a553cb8ac24f2a9ecc6c727b110e606f8438a6cf00f49b3536d88b64db292cc0cd24b14d7e141935ea38303948e04041808201fa946c0cd2519087e13a821e90ef035c43b458f831a163a8bdc27722f521be01c886ea75315949d449bb8ac626ea497c55f125d529e02994b0a92b112ca53543b8ade50ea8ddc285237551860c8812ca5f31b7c97c512d81f644b28c4c563231148c606f92309093031c424531f8c764c7aa0bc5f9292942d6297946091f70a1c85a472b84921cac31c863f11f54f562f6941693db1a942a549bb82aa156247fc5570d7e0c4a460c4730b351cae124872b118123d618e8319127d230631f87e5863a0c84473472b8492230439588f525ca1f943f08865101a26ec31f89ed11fe0ce438a832127a927b637f81550aae156435f8625062523fe190806f00e623fc98688f0937718fc18c832111c522b635c830c8e57092437f872b106306d42d4472b8a6e52b4418863b0a1a14f429889ed115a26ec367872b10b120c628688c100e601b41cc84230fca20c43fd84c709820b5425e54ad8c7e0c8447648f58c7e0c8447a53d58d921b5c37688fc9fc306d49ea492f82aa52b247dc32111f52306190863f0c7a23a242cc10d27311e760f185d2849318e449782490c7e237c14d88c08f370f8c9e447998a5a134a3cbc53729b509261248639125d09264608249126a18fc31d879911be24943cd81e110624b5c30a82b2849323047f087970c9a09223ccc06d00e253623cbc06d00e218fc34288df109e1e6431d94d6849301bc039806d00e2535431f863b0c7a237c492890d03c209243cd87970f3a2194418880d10b21bac9df85d30d1614341c983990d4a11cc2a58913123e2464a6dc4a71025536631f863b11be535e49281e10491535636486cb12760cfc3894145867e05127f0c8c100e601c431c863f0c760ae446f892503e607847ea86251fc1534e0f092d6a9a300bc00d81f68e971d2c000800d256d533e415800d079553362099260a9971a2c9a586f0a9930344a0b54c78d7e0bdaa62d13900c5530e1b3949ca9830dd41e754bf846e4862a0bc9a1282d4fc60df93f0a97b0c6418b8a289b331b5436786d31b31529601c94a4a9771764a5cc8e50d0952de45d9125116d52d62cc847ca96706ec13c8202a963092ca57c5e1038e07d2a56c4a70aad52ae2e38034a953311418c8cae8e5b1b2c39654a786ee105c1fd54a5818e4cec03054a38206154c89054a18c7a1724203862ea93f)))) (q (q (ReplayFast.packedGroup 6 0x16405c96cea44f0134913570f85ba1b02b86c4fb2e1713d4360570986322db2b83c0eb23355c1625696deade30864b785703859600d2b80c28f04215696ad28c3e9abb1a842604d318aea3572546cd3115195bfe0cc83529ae727944ea8571138d296652c8d72adfb240418e942089631b9c25882cb0d815bee2b690a1006a044c26a4b07960e0c5c18e8aca960f2c1c5665547aa8e306267cccf9190d5be604993b4a7934f2437396f78d7e0bca69eca310afe28ba546cd330afe34f2540ca81151a15fc54156f595265bce2b88a8aade3507480b56ef81a61d2ab76c051022d3196632831d062e2f8a632cc6517ed33e618c8c1a99e733cc2b98cf898cf319c5fc56e78db65b9ab75c0f701f21b02b74c63f249d44260869108a62f15bc98b56e785960bcab72c19306a55b8e2b792b0adc30bfc17956df8ac61552b6ec1b702dd5b6e18c88c2adb30c644ad56d792a615d44a5490192020c5c48356d5862e2f82b69c31918dd3df61828f7ca0db1bdc836474d837e1d32b68c32529bd5b3e02b80b706a60bc29f4d3010186021c9f456cd896a155ab65c2ff2c5935c63668d70ac6b1bb48c69634ad930a1415e4cb7863232da583c31915c523fe18e8b06804f08b401381550ac623fa013c6c50b7a18fc11686310c6a119caf88413071a009ab63c6c512555b1636296ba90cb2194a274027804e08b431f82c72be65584994830d068a492c9a886912d87021c1315537aa6e28f2b60c22d25ed5afe31f90b6866f1b14a144335866a0cdab5ec14d06215aee31f96b98ad21c02b58c087055e098a6b9d6b119b129666b985111ae6147c52c56b7802e009c02d83c307ed5ad68b88706acdb59b45be56b38a3229ea6b9cccd0a32295a6aacd551556144c6b956b199ce144c532442b88561c02b38c1550ab55886b109670a77b14c49de520b836a15a49055591ab222d42b57cbcd0642313ab56c6d3100a1c1ab55c7db0fd95aa61908ac4ad4f0d340a6830ea28b451485154ab8a2a34d22e2c5c52955573e2bf95cead4b146454e4805900a13ba55ac31d06422ad2b51d2db17595a8624e95cf90c6218440790a52b9e151a8a2c86310c221ac3fc880110524512b4fd2db185121d63658874a8f751ec2e9569d8a2a146c5ca53c1a7822182b4dd52d18654b6e28a92daa22f14b488b569995c20c84564569797460c8460d569580fa108ab49c643088d5a468ca8478ad1f1f0c39d547b906651eab46c64d0e2d5a2e5de832118795a261908c10ad0f147c2888a82ad0b2eec1908c36a7774eec42655f9814a20242c44d279a3a15fc69355b3abf256caacec1e52b39578e0f195e2ab7356e46165683978e0c8462355d9ab3a0c84aec559dab3a2d82b40c50f2ac5580eb018c30acff1a842a3567d853e1a12b3dc79d141d588618e9620ace359c45fa567986422fb2b3bc31d188d2a062b98575150159d60f089feace70c7467f567186422e12b37c8e50d15122e23f848aab0b00cc25b50fda1fa56145f8566d863a2d52adbd5b72b6159aeab98be8a1fb0c7c87e566987160f82b33c39923465996a8f85d8acc72ec418f8cecacc305c40b9965f8092045a96dc6cf25b55976326957eacb70a7ca65565981c606dc05f8496a28b4e648a284eeacaf0a6c34244af895e1b02b2ac4730536532ab29c3f925a9594689a87ceac9f00740178116ac9b20443fd91a2ac9715d4a8856499052215ab23c2df06195916b228b7f053e2afab22c29d05362c02b21c869107217cab20c64d0e2157de0a095f6ac7f04349cd563d8a3a288a38cc7190f8a0e7ab1dc14d02be43b2b19c17102ea036c04a53278d8a16ec99355b5893a4e2a1d5c3ab0bc52e1e5c395b4aaeb55d4b194d499a92148453f563985364d32b1bc2cd061958d63668c4cac672d4418f8be8804301dc010961aac635854186562f81c64452b16c12d05e14c6e8d38571263558ae233957eab37566c5a7562996a60c7c5f55627ac4e30d42b88c28ac4f15d42b98c1cac4b2b3418f8ab0ac47587c5198519183d58865ae831f17e9587e2908515145d5846b08830f032605c2b0ec27f01ba0aeab0dc30f062201e4b0a561980ee01e41885617814e02c40db91e2ac2b0b341678034a54301dc9505613818202bc15d561182e205d4b07c0db036d58361c88034ac170c34b04c6290d81190636286408f3312942b68798ac0f12943cc560583620dbab01c32117694f8e19982c727c558062bf944ea69b4d348c655ff894a14bc26955fd8c9e1a0aafdc5750a2a1cb2afcc321063a2dfa2a5c1410a9557de0cd8170abeb0b1c1a4830eabe70b1c1a4830ca213143c88455f18d8a191c85b55ef85d60c526acc5731ab157b60f281e3157d56d6ada8bf68b8f1b942e386c0abd707940f18ac6abd315fc2b98d64abbf1aec35b95de877b15ac04783bd088d579e10b9028abcb0c845c155e383ca2af2af0c2c727b1577e107860cabbb15fc6b055db8d7a0c32aecc1e115c1575e37186c0abab077c59d55d3858e0d1418655d18abe129c029804f09b1573ea899112ab9b1b0c16386db0d81572e0f2959ea5cf191497350d9a1b24432ae4c2c70629571e18f8b50a7734ee441a55c583ca078c55a51158ade4452879c39921e5570e0b28264aab355643754b77863a2ddaae0d191143d56fe18e8b7cab7b2fcc18f8b5a970f) (q (ReplayFast.packedGroup 6 0x4592442c6510dce222c4fb86e112b622144e389d525b60504ab88fca910b416c829895b0dce3ef44fb865111160d5436488b1110a227c37788750e5a21ac13e88290b3a166c0ce819f08a202943dc88b586320cb2458c8b10dca21d4396827d06aa1b2435688b5139a193c2b68de113a122d685188611002128496d84ef02360c648dc48b191461b9445886c90d6a1bbc39688630c9a193c40788b5213e18e482fc3f90c5d416e82f90538dce222c4afd05b0ca1256e328888b0dce416c37089f70d6e414c35b905f11161b2437286ef10c24294991855f1f7a1ab48bc895b2a22257a8bcc31913ed417e37386e11f7a1944445905f0dca1ba402d805900ae008c00b81170a7e40ec7b1908d1e3e04c44fa88b0a28b4c8c4a5505f8d92271c4d8849b228a22ea7dec6e11f7926e69ef89b8a0b7145482cc521113d415e18c894a9f7b27dc3739059138e415c7de50598ca215d44fb8fcb20af1b9c46d86b72645414e9918fcb863225a27dec3192dad27de37086510dce245402d805900ae24e42ba89f71eb240cc4489435026a3ef445f8367042e41724fbc6510dce245449c8575111614544fb910d10d620a43288915127215d402c80571e8222446b9c1350b3927de4fa86e5125127d62f6872c91171b9c328888b1266245437986d713e315d449c49eb819e068c4d9d17900c5236e3288d730aea15cc4d948d9917615d444f488b8db6236c37389c31116194402d8017004a414c4fa86130c3227c44f581f703c627dc0ff82010dc222dc80f811b023a236480049f780b601647e584eb1fa127d6373905713ee194405d80b900b21b9437089f113f2407c33e89f4a0af27dc37388db20a6270c4458651017602e402d86e50dc227c445b89f9203e19f432781ff0402046c08e909111b30f1c1e4805f11b1414e32880bb0172016c02c80570dca1b844f8901f1e823d642f682171ece3d2c348867ca03f27e42ba89c2a033146c8c54fa98ae65a824afcde112bd3d360ec92d693cb14b4a2b49df8d0a27769a586ec93b3016402b89d78d7a1ad417b48cf807a4dcc8e94689a65e0192328c8cf0ca21a2430e89de92a70764859491d89d6216a479c2c725dd1a26328861913ae1a244ec85b10d9a5c52344c6130ca32474344861113ba009400b81f71e9a277c328864d0cde2794b1c934d11e60c64149949712a53d3630a86898ca202ec05c867d283e509a328c65113ba1a244ef8f4d0c36275a7a6d57f13ca18544ec86d10c9e26d4a6f832300b2015c17e82f0936b16c443c887b10fa20bc41e87292a1d1a2632889dd0d1227644da814513c926d636686ed10c2429432794df064658e4a1289b493d31924a3e85e2936b23cc4a9897f910e08b4aed48878c7e4bc2328c6510d13016402d85c30dca1832328c9dd12fe0a7c05480b9057a221c4ec89e9040226d44ef86cd0dda21a44308729214a194434489e5283e0c5c4a9468980b6015ca88864f29be417c7a68689031213ac22c81372ddd26d614f805b00ae1bccabf89e50c9e417c8298f4d09d61bdc4da49e993b227744bf829f015202e415e8059203e193c4f289e92afe277a4f4c9dd015202e415e805912fe0a7c02d901900ae3ce44f4850d09ca26d24f4c9dd12fe276436686ed10d21ca43c580a901720af414f888700b25d6c4eb85bd0c76194480e821b07e6546a328c29f00b6015c10089e920b63d1482f83f528aa0fcc32890591f52415c069817d026a44a601f9128aeb71ba4bacc5cd0c3d5c56908891cadc7182cb8054e78ace539a4f9c6d113e547d622691f48663061419856718c725c52a70c0932dc552662b19670a797192ca7043bb8c8e0eea97cc63d2795010606480408fcf15743f341538ac6054a954c55f25514ade0799460a2bb159497c438d871a5262220c27d22b910fe22086ff087d45962f69165281d216e09a91f5219e216c0088003256d0aa615782a901855d5e2ae85aaaeab20bc2ec467b8dba19ec38957538c9a1a0a1a1c0e323050d061a1834101853c2678481311ea553d604394f4aea301d403d8444ae9f5c0ca8256dd80ee01d405380b12db95d3635b86b9020949d63b3875927f1008603b8079016202cc93a8020801f032c00754e9816653a2ba5c7650e61182630486c0a57706d495d5749815a53c2af4c18f224135ee0bb817301ea4d02698d5e91a6235ea6ccc03502a2586a257c6e7095d35c66cc8d70ae8f30448d18c2aac9b5934a8357458cd65cfc34e5743862e2d2aba0c31918ed0eb61d684a909b15c563328630a07f064cb8a81b69faf01dc03c83129d6340fc7588fd6ae6f01ecb9b56cdae064c720a9c1532d994c76256931cae770304b9d573f84fe0a14318573d832a04b289ec0bd22795cee05782b6a4b3011492c5739832e4482967c02f259d5cde1c08034ae130c6c5aa517d86425c22795c31b22f93b7e18c8c9c9dab3cac76f81351da95cd60758120ae670ac413357318a36290a795c13102723caab97c38d082553be17b82f3033204b2633cc67063a53bab96c28d04215cae18e8bdaae530c145005727829e155ab92c6e52e061b02b91cca70aea324ab78c03b00c55076b78941d1f8d5c865f4971f8632315ab8ecc112e370c6463e571985ee5c5e07f86c0ae2b02b40558352ad971b9cb655713846a56aaa82c6e72a095c0e1649702ae23) (ReplayFast.packedGroup 6 0x455c97b4e9d80e201bc74e517182fa45c48cc811ea2e304bc744514580e209ac11b912aa2871f2c3a2509f8c7e135a846ca33145e15d451e508181ae495a82dc2810579416607d973ca0af11941c383e0a077003400991c290a7193ca6f829f10a540ce14291e52175407e22e84510b35228e31d88a28cc711743314fcb8c8a09827e2c55d0aad3ef632a85790e0d3e8e3fc885883f3014c90681f89ec7112c23d4a17821a285a7a0c563249d28667a08a1d0a3628627accba12c7a2ef27a0c5210a3e2e6279bc589028e1d9440c4f2d8c7a493a78fc68311ca174278ad0a109a53b862c180a49daf53ec334862e9d9b20e443e4d73882215524fcd4df22e24b5a4fac0d9089e44aa4f8c0532e6d2576216895c93ab09b4a6442d5905e1fe42ec82d50989271e31e90b693831184280499d8326450a3d4c0d9054a11ec3fa87a892d300ec07680cf12bf051cba5806292b70b6c17296689297062c270973492531164936490180f20a1c06148ef88a60de41e548db88364a2a46cc59503024882088c03b0221233e0c5924c916304e409a8ecc914716f431848818cce18c237cc1351e6d1bce06880648cb3085446744eda83e5bf2160c1c327a6070c16084ed0a07507ca1044ed83860c7416044e9846a01fa160d41f1201070e36b865100b6016402b81c30a1a140c37486f328ea218485282c1127215d48c2872d0646193429f86c70ada0bec35e860d125254446f0892c85830b0436b81c30a061bcc37c850d0ca251d443090a50dd202dc02d805900ae008c17f93e31f9615d48c2872d0646193417d86bd0c1a5b62160c6d70386140c37986f90ca21ba405b805900460bfc9f18fcb0a1a51d4435882910c2200485286cf00b6016402b8575230a1cb4191827d0cb20bec16084e90bda3d6427683f50312128c84480d31ae622048aa45e78e6a018a274c05b00b2015c8198f410bce13a435546f98a1a1be432880b700b2008c45193e31f95228ea3a8861214a016402b9185110b0c8c17846f98172016402b86f92d9d1bce28181c30a1a2454379810712b6271c328910d0632218c430886b12961fe48528829064223bc44288db0e5a166c326846d25ce2704a8889bd113f170c4434885929624bc8a2956f13391bce0e18503122a271c37986510a1a227c4d88fa322191bce37488db0a7e129c44245038a06270c37988db122a070c36b86f700b2015c17b86bf1109140e3288503126624e42ba86f28a07228c28181c30dae1944458901f12d226c402c805712be0d8c46c82fa9363015c4d88ee1026a3b5a4d8c13102723cb24b4c651016e02a402b81b7131e068477081311e5922c645886f7115522c632886f30aea0bf445848a3838619440118017022e228c29d901e91471b5c379893312c602dc02c802327c6228a4afc93300b2015c17b88d9858e258a458c05900ae0bdc1638fca91470c744c746f9858e0bda281c8d90ca1070e36b865100ae228c0e185030df222c446cc8b711b21bca458c5171e111be637c89c28a07015c281889f0a423c22281c0570a2a3c2446c90808387228c328805b00b2015c45885030d96257c8868861214a25a42ba9185211a40ec7b18f1504f213a44fa80eb031204c408f81c324a525a628188b112be443443187f9114624544b488db0a9a267444f810d0632130c24c914492d3016c02c8057211a40ec7b18f1f0e5a21d44fa845b07a203ac0c481310fa6433c090495f92be140e32888b112d2140c2ba85172911140e4b486511146270c37988db0a9a267428e850292d322c4451805712d2270c44f8ed5016e02a4a1f49698ca2016c02b85750de63d8c78a8131116d22c64518939138e194405b80a900ae22ec28b8ed5033606dc17e89f928ea218c43587f9105250644d8854d11b61672451c8a31272271ca2188b1117625a44fc86f311b624bc7e54969938e194402b831928ea25a4435892f1052236c6b98f629163194428b88ba9147008c00b81170dae194445888db0de6228c48a89c300b2015c4ea832305f60b1c82b49d5a0b221d2451c8b111b6228c05b86f30ca202a402c805713aa22dc28b903b1ec604d47e281b706ce521c83249d580b6015c7aa908109ca41da451c6510a2a016481d80571ec627c409a80cf02fa228c28a86d310ea09e44ea49f193e219424fbc279065927c628a86d3231522c632884a70abe155c4f886f3116227dc499851500ae3d8c0ad905b112127de37984a70abe155c32880571f7a27dc0ad8f63116e416e09a8fc49f7b1454253855f0aae015c7b1932302b63f1409a88969163129c45849f1894e19442ba88b1922a221618c91448daf194444288b11f7a1ba437986d70db227c446c851728a53ef632888b11f7a1484442889d0ca222c47de852128453ef64588fbd13ef194428b88b69163221445889f113ee1bcc829c31d126527de45889f70db63ef637389c293ef1b6c458865109ba1b8480f49f18ca2263c37986d70db2264c2ba8974916322144f888b10dce25d2458c88513e222c432886b70ae225e44838319264624f24f8c31d1162194437386e113e224524eac6ef10d620a4430880110c6203c25092db213e166c277806f0896457a4e8c0eb094613ba458c6e9110a02dc02c8023116221d419196ca939b51047aa495b863a25d2458c8850dc250da445c45b0376))) (q (ReplayFast.packedGroup 6 0x4ddc8ea82191d015ec618c91a08f4b48641ad817f0f4946fe12b92268bf74fe48df933c8beb17ec2fa57af8b32164c7cc57ad8a3e14846a044f796c60c6c18f8bd089e713dc27986c09f673ecc09b8f269d8f04dc09d813d1d8d45de06791769eb328647ac57ab89fe1b02bd4c56f088d5e9e3738504ae4f158cb934b63863a0c8418c8b62af4b15bc21e57a3a97a5e8651f831d144d48d69a78f109fbf3f7c78b841b1d253f7e20e84171d213f6618282229fab3f7c7ea826f1fb13f7e13582751fbd3d8e06992351ec55e7e09a8122af3711a4bcd478f8d8a1e3abcdd6e30c1600cc1f057918d5a1acc17b55d580e25752bc4d789049a5e42bc4d79b01a61914bc4803d0d860ac411a82ff2f2601fc39f873300ca085470a979d8c265df2bcdc6c305620bfc34d8e4aaf332c0c18e8ad8af2f1394169579580a60f0a9c4c0c727115e4e36182ff1b4d5e26bc4824b2f231abc322978f8d2218c2bb2c04d0d8a1b1cbb2578d8fda1f6c1fe578b8e5e1e34110576587025d92bc4c2b12a571b0ca954f63882e3d8abc3cadb06322bc2bc2c5430ed2051a8b9c19122e55e0636182ff1b753626069847d23b6018a53cc2d30bab1b0c3638a790baa143c28a8c188bab29e436197810ba929e636286c314f217542888d8903c62cf253cc6c50d861b1c287851514f15e0e72384eb1c9d5bd66eb8e671b7e5bd416957818a2230f2bbfd19508f55df69c1937f04c91f463e894652ef700441e55779959a5714581577781e6045abbac3170632242aaebc4a52bad4eae4d4859e936f19149d549a580f601e492f499f933e144428d89b6933f267c28a89a4aee711cc2d0576f89361444261574f8a6e4812b9ec3b52c0d57b603c8fd72c320ce435e9457276549ce03a807924e5575613a9154a4df18fc937540580f601e4a025271a4e218caae5c07900ee0d24ae455818eda1f7c20053b3816a02cc03d80792765545e1638fd6a88309341418313032e030a0abc5bd006208b4167888724c20c4c233815708254fd603c807b24c12aae9c194170c6128763628a1c95472a8c60c4aa781d6062c0904aa38732302254bc0d301a238ea548ce090d3637f2103c1bb042a081a53ccd4f03c62c92539cad7186e07845ab4a6fabda57545dd4a1d84ae07ca506ca1d0d8a1b1c5068ab8943b1b1436395ca900f1f344034a0d83c62e6a169c13b05a528160f08b508bab1b143638d41163a078c608442582aa55c2169c6c305a62a243618a3b0d8e29f425f86c5154628340f1973d0a1a041c37e8a051536175455585d9106a1fa41908f59143a4bd40bb8a6f00fa11cc2124a1d8d8628ec18c8a51116e1ab43588a1c8bab1b0c083850d2e7a1b1c53e84bf1476281454d86c5154628340f188b70d5a1ac43098aa70b621754416831914a22a4450ed74f0a021acc36183d92ec20bfc9fa81b1045e030a502c6c314761b145518a0d03c61b0c3628aa31476176418e8321106a299451187e9036a4aec97a976f00fa109453742d38a1a1b0c36382d3145a52c45179517146512ee181854685a7143435686c70d625dcc1698a0514e6078caca958114f10b4ebb982d3097612fca208a8b063255a452242d38a3612ec25f97732eea5ddc54e8a1d05a62a5abbbc4bb097e5102bbac50d2a2d5dce28686c50d8e2a1453b851b152a545e37e86ad0d6214041f585a6a8831b2c16a95169523203436194412862050454895b52ad22ababb8d20111dd5dbe37e846d0b4d229e1e2850085a716c436686ed114e218c169882f0ba95db60dd976b84da0812bb4c591092d5d9e3e687c4aecb10bc1e15763819a23bc20c8998aec30f9c722575f983e0c7466f575d81a64722badc1c713e15d3e35686b1032214126a1cd430a4229e2ba5c51b0a3e2a5ab9ec1070dfa4a8254cc51b0a3e2a62b8ac6ad0d62015c02d8506adfb147c54256f78b621b3490856f589ca13847344a8195025bd454e56ef8dca0beaaabc3dd2aad5b6631f96d78b8618c2b65c08704cd59a61fc92bea53f1b1c94f508786a204b250eca330cde170cb658631064228741169668a0db41b484356cf93124c4ab65c6dd0cde18fc3898a1d2d960c6c52456cb86720c7c52e567f8cde0512b38ca332cd30c64524563dae9e00d24ddc40913755626256972e9a4715bc2b485631a45400e55c829f173d3ffeac4900308a23ffaac4c44d08b64032abfc597034d546e068826b0149543e1ad826f23b953ee0e292cca58f1b1c96354ed8ae6513aa64c6cf0ae2436a402c6d3100a1c2a78ac56d1e29501e1bb83fd280e0e7a5a5cb6f1696078c5595489a7461594295948780a2134aa3ed5890625515e2e19670a3d71e043c187230f4647aaa2ac56d09b1514e32786d121bd510e33292be868701e41458342a8831bf40b8543f8d6e5bda9eac45b27a91a4e1b38692a86b031c032542782fe035c3a854258ae64294406967f0e0d508667294ed1ae94ffe5a18adf03ca2b1a9b9c1df03c231124eec9dd0d15466601e9198a69700f403147a5834e1dd43d2532f827a04d47a94f49827a04d47a446f9827a1be2978c21105ca4462945c03900fd495e0778120a4a743249664f198aca3c62927c0ef028d07560ea8232a49b1fd423c5221839a48362ff8210a3a7075487351b9a7fe1c028ccc21900c1462e1bc84530799461601c8062a2f3) (q (ReplayFast.packedGroup 6 0x64473f80d71d2e42f433f844d014a20248b691670b2e02fc05e858d07a24db438185e50cfa3a62439d5a110e546068b383d090e71a4c74988731cfe216e22680d710b521ce3498e93089a0184741818f032639f474b8e8b01a613ac43946938d263a2c0c98199032e3f6473f8e7b0ea63a5c06783f107d63a34747803f298a5202349c0611d0605e405e8279230239ec0ca81911cfa3a5c73f806f019e47043498e87297e5ee43b79266af7305e4415972988b25b8e1f58e8ea97f0d548e84693a382460473d81911cfe033c74b80611d0605e410b835b0d26499e0d485950ee30fd474a4693a30239ec0c88e7f019e065473e806f1d2e0184741827902f21dc43b7877f1056607422c8e990d263a3a8c0d18123830fd4bf1518182f246040918e9709c213acc0c8e94a3030184741827902f202fc05e875d219e1eec8989267042a085c7408e871d12470434d91d12182092c1aa8e7f1d0a0cbc0678071037e4fc438191810bca42ec74c526780c23a0c0bc80bd28b252cc8fc80d11d023a147439095849647027ecc193033239fc09a8e7a92b718ac74846938136028c0308e8302f2115474883e92f72065473e862b1d0a06fc7ec4441832606640cb8e7f301a39ea030d7c700c10ba6302821080c31a4c74c8e7b05d205e4a398441019e018474a895b212a4836867873500d11a4e90692670d263a5a933ce7b026a0184a5f8e948d270714740803d039a3a1403881cf05d205e40558e7f031e064c73e83151d163a24182827524ce1a4c74980d3089e4752933ce851d023a1c12f82371565452e22c9816888339fc0c98e8b1d2e063c73e80bd24ce084490685e51d32452c22e827d0eba601c3dd881d01a21102933ce7f03263a2c0c78e7d05d2073c0e697291d09018617480cf026a5b8c74c920d038a07347408e85007a018439787370eae1e9cc0192671d15600e0bc819730061d4c09056e3826a606cb71803d301e3a02b71c13505d2033c0bc96e300c200249c056e3a8e60ba40bc80cf240e453c73e827d032e3a2a4adce9509c23a5a174d7c9017a0ba4a3981351d3239fcc12818f038a4ddc3a98e972dc6179474788cf09d61164301c75f0fae0f42174c179017a0ba49bb93831d02609474282192fce3a6403882771d0e39ec744982905be47444ad8e931cfe5fbc069818f0ea64552174c5e50bfe18143018e991d1e116cc118e7b032239fc06792b91d1a02dc0588d9d041e5f9c174812726563a02c11c5ff1d321814747845b30463a5ac14ce8904323a1c1b3836112b639fac11ce8f09d617940bc9822a41b02f49065827a1a2048aa5fc179038a3a0401e9825297e3a2c0c98199032e39fc73d87531d2e033c270806122720482a5fc1c5304a073474281cf064652fc73f818f1cfa5ca618a9728a97f073474281c5304a3a0401e80cf00c21cdc3d39267a97e499ac12ce810432499e9338e86b047048cc10c75f0fae605ac09c4df1252163440487d2a8e751ccbf1ce95269204f40c88e7ea8e75f8ca398e7eafc704d473d8e892fc6607409a8e7b07da3a3c067817903323a2c13e81951cfa01bc8b6916730265f461f997d10799604e2f6981ea8e7607405e8191031e064c73d8e7d1d2e3a2cc098e891d0651cc43984eb303f0fb4747581d88ba3a5ac0dc45b08a23a3c1f48e92888311047435813826a39fc7448119269202f4c09947381a2034c74394731d2560661f48e8eb02f13ac1e8581383263a2c13e8e970e0a11740c78e7d00de05e405287510f721efcc0986610bca4e0cc0ac3311d09604e05e867f21823a1c34083f51d25256e0678e8b017e3674c078e8104323a1c74492671d3209f4c098e8f0c0a4e0c4ad8e8509ba01c474b845d22b1499e05585ff25024e0c933581382f209f422d95a128ca45640389811801a3a141e985e52705603e06780bd038a500c9bb8e8f0bca17fc74c845b25724cb4746580da39639f2c05d1991d01602612582bab00f03bc037817922a9601606991d4b00717fc26e80332b46600623483e0afff5f1474557fd84de09f47438e9901ca118c8f757fba6fe5f9c74057f981c2483abfbc44b06ee0ff2a22c009001651129fcc20b0eb64fe28efc68123bd5fd61ad882b0ede0b8c8bb8e7aafe705f4bf957f1afe239eab8bc0fd2e2d5fce73d817f2fe30bac7455137a26e0192bf7c44f1d2d42f622790bcafdb0fac74957eb82fe09bc41557e980e209d48b64209a26e08228fbc26d04e63a1c8fb8e84afcf0854bf2ce892fc70b8c741532b870a4caabf0c0591b3a46640308e81006e071401f8035070a3a32befc2e31cf54886134826b04da09c47428e8324423a62beece8704320364138868127060a9411b8e84af675ecc23e57db807a5f3abecc3611d115f5e8608e88afab064ca4e57d386ce3a22be8c3751d195f3e0698064af9b3a449bcc62b1d09210ebe08e8301b21f643f5884322ce207422d847d2f6617949c193771d0a0a349bc8e8b2f970624be4ce7b2f8f0b8c74457b388b6212c1e897b30aee3a5a3cac27704421e5432e57c585be3a22be1c07100e63a14748845f26715f0606c827b2f7f085c9ea57bd903a1972bddc2e11d115ee673d934922755ede6ce8700af67001c00682710d02036422687510f7e197432f85e50bda3a0cbd98e96af6b4e0c74257b381b209c43828e8b051a) (ReplayFast.packedGroup 6 0x3f407f86090ea21f7c303876901d2367474b874d1d22150c0a583051d0a18a4360840106f23a3c27f98008e9b39f4315874d1d0918266ce8e9708b211547478e913002189cbd5460786a60ffc07d8e7d030a01bc05180a50b1f3a5c22784592fda3a3a1ffc0230052018406280d30186118c749435381f639f40c297c71d06028c07480230052018474c8353018a034c0618e9308c23a3c74b85ed0e0a0ffc422866287ff034c7498e9708be5e1474843539d3203ec73e81852f8e3a0c03780a306a66074052916d1012459c1ff84dd0b1e4db4747458f89ba03ec73e8185004600a403084f91d2e3a54382858f1f8215042a18e931d22122c28443ff81f639f403780a3030a5f1c741981d0ea21f7c3a7881d1d2e0ffc2f68e8f20ae0fac74883e71d26150ca4a8e8c87ff1c14051866286a71b9407f80fd1b3a170c36040a38c0e3a643048e8f06a6028c0748d9d059624742f283ff01fe39ec74b9821119d24761a982690edb00bc108460784fa181c745460986a65ffc16583530062367413e82751d323a1430586292a0a6002303d7c506a50ffe303860886a73a5c74182731d0a09ec74c862b1d2209e4745891d061239f4180826d1d0e00a41a9802326be39fc8fb8e93014603a42a1814b0ece1db439987df08020ffc0038379269e3a3c1f292671d292476741826d1d0e0184014826906a609e4745802326be39fc06191f71d2609cc742827b1d32028c04c8031005e36748738629055e4c5416595052c1219bc74b80ff300239ec48e8e8e86a7008c74191f71d2609cc742826d1d0e09e4745827b1d32026413480e900c2367474b980d2b0226741a982cb1cfe0d541b086290b2e5c6417791711cf5560613d8e9908ce3a442348e8f06f23a5c1398e8504f23a2c05180e906020c2473e85432b02052ac06c27b0cea3a628fbc27b1d32018423191f6ac131c3cb04580baf764d22c03c18d30070b8474557fb8b26113c06987f5103e11e420a85090a824cdc2c4535b8b26113c06983e71d1a472499b872f0e72205c3fa858922c2150420a8508a66f062c0c68e7b22535eec74544f380c204b213bc05b0b26113c0698d9d10561fac8b0935b082a01ec1c384650a121504afc84dd07c209dc2fb801b096a5c9213bc59301a60184afc84e103a304b473d41cfa7f2367474b81cf03a213cc74a85931d320734742827700e2114406983e71d1a5e3499b84ad223213fc73d9349031644a2bc6c45108da3a447ef935b06ee5e329fcc03307c2415c7488e9708924fe2bf3c18121794fe61f683e71d2a3a349a7859306ee5e348b045c78592577c2e347b784f613ac2f693f888af114422d84571d263a3c748807b10bd0cbe3818e7f02fa03140538e87051e018409a80e71d120b7c74597fd06b60cbc3db85ff0e664ddcc0551b3826a05f400191b2af6b062406981352fce5fec39787330f9a1d5cbcf811f09ba002400897e31d325e6c747844d10965fa42f297b4aff7034c03157e78312034c0008007000600f408f8e810ebe1d649bf87d70bca212c747860b1d325f8e228827d22d95f4674597cd831a3a5abdcce8500e23a2c39993691d2d068e39787cd07d60fc41fa8e8f1d1a3a541ba81a3050a3a6422d85ed0799068e95a8e8b0d361cd43ba91d121820d5473f813d02fe068a84ac27f212951ce10b86f2a8cb5f5c73f535b81a611b47488fdf089611e28c1c28523054ab61ba845b0bca0f343eb8739007e499c73f92ad1d06483410b8e86a55b00fc1ba845b0bca0f343eb87390a1a4ab474380d100c60b8c9a452ad807e499c73f80611b3a0a04a615267819e497609e80628b4709642d181b6a41b193434d8e8921824d6c13f96d8a38347040c681811d1639fcbec828300c23674a4e51c181a6116c13b8071014a20ac3a890cf0e5e1f5c8e0920d0bda3a0c9bf8e81007a0194bfd8e7b09d65dec467520d80e209dc22d91c101a61d3c89887510fae1c84c0b8e7b2ff645ec74151c181a61d443eb80610bca1c84c0b83d11cf6137409682cb01fe5f9c99394d11d013f6613b822090e74e0c7414693a8ca0f2a0c7d13127e101863498e932fde01820bcd1c91d1901860c78e7f0d263a4c069806100de00040048e7d032a065c73d8e8b026a53149564061831e39fc3498e9301a621cc74780611d06470474c83e71d1a05e413c82731d163a147ec862b1d2e47247ef859724b905e64398e8f07ce3a343498e9301a605e48b6873323920fb4bf151c18d263a4c06988731d1e0184741817928e609ec8b6873304034724a5f418f8d263a4c069820100c23a0c0bc8191031e064c73d8e7d0ea63a2c03782790e8e455410b8e8928e63a1c8dd8e9888835e3423c4201a3820184741827904023a2c7ec920d088147064398e8f2382499ca5fc3e71d19499ebf1817923921cbc3ab882b00de002473e811f032a39ea8e0c873303d454e03880732f9921ce3498e9300c23a0c0bc80bf017a11344398e7b033206540c88e8b1cfa3a5c73f827900de165c06b916d014a20ac8b387b90fd642f423c867f2382137c74a91531d325f442f2867d0e060fcc7468fdf0c5660528a9c6931d26018474188731cf6064473f80d7089a065473e806f02f20664745827922da1ccc8b394730bda454c03151c180c23a0c4398e7b03323a2c13c8179032a39f403786931d26))))) (q (q (q (ReplayFast.packedGroup 6 0x18c02c80a3006e00fc746973707ce3a442298e8ea19b0d6c39a877522ed231681d97f31d0e034405197c51d160d6c4628e8905c60b9416d8e7b2fc246cc9c048c59d163a1403b8e7d2b920c14462503b826a5f227e0c0e11cfe03944e4ce93133b3a24480c2e305be39ecbda8e8a90e71434c05485584da1ccc3c1875a8ee31ce482b84dd2ff63a5a197c45b04e203441978e8500e21dc4bdf8e828ee33a5416f8e8b05c639ec9a484e503121f42197c27101a20cbc9c188548edb16f42f146099d0a05fcbf4432fa7aa21ca11cc12d09ea13ecb8741a38eda1dc42f2823903463a1c231868f1d1218241978e83042e09b473f80d1027a0824034476d8472068c74384630d1e18240568e7f0cfa1c0c1fa8e9507d60fc47478e8d1d2e5ca40c0859530250cbe05685ff0cfa0b8c1978e7a8473118c030876d04721dc23efc4dd09d6074211cc1a31d0e1f7c13686091cfe03442318061027a01a439b87a707e23a3401f823912023a2c44680c3133a01dc0bd8e7c933b118c03080c32f8605e48a74901827a4aba11cc29105163a2c742823924311f7e23180610fbd215610b8e828c13118c03080e30c121f7e10b876d9d061d7614785ff27c1182607180d108c61d743ef8e850e5e1e343b68e83051e18223efc065007e1ede1f88e8c8edb45248fc475d81c6118c030807905160d0c907805b1cf63a3c1fa8e9526921394034920111de256a304c06100b217fc48093771d0a4c4474041a38c1217fc0d14609850a0394231806127c2068e7418e89237639fc1fa8e9507e23a34067813d007e068c03146078d360baca868e8b06aa47122fac0a300c249a21ffd7d31cfd0c560c0936a83f703948c1417980f63a4422996e282971dcc3999266814705e4747875d01463a5a080c1fb27e1028e1ff8e830bea0a340a58e7b031605e474784eb062a39f40818101014603a46ce860722ea01c40398e851d2218b417686c08c0f00bc30345f587fe3a0c01785f501a23a1c14086078eda179410845f59d1617d40bc8e8f01d2052c73d818b09d60c5473e8101014645d48a98e9905ea22cc3708705139117d60bc8e8f01d2052c73d88cf0ebe1f5c3ac83ff1d06062c27580a30bea45d4bf498108beb0c5473e81031b3a0344743828125e217943b643ff8bea3a1c0bc8e8f07fe3a642f68607029639ec0c584eb014603a43b6944522e9181e0bc8e8f029639ec074827f1d0a181c46743ff8bea3a1c0a58e7b031605e474784eb014603a414283ff22a645d22fac0d1029639ec0c581791d1e13ac051821709fe17b474c9153029639ec051818b02f23a3c27580e922e913fe969903b07a50c5618a85f51d32052c73d818300de05e474780a301d2008c0148061050a0ffc27f80c301c2039473f8e93026a11348aa44ff8bea3a640a58e7b030601bc0bc8e8f0146112423387511d223a5c3eb837909d60f2a18ace87062a182474181791d1e052c73d8023005201843db8e8701a2052c73d818300de05e427f8e8e8f6f112422680c3268a215473f431581a217d474c81791d1e0a441458e8b1d0a1d7418a45f58f6e3a1c06885f48f6f1f7c0bc8e8f0c123a0c0a58e7b04fe3a140df87b71d2d24768f08e908beb05e42fa8e8e8fbf05e4747845b0c123a0c2f6814b1cf6060c03780a30eda1d3c3a891310fae4994105476d82f23a3c0a58e7b01d2008c0148061018a034c0618e9308be3a5c9618e908c1300bc304876d01a2524c743476d8fbe1db4143828d1d0a0c54745476d8c121db23efc1791d1e1d7622c8e968c135f140a581412e9a182406980d11d263a1c14091d105960bd41b380cf1cfd18262ff81791d1e3a642fac45b029639ec0c1806f09ff028c07495a122e90c560a58e7b00de060c07480a3228d08062308e9282f3052c73d80a301d205e4224846508c23a5c7488e93031601cc069917509c20fb474a417982961824867873502f23a0c18a8e870bea03441004315805e018418a828109fd05e630490cf0e6a1d7489880a30eb605e4743809b062905e60a583ed07ce4d240bc474d8e9a01923adc21728e61d3600282028c13052c73d86090c17062c74b4609829639ec074811f0beb0fb49a44315829639ec05180e9006217d4140828304fe3a0c7458e85031201c418a874d22d9181e3ad93f08beb052c73d80a301d2008c0148061018603140708e7f026a05f42f3c11f22aa433c00085e689ff115c74c860b04210c563ac8783024a48f49f8414b82960c5474c828f1d0613fc1458e85050a3a1c10b91f889ff052c18a8e99051e3a0c07d8e7d05223a2c1458e85060a06fc0518606862b17d407d8e7d00de03fc07e80a31b3a182474384ff062a1f7c8668e8e8fbf116c3a480d3019e3a4c9068e7e862b13fc3c0814b0c123a1c1408e8301f639f41418e8b04fe3a1418281bf01fa0c542fa806f014660743a487df1d1e17b4a07805f14991f7e2fa80fb1cfa01bc05184ff303a1d243a6c0d32fd913fe07d8e7d0296182474382831d1609fc742830505023a0c0df80a309fd1826bf2821701a23a5c22e85f501f639f403780a30c123a3c2f687468c1317d407d8e7d00de028c8ea803f297d17d607d8e7d030e3a5a1a9d2b51d11052e894835301fe03f46ce85f50295181e3c084ff8efe088a0a5c35307fe03ec73e806f01460614be38e830062) (ReplayFast.packedGroup 6 0x40630281cf0c0a018423493e081433a1c0bc821d1d26028474182810c0a217a050c21d1d263a1c0bc805b00c20d4c050845108963a64748828500f6030a050c0a104ee3a141398071043a3a4c0698e8704020402050c2771d0a06fc7448e8704020284be8828306c2460c15e82b71d3219fc11a879486a709dc74281bf04e63a2410e8e9301a63a1c0bc8201018211242348e971d320d4cc03818b1cf50d4e03887510e9e1efc3c9865d1fb219fc11a82ba84ef09dc74482151d02087474980d31d0e05e402d806122ae19841e9846508d219fc1b383611d2e3a4474c8e7f1d1601cc13d817f217909de10e8e9301a63a1c0bc805b04020184744835322ae09dc224846508d23a0474b8e911d3206ec039941104f644c430391c286a73a2410e8e9301a63a1c0bc805b04020184742807104e6458c3c191310b460d4c06184490e9e3a5c303d80727ee39ea1a9c07b06a6235a2d1ce8500e2034c14282831d323a2cbe897e286a717dc2fe863684ef08747498e8702f2016c03091570cc2529c232867f1d1a3a4401f8f62843b3a1c1f5817984023a3c0bc81a31d3208741f88e8d06ea0fc4746803f07ea3a5422d83cd0fae1ce48b8421d82f21a6c10e905b1d05087674781790d360fc4746837503463a6422d8201079a08748b3835304ee0af47458e7f04fe033c304427782f21a6c0308d9d042a0ae42d18e80843b116c8b2888b037e3a0484a8e8482f305e4747820100c23a4c069844d0c0e3a448f091670fde0874742807922ae47bc7418277108e19fc348847b1d324d3c13d871b294e0854740427780ae39ec13b916f04f221c213bc17d031209da10ece8f04023a4c3038e9123c21f54898821d27e23a0a10ec21d0c0e05e403094170eba18da303ce8f1d261134069817900c201ec8f78e830c0e1f7c4238e85057a460c1418e991d165f443db484780c251b48ab47df82f2018403d91ef1d063a3c10087df1d324de422680d31d120d8474597d12fd21e0c9f847df889a034c13d871b042a3a04744836706c239fc745817f0cc23a143dbd7e90f0645ea330c27f3011181e0bc806100f647bc7418e931d1e1a4474c827b0e3608547408607056248fc87546078d223a64749827b0e36085474087df07a709fca1641799d1e080406081790dfe0f4c303918323a20af474c8e930cfe1984bce8e828cc308d4224827b0e360854740824b1d0a06fc3ca460787a6112410086071d065f4c73f80cf0f6e3a4c4238e9908ce198474b8e9122ce01cc9b48871afb23a2a423c27b0e360854740824b0fbf45d474247b7afa639fc06784490176028c03081a308be47dc74c8e971d220604039916d22ce4dbc43884dd03a11c6e06993d48cc3068c233891d1d25181e1e982b10402112406086071d265194067903b25721eda303c0c12fae0ffe4ce8e7e87a70804060928105763a6434d8e930cfe5cec1e98e831d120d9c4808e7e87a7112413d8e8906ce0d8473f8e8b1d2e21dc38287f3103a19820bcc0c11b3a0f4c9fe80c12f6e1a5ca4f824f04b23a1474082151d063a2486083611cfe05e474543d384023a3c6ce83d31d260ffc94084671d2247843eb87392f9e00f493d8e8087ff1124747820107a63a4c069871b1342367474c940f1d063a5c8e091b91d090f4e10084490182068c34d845f1d320aec74b8e91046a0f4c74187df1d0242544238e8487a70de48e8915907a61f4c86787b9118a181c73d979f07fd181e462860705d609f474547df86f2222a13bd14f1d1508061008e830fbe460c74c85ed04ee3a3a8ddc593250e5f3a13bc2011d061f7c8c18e9904f6018402d83eb1d2646ec8ab8e851d2e01c413b51838d225b223efc2011d0601843ef86910d360ab474c8e9304f617b4747805b07da0f9c74a8e8d007e46ec8ab80c3230601ecbc683650b3239fa8ddc4651d2e3a4403982768fbf080474187df25020aec74c828304fe17b474783e71d1a00fc8c1c3eb07da3a4c74a80d308a25ee48b8d26707fd1f7e1008e830bca45c474987df1d1e460c742807104e646ce74b827787ce3a341f68e95266e09da8c1c3e700b6028c030824b22ae01541ea83d927f2432a3efc2011d0645c474980d3046a028c03085ed089a3a6474b91831d0a18ac1258e911d02085401e80650e5e1f343ef88eea3073a5c069807104e606fcbec8e8b031a45fa3bec215037600f4be781e90efa1cda8b8c1a31d3217b4b7142018bca0a049bf938304023a4c34d91d105760994324861f07ea443a100c5e527063a1403091711d320a049f082011d1e45d68e08e96a2e34a0431f977ca2b33a2427597de84030a0442f8200840f081c89bc03d226d454e88c8210a29f0d9473f44f3814613ca8a3c44d246517d67478e8304da034c22497c11d32119c7488e9700e617d43a6c74f105644c4397874c8beb062c73d85f511de1f543eb91310e721d32866ce9908ce3a4474b807301a611240e281cd1d023a1413588c50e9e1e4c98848c583160634bf8485f90be11a40e7c1cf05d1217e7e0806127c11d4e069828d050e0a3c7458e851d32062403897e282f33a244628e87050209d4038903b2fe6033c03082e3120239ec749817922b257543a9807710be568a0bcc0e500c211240bc91ee918b09d410e807120765fcc0678293118a08647448e8105c65fd40e28e7b219a)) (q (ReplayFast.packedGroup 6 0x4d473f8003014203146ce9149001620ac0c1820323f239f40dc8e852606057c12987008017002c101409d8006050c73d809d0c16000c08f80a0813b050c73d80a1018a027489d411f818a4732001c1431cf602840628217042a3a1c74080e11cfe04d40be80028013050c73d8e8b0312028406280a90146068c741820500e201cc0048e851d22073410e8e8d13e23a040e88e93268a039473f8e87026a047a0e8c0a300e23a140e680731d22028405489f11d02002400081431cf6062406281d11d0e047c9a482390e5e1d5c1f28e8f119e3a5a11cc219044702840628064823f047c89c9198843b08140048001028639ec0c480a1018a087474380e11cfe04d49c08062843b08140378e7d00e63a440388e850012050c73d80a1043a4d1473f835b2335087610e87cd039a0284056938305d2088a10ec0a1015e36743f593831d1217fc2fc86e505b63a6436091ab0aa61054b974205828639ec0c480a1018a02b4415916d0e5e1dbc8b3821d03a208147438e8d039e0864740940326ee088e74785e5228d08760a18e7b03120284749934501ca39fc743835b22ed08160a18e7b0312028406280a9014e028c6ce81d11d0e3a2416d82e5040a3a0401e821923a908160e2932a83a3028407083fe8347050c73d8e8b0312028406281a328b2473c10b8e811d0e000e0e8882b22aa1cbc001806283a302840a18e7b018a01c40048e85023e529c8678e8d03531cd48e441a3828639ec74581890142031409a8e7f01c23a1c10b874d0002002c94a947282f314d417f41438142031427984dd02f2038473f81a90f9a08140a1813d20763a2474a8e8305c213e47458e8f02fe09e4a674143af8e3a0c10281a9014205e40708e7f018a050c10a8e811d120b84745817f04f220ac0388e8526b2068c1aa81d0840b02840bc80e52fde3a4a0d1d7c71d06050c74482151d0202840bc80e11cfe039474980c5015a0184a53824b1d1a0ae48e4867f0d221ce474c87f508ae068ca568e9482875f1c74181a9229202840bc80e11cfe039474980c50286223c8fc87331d0a5eec745817f04f25f8c4158e990896256a100c5970b190746be38e8303521ecc050817901c239fc18083331d1605fc4fb41a9814205e40d48fc11d0506a63f5872f014205e40708e7f01ca3a4c27984dd018a050c10a8e811d12068c74a813d23923a34a538e8507ce09cc747844d0e960b84be841a3814205e40708e7f01ca3a4c05180611b3a1bdc11c8e970bba21dc33f85c30c3d050e050817901c239fc0728e9309e6137406281a31d2a13e47478e97089a06040a182792251068e09e806882f313cc0bc8e8f1d2e13e474a8e872f8e3a0c10b80a1018a21543b987ef03463a4c227859308f211f41f3934f0d023a347488e99039e17f43b841a389e605e47478e9709f23a5474380a1018a038c73f813d030216540d48e8906b6600a0bcce872f8e3a0c136821709e613740d1872f0f9a45240e88179040a004c1e741d189e613740d1872f0f9a3a1cbe38e8304da085c8a48e93089a0f2c009820283473a1cbe38e8309e6137474b826d042e028422c8143030239fc9a297cf0eb6001c94e87888287028406284ff02f23a4c92880012f9d040628a851b199902860e8810109e6074405081018c1639ea050c2011d1613740d18e930b1e050c74781011d06028406884f91d2a3a5c439859326b6215474887ef08f20f9c9a74201af9a07460d18e930b1e02840808e8304da085c06881d11d1a00fc0e791d50e5e002c8a4820283a3050c1f38e8e839f00fcbe741a382865b8a08ec0a300c2137408e81d082f317b40d1414382863a4c0bc81a383463a620bcc0a102023a0c136821701a24f520a1c3c501420404741826d042e034403097c10bea113474c81431d0a01e414580c300ae39ec30588830e99050e0808e830142085c136844d2f823a641e285f5037e05e47458291039e182c73d929100ee01ec73e8e9106f221543c887dd0446050c20041cf82023a0c0df8071089a0284136821701a2073a0bcc1011d0606fc038844d014209b410b80d102f2073e94b916c82f3113405081011d0609b410b80a300c2062473d82030f1245243979473000e04b426e929c820304041478e990142080474982871d0a01c41468e8b04d202cc06881f51d02073c22880d102f2071402c80a3006e00fc01a8e8d074e07da0e7c0a1020209a41438e8504023a4c03891b31d1e073c7468e8902020a3c74c82011d2611441ba82e31cf61d4c8b395a107950806080828f1d3202841008e8907d60fd41f88e8f1d2a3a34956832e84030a1c7428071051a3a2c1478e9904d203441f583f11d1e3a3422d803f2f9a47520fac03d04320194397878d2621073e10c8e81038a4cb20bcd7cb23a9040602c80a101a201840808e9322b63a4403981cf1d1e05e422983790432068c7408e891d324ddc16f82e304e217947458e7b031245a20e7c1012fd905e674b845300e6040474980a101a2068c74c8271118a1c848ea85e5007a4ddc740410181420404747844d02f217942ff8e9904e21a040e781f504323a04421865c83eb0344be78037000e00fc01e884b1d1a3a043ea85e1038a1e9c0fa82350549073e340844d01a21cbc39c87cd0fea5eca0bcc0a1052601849bb8e81007a0864be787370f4e5f7410890cd27c1) (q (ReplayFast.packedGroup 6 0x146c637427584f209d4809517798420c646464d839a62360a85bc17b216d3a3e0718e8ea0070634801490182f624020a5c03f029545d63699598a2e31b1caeb516580e2546a76bc6391dad45663239316801f06140075155882e5fda8a7c44d24d944ee126961c89ef08d427b513980ea47c2898c0c723093f2e1588fca92bb00e4a1a494b88be2572099c133129524a626f8928910318e44404019805a00626b8c6e91ae144a63229732a2171b7c33650dd8c72510a74ec06d1d39435e252948882b306540ac402185965c6200cc0190041433631c97449ae31b2c6b850c58ace4ef285ec04f221542de06481a4a12b060c92b409d84ae0272843c455082e165ca4a96ab22c1416e2b385aca07708ec945501983121d3a801c27d23893f6635b94c69f83063438293a08a73159429c85a69f670e6428d96ce9f3b166c2a2846d07f25e921aec35d21ad3e36a8186f09f17126c9754f67852611b43454f638e521d4a7abc5b12d02547c3044f218aea50ca38cc645253d16e62d885b90e313c7e8c794749e1315cca194d818c9e36023aac49b0d9e146c377901910c6218443587f9100220a4bb790d509de27442cd804702fa04bc08780d70eaa488a77bc6811f6d3b3637b8fb09d33068428e859c9d2f1b4474ac64f136a5442749d3c10dd51a1e38490dd0d0d1b8e1ee86e3094a1402418c56910613a462b292fa9d1f118c0504e8d8732558ca8f85d0891b159c2464e8b839617749664e899f6e04d47ab4e87842606ec12180cb008647aa742c6e30a0d3a0e0c0817f10e93a06b6f840f2e4e030a3cac29b0f2939fe37082f3210e0bda73ec48f0a7d39ee69d851f1515367631a862f051619f26c0d3bb0d0535f632782869acb15ac2694d5f80e245fa6a1c0e1036d34fe32794df1d9a17ca699c23103ad32de29c92a8977b15a42d64b9585ea0bdc146915296733e7c09a8f3a95e716c430446d995e61b64428851d142a229e18e8a1090a3143488746d995e62ce4286861b0c2a2e6c55c8b9d0b621b645d188a70c9a43dc19188510d1616645a8879d106e1f0418c835f16ce0ce45bc48a78b621a14428c84f105e1e745a846d98b621b4432789b50d0a5664a888851172a15cc41e86d9172e51dc25688a68edb18ec3b64b3996722ef45794b7386322dca5dec51d17792f362569324977b14344fe829f221e285259cc50d0cfe400c5bc910f15e716447ac442188ea032c2104a9b889a11ea544c5af0d3e4ec43184a7d8a2a51d253ac1f303ee19148de49f7a43a497a4e4c31915e5269e18c8aee933b32dc6274969822a133cb06495baf52104a48ec17d03491a363468700920304e44b4434186824a3a33cc6dd0cf21c4246bc07d04763ac2467c6670289201e22c859509be0f2c403852281371f3c39883cb0136018a462c50907ee223e22f84128297052c46c488b81da0442441c455268521cebe7844d134d21c60b9804902e1217e027804b02e9215632292c6908f18d4132846727f5210e6988d928fbf18f4a1e47b7806608cc14594a0823f172c08f47b38f66086410a8f9c8f673e3410b8f8a8f2b193ca5c94d28ee31b4cacc96ad25c621fc0978ef68ebb18fc11682648ea711cc341474d905e1eac9eb85d28e4330b456a8b5529a630ba38dc6670e2519ae332889e8cc319ac9354609873217422d1c6090b461b3c36491ff0e260d2419f8c89062e3372304c6cb0c11168e36585a30c1335f43658c350d9a36043678d5f1672198438d8d3f2746041c30494f91afd18262dd86088e371b2c28f8a928cc31b2c59c86cd1b021b3c6af869f0de2218c41787f90f3a35fc2dd86091a7e182c0868a928c171a842614609abc254f2303c64b04cd17d619f928e8b471b3433793d32ad233bc18b8c988b1f2f345de8473172113cea4884f30a3e1484699458dae96350a279d49109e6359227fc487218913cea48851d1a71115e7a881311e0d0f4e1e98a9b14fa143c54443ff9e1204dc09d8ece87a70f4cb438a7487a7146ca6b435394560c64520432fae0218c2174cf6702623c82172c27123b90a9636186db221e565c17a836b282e5c2c82c42878b623c7a13bd32f1f65094e32485e284731284ae7422387f2193498f421d81de4912102c5112ac5074631f96d904c219349d241a386362f6a0a1c63f045a18d208fc4092509047632596f88147113c0c6882a81430a449ae409d81ba012c85b809480c3035c949400b8cfa119c31a4009880a001631e92be8007000c0048e828007050c73d80051cfe04d405080c5013a3a0401e800304f23a2c1398e850016028c03092071cfa0c24a099120813b000c13c8e8b04da3a1c1398e850142002c0a18e7b000a39fc09a80c526b20c2473e80692272472a005c00300123a0c136827b04f209cc10a8e871d323a2c7428e811d120d84348824b057100260028e7f0006028405380612f8a3a2c13797fd13923a1a002c0a101c23a1c91080038b1e000c74197c50011000e00180051d0206ec94a80051d0200f40018222800b000c0a18e7b014202a4051809d026a39fc9a2800b0e5e073c74680050f121e0c3eb811d00e201cc742975b1d21047605081431cf604d473f9345039e3a349a480c522da04741f28e8f23e65f3a002c0030142050c73d809d026a39fc9a2800b0e5e080c00297ce801700240a18e7b013a) (ReplayFast.packedGroup 6 0x2a402b8017004a19040fb86971246025432187011b6a378cb838dca8d2f05e402c82b10c8a4b9c979869711761ecc380864d064622c416994b6916f05e445b848f1fc124b66ff870091770164496821504323bba45bc179017202a42b488b7057622ec44881b506de0ccc44b48bb8ad222dc45d8107004a005c0f880b901520aec0bc81b506de23744c783330a6e23de18c942a9177009400b81f1017202a415d8179004606d447b81171176237247bc17911ab14dc41848bb80b205e40da87b30152005c95d892d1162025490d88f6916f05e44c5805b00b2015c46a863f0e021acc35686af0d8a51ac17d832306c60d8419f87b30c3e22c445b90a9117522c602c8057116204d410b8dcc931f01643d980571e921be476a82131d95235600b8025258223524c5c9872d7602e40548059002e009415d81f12839261e02c80572f21260e2b4931892f31b1c2b2892a925b016477182171dc9237605c80a90576016402b8017004a22440f888dd11621eca46ec92d05362372499c92b0575204e29e910e838705e405480172576526c0e1469782f2199c97341c3a4ee02520bcc1c3232e05e2268c55f223d05e62688697285e070c05c80b7042e0854499952b298605e234bc697139e50bc05c80b700b2388479f8fcf293a086480e4697939e50bc05c80b70d2e1344409946b293a24cc10b82191e5d204e4e7942f00ae3b2c09d8137042a3b22268c025002e07dc26881c28d2f273c0e1802512f21a5c409497982f2273ca178059118f04f43d94697a59a134630d82fe82f305e405c946d23a21864902930f0ace5ada0bcc9cf285e05e405c80b70152016c02c8651036e06844bc85210a3a204ca3588c70f6651b434b91d10c3a0fdc4d584d10e0125e60bc89cf0ca2068405b80a9036e50bc02b8ed51e7e231c10a8f9692df3c9409b8faa9267273ca178059126604dc7f28215203924ce02c80571e62085479c48c78386008c9a088c705fd24568a4872f28e522ae22683ca910b1504209481380ae3b1a303c571118113b6049860687ff0ffc3fe4097812e018a0e1c1790386508a1ffc5b1272109de0c081a4838722140bc805b00ae008c00b81c30972045c1ff88ab0a6209dc49989c3021a3b3c78284eb1e1509de02b8017004612e408b83ff0a620c7402b84b900b224547ec90a310c61fe418b976f2856507c1639323127208e448b41c389da22140bc905302f2015ca2f881304ee14b429b81c2902702dc0548057036e14dc1ff815b00b20bc47ec89d92e220c8c40983012bc2563c1c983b512de14644dc89bc92df016c02b90751ea63e0c2fd84eb10ea50da49ec05b00b2015c7ec911c920f133cb76488580b2015c7ec89d92b9a2214b8848c7a16a0b02442d0c30a0714d429e82c082f3140c0bc80b90152016400b8025110a263c30d88c7057a07dca0e4885910a140c0bc80b90152016400b80250dd2231c15e861f283a07c44838319004e24f2442c503017202a400b80250c22231c15e81f702f20164a0e45038a06184c4c3450382f2016c02c8503110a25bc4bacfeb1f8e17b47f9496f8c32518c4634885802e0094686450380ae05e402c88850a0522762d896428a0719344838503262a429c4c9417982f2264c28189068b7316dc2dc4179913a25bc98b817912e925be38193470385227644e898b05fe19fc38180bb0172016c02b86150a7a261c33e93470da2193c4ba908f1eca13ac4b7489d8a1a4d1c44e897492df186c4c18e95118d22764c5889d266e263a44ec5690a1a18542d3889d130e11b4289896f0c36260c6be9453072615fc954897893174cbc4c553378a322272997c61d05fd4c5e38184dd03854c5630e898ea61f1594ba752fb84620c4a185c63f261e4c820eac6c106160752975c56d09b54b4e36396eb099642f2965d69d174a14445cc4a7388322122537ca6f14e54b0e03b94dca433589c90c8c2aa55f0c645b352ad846e3a8a94ec41d008a0dd48a39767073d180e30181228fa3062c275982722951a4e3e8800d0d25457e037915e9a1b18640fb4bcf979e0a64686529788b60f4294ac6e70a0e517435f905ca32b112c20c8479232a020a949c56509b545a685084d886630dd4198505d895e58f21e9c4f307a51ed627284e120b90cc622d9168830b061419883050f6a1d940a4528b8d824a1e25a84b300693bde77b8fa6a503192c27f527b8a22146c595526b88a21a0423e460388b6180a8ccc5bd23323672934c4cb218d3a3e38a85a91d1e169a305c7f90c1549960a18467110d497e02581f6892b125434e52579b0e35ac2ba8d96a48b06fc1398220a47f18fc2e5822b0c6148f6032895d0076000a919c22d242d488e28896b2a443453c96592a6a41301bc9045219987e15fc60f520fabba362a906c1e103c62d828efc45123bd481e6ab851d1b2547de0cc819106da44f28f9c16f02ee158cb9c50d1a1a242528f8c07104d645b28f7cb990db22e7a8f5c22d1145131e1cc84c70c11075e11581d6a3bb1024002467b869e19ea8e7c6d10ae61c2a8e6c4730d15472e28d90faa3935c0c01a85cb27b147161fc930ca3870ec43b651c188ce104a8dcc107274546ce10893830502097a8d5cad1182e214c60a51998ce64afa8c7c06f0a861154afc5185894a204a8bfc2bd04bd45ee3278752972b1af45ca4c6f98d2)))) (q (q (ReplayFast.packedGroup 6 0x11747e053c39916146452453c18732332a9decb5d06362f829ddd1a318614ee60d592f2a74b0c641908b6ea7472b041908ad8a743600438853919146498433a8412a6874e0c9a1538181fe0bd26a2c04b009e05da54cc0350b7e12ba53dca991a8a148453d53798016228a3d5c6ef10c61fe43d5936faa320b5a9afc31915cd03e607c96ec91ff23fc56e535d86422b0a9adc0bd01560aea4e4c9c915b94d0e9a18210a51702b40608496a4f749ec94550f5a6ea43d424b53598d8a16f42584d1d8a36144468e535197b60c945f7432fa7060cba9a7c19b28254d2618c8c8896032c0418e8ad6a68f2f2c1908c4ca68b2fac18b8bd6a6870a0413053398632305299bcc790a2a31f2080c10119be1444668532f8ae23632978c28125e1464e37083510e2934d68c996fd1a694cae18b831d17b94c5e18e95bc94ef2a5428d8a76a62b0e94764531386921b8438d530fa41e35e23cdc52d094a1e6cb034acb895a5c9a559cacb06320c845594acb95960c6c5585301a2ce5fa2969c33d06764a52968c6c7094e1b02961c6c7130e3c1294ac4830926030a947c5550dfa1b026a0d4ab1a814a2e58c851516390d1e1a2834701854a1e570831d1611487609a8f50928f0b1c4a3521b84c2497c13151d18aea2e9a8e4c485018544f6bc4913ca363521c26a50db8d9615cc86d4e7b9cf628b428c8c0c9cf7144428f8a2e94ff39ec288851914fd465e8cb8d670a422a2a8cbc5152d4913c618c8ca0878b0f1408c84f09f0715d43aa443d82523e0a1d1c3a30879464e28c851114ed46166239179863232c2402c57f09420bcc17b8323023220128b4d19106322cd42128aee928f251c1875157858e455c187515b858e57d41a49157a0b20bea88fc6c7094e51541db83a5223b170c782510b8ada445a876c31d160543ae01094eea1870cf406150a9893a42a285ec323151142e644f86710ce60cd4b5e80c28a5714ac8c250b5882218ba855c0930ade05ca854c5731f39152e2b7854aa14319c433980c2a11f1b1c83ac56d1bc124e628a8938a0d71bfc1334e8f9d1e1c427cbc46d2ea53c8e0a682a89d7f15b42a684d5095602e237cc6f91f2e04dc7914ebd9d7e106420b8ebc9d7f41ac20e8ebe817302e40ba505d82aa0c2a7b3cf672875414e13082651fe7037415e4341a2160d0200bc01725a53f6600b91689f57005c9614f83802e4a527b2c01725153d4e00b92869d1f005c7474f3f802e417279cc01723913cc600b90bc9d03005c74049f7802e27da4b4c01712d13cbe00b93e68b8b005c2e24f2d802e43b2330c0170cc10d0600b83409e4b005c8ad4f1f802e4caa4f8c01713e107ee00b81fa8143005c0504f15802e5102782c0172e4916fe00b85be9ddf005c8bc4ee5802e3c521a1c01706853b8e00b96308553005c1544d99802e3662767c0172e6d3b2e00b96cc866b005c19a4ec9802e5bea74ac0172e05373600b93e88917005c2454d73802e5852686c0172c35279600b963a93b3005c9e149cf802e4f424e1c01722ad26f600b93389373005c9a849b1802e4d7a155c017055526ae00b92d09327005c980498f802e43aa061c0170185262e00b90aa806b005c01a4987802e42824b1c349251d25360aa95f4928f416417a493d8ca2221a49cc5711e3d24ce370871092471a9430446a187322624427965d0ea51a7e1cc8fb30d3e1a849dc85d0922f56ec98948f78a3e22ea46ed6bf0d5a232e33387108a97024ca70817507f2152a461c56f1e5922fe325809304c91b7600b86dd27ba19e438a864d052254949f348bd805e561245dd5bb2a2922de36e93e4912f08b4aed814291230e64143488d802e4a1c6b980348daf1b04328c017243915762ae85a88c8319bc44f450388e60a1a10fd6490ea5070e31e90b9264905e633793dc817357a40bb4043808608f40de807f2326087a054c3652fa9016e275922080b30384a6d405781e604b2012d7170259005e0128017221e05e2012c503002d008e1ba839c802f1b5c012817900b2015c00b83670ca1005e02d8017119615940e1946b004a02e4054930f1265005e0e18023002e12e408b41c380b622340bc86d7038606d4a2541c38dae00940bc805900ae0d8432081c30d660bea320c0250dae1ab40e1c179017202a42b492bb0386190438046d780b61b5c44888be8ca30d94178402580b622fc02d8651004a1b143248319118622ecb5c86d6804b016c3288017004a07dca4b96da912322ecb6d4651864222f2160d6410ea502de20b854480b7016c45b86d7112222ec44b405b916e1b5c0bc8023002e0b044f28117016e23749e989170ca2016c49c48dd916e1b5c16080b71176279432888dd128d016e2b9805b1361237628e810d12c60c644a691910c16545205bc563016d22ee0bc805900ae0b1c19982fa91631454a6440b7816e22dc36b89e505811a5e7c78ff10b2e3fb205bc8b7016e016e0bc805b00b2015c160893d0dce44741b194828c83096c15d40bba29e22ac1bd84c0816f22dc05d8023002e0b0408b8177016e10e41fa97150e0102de00b8023022e22dc16084dd2cc21b5c320869702f205dc05b805b00ae008c458836f06664484256911c916305e402c805704b61c0435991b1130d1a5e0bc80170046045c05c80a9004a0aec0f888dd11760dbc0bc833311ed19060bc817706aa) (q (ReplayFast.packedGroup 6 0x18441dc83a71d2a48d4a7a8337108e27641978b0b028a47e433b4b0ba46a18ec3b685bd0c32184419b83b927ea0e9c74a86c5108e3cfc0138983072635c437588632a621fe418c8b0aa46b1db4aad86110c3255949e9876d0b7a18ec91a80c100164e0caa58ab2aab74fd419992f7164708c458e420d841a002a111c223164516b61f985ac992b18ec94f4b3384522c761dc83a71b312c2e64a955a8447218c3fc8b0b04462c748d18b32aa63218c3fc97472a62088c9dd557990c61fe458595792d520c841118abeaaf3218c3fc974704462b72ab2c6c50c7650a2a93cc7b021a291a4f4c3f12a4d094e2b68253287a27a264ac8630ff232541118c6d234631a264acc95234631f2aadcc9b2346320a740cacb29ea158c6988e810552089c130555386322daaaa5d23507e6584c7e753bba776305aa9fcb4f06362f4a0d1c1a316ad088e434872910c61f8c111553d863231a2a98cbfb23462ffaa92cfef0432413a47cc6c50c7623e2585cb0b23462c3a111c83f04461d4a6bbc51b1aed546e9c1820d20a5546641883f51fc1545669989d8aa0b4e0cb2353798b7a18ec30c83f305723f3c9c1832f041a4de2a81d3831f9d536e28f8916a3f31b848fc5309abe60d2437094db2612582a423c22b108d3a4e3678e92a9c3122c22353098dc250fc98482faa2ff01e403a80a7016645faa6ed3f50ced47e61a8812705f545ae8fc916b2489536e0b783090e25535e20280c2910308b444088caa99f329c642850f1925532642f96328cef19dc33a80c295cf2b9c5778aed0d3e2b92689c5212e612da63228d128c0f2db45b2860716d14e1631c9384a787147c5244d25a9924f0a68fcd1f1a49353eab28d4ea993148428a8a44a52b4a5497354c7876a1db2504c413263d281e50485210a2a281a504cb2b0a32282293dd27b167a2cc42878b249a3f143c68f54c38536277a10fc21f2ee5223e243888e9a8f351c1cc8d24a97f12b4aad4445871e1112a5cd39107024982440c6b511014ece1c993a8a66f18c431985c908254c261708714a56716bc98450b5a03a01e432890b5006935a636786cd1ad146962d885f2a1974cdc288851b191535561c98f669a6f34dc6aa4d7f8ad648b22d6c3f10b5927162e58651138a01e480e455ba75a3d4c2ab44b382aa158c25984110ab527be4f785d28f6f17243db8d8293c702b4057867c938b194431486210166432a1eac38707aa3672145c63d250a0a2c31749afa34a35fa4cfc99f135e278c28789c49b031b446c05207a7663cfa865c5c9203a432c33e4d83880e4a126bbc51f15392abe9038aae9a63103c959440b9596102cb8248439a62210c6c185711aed52de35c86bf0a1534862b88d208a1714141f6850aa95b085481b5235a67e3672787cfdf246a3c3aa55c5c322e147ce8f9836ea7ab08549ea440b8816030aa53c2830575527e81581371e755276c0291d5018e3b02a49cac7157e2aecafd8ac88017002c318428b851608ca85dd01d2176002c2e490caa03b18c4319807b0ca13f3e7e78215042e3f927e7d01d04323f3aa48cfc71d5a08f4809548f807600e4001548980ea01ec21f548781c6125a994c5751d2d131e2d884c69e0b16fc74a93d887830f0408a84d09043208437645c5a65217147824a5794ae148428f8cd0a377113c8dd5483905e1fe42e889238d4a131216ac92305a944fe23987532ee62304345901f04e2060489f546d8a22245aa35d0fb2346152e083854aa8cb01e403a826498ab0c6462a5273aa7e2fb219bc649066d344e93982ab2d96030a688cd130a2a34429fdd3fb181a145460854638aca5cf2a2fc31f142151765f5832116f5295e52b851b14b95166516851b1465512e18e8c10a88b1a94aa648a7863e229aa21c2991755510614d8b7a80b313b402c88bea87b045408985be9d9f50ec767811ca85f5714bbc81e116993d9e7b384eca6a30dd44395223a6a230fa46dc0c711b51b7e36f92229d1f1b7c747469f8a361a7a935c0d924d540ee063903a8403113c100526981ae50ba07cc4cb01f10e0e1c1926892d313244b44e8784da3a1a423c8470c610a9617e82a4871b00c41c651bb81a646ea8efc27123bd3c5603a8f1491b7011446d4f37830e3cda4f2d5ed13c950de066948e9d0312b474048d78526235a445c13b11151d6e136875aa8670354bf5406183020182100c1810401081e10a82068f4b03543d253d584f64f52a17c1812afd044609d81109dc7085c4ea4c79ac323b8a4dcc9b90a22147c52249b99486146463c434b869a0d2c4dc542d982e0c64641542b86360c845f04ab5956a5892957d2af16a20c6c5ea52af86424aba98bd3172bca56f2a11ca63063a28e2a0fcc21063a3382a09d5311825152e1c9854aa43f43ec444921f2b6950469f6955317e94fb618b93eca81f33dc18e8c36a6574cac62f831917e1500e2908a0aa44714c474746e38a5a1b8a69bd2231a6e147c54353fd95ae146c56853fb8a36144460f53f9984a146451c53e99876146c60b53e7a402462a02dcfb51f623a847d68faf00b63c9a987c3af088d35666ac930ea7cb58dc90d53e1986e146c60953ddaa962fca9ebc319063a31826a0d5791a814f46190831b17b9354e6a9851f15513caeac98c1494ef5eb453b4b759e562dd25b1d3a517ba0c6c5ac44f796c613dcba18b4c9f83) (ReplayFast.packedGroup 6 0xfe446a864d0ea6121246ac8d5257e4e0a211d2dd08460e6460849278b6257f430484731821235630388d50d3e4b74b348c1491ab304461c82050b86555c60f478180aa0a249d382b10c8a463443090a506aa1c643c08bfb18023e0c28d8bfd1d022ffc423d4ed2af6436a3c0c05504161c647e582b105121914a7a93a70d96121434f8ad1145a14843c0866103560cf41b747818d3a184c1fa9502890b3044a6d8a3285133f2c158918705120cf45b484851fc11df6326897e8983463443487290d96525c11682930982525c149822d231a21a439486cb0c0e277c0e891cd0c9e30e2303cc3b0d3e305a260cc0703a2277c3278c0484170154080918d10c621a43f187291806082c363856d12f230dc31f8de1188647342398753052657f432682671882124695f827f80fa0fe496e420b8202300c493918d10c61fe41aa8c132a3230dc9f08f831842082c616863f1d01082e96c90db082e468a0ebc2b1292d015602a81d709225674105827f06422efcaca8bcb16ea0b1cab88141084a2ee4a5596a28923075c02a820b15c2483413f8c3f2b2a31345ba82c72ae205042128c3529565a7a13fc05503ae082c2b286c71bc212445ba420b841609fc1908b9284ff082cace832117460e642ec88350ffe09fc28f8a2484172b8460d8b6118160e649df88350ffe082c13fc3991aba245a105c51f147901560eb86cb04fe082c19088d500aa2adc5c7831924222d942d79571084a57840a084c080ab23541908055157e2acc212908f13fa2af4b5485212595015646a8321231a21ac4148863105e0c640f1874d0bb2041c1c984d128aa4bac252850d211e01545b5860716e10156a2a84a50d6e15b4950833325ee55c48ab823103fa3f648cf829300aa05741b744c1971a4b6c5c5420b84fe1b1c25c918d10c620bc36581d709821df42b68847159e07849df94d3216616cc2da8de1180e0a6cb1c8657233e082c01f945b0f01211e8c6886b1052211c56b8ab3084a423c56a8add0ae627fc29088c0908f15b4363918d10c620bc9df83931bc21e64b11918d10c620bca6981e10636211c14d9655233e30e40d181fd0dca0ccc8ab484797c230941638425047230c23bec8d504fd1306363918d10d620a44348729169e23545ab856d142214846f08b5d0ea62304327857516b61b8c5a9427fa31a218c0eb810104fe0c843be84c106424634431880f105e1b2c18c81e324221764352884707322e3c5b282c7084a3ea45c6484797322d9cab8842502824e2c5cb477d83ae040413f8321231a218c417877d0632078caca874d0bb2211c1cc8a16908f2e745b38613092109fe8c68863105e1b2c13f8b2317822b3c4238ad097834634431831b101e20bc36581e1277e42cc3528bc107323004a9f82c7084a3ea45ff4bc197aa3044ab8842502824e2c6074b2384fe4634431882f0efa4efca69831b0e42184c248953f07322f52248c3332ae205348c3961309211c866028399182909fe3658b4f16a2245c28f8a1083af0404b41810103ae09fc190827f16462b6446a872096474634431880f27a20c8416392f72ae21094a8b814d18260504adc95b5047230dc610822f0ad24faa13fcb5904fe2e6c46a8bbb274a0b1cab88425028256e4a5592db174d09fe5ac86cb274a1094ae095b883af04040eb827f11aa4e8c1908721a31a21a43948c03186e2c8c7d9427fa31a218c417810117824634431882f27a20c84163833325ee55c4212814d230e1c8413f82391dde30825e0d3d106420b1c2128c13186e3ea439041d797822d640eb88d517764e948478f3f2a3a2f0a0ebcb59231a218c3fc8b9b03ae2eec50f963f274a10945d841d797362d648c688630ff2287c0eb8830a59711cc86d50cb83c62d727d9d08f18853cfe2b9892f17612c8e14d91cc957304343a648479f660e6453785d88efb463443193a309820c845688acf2b7616362868830898320bc55b8ab115720b561cc82d484a70f742988e8484470e642ec41d790b214c45d341cd8692251a080c611108e260c0e68101076a585c12941018eda0ee41d382230982211c4c18619039a192436293f50b7a3a549a181d71e7e0402260c76d039a211c37486190ef9088e01381cda98e1db40e68983108e088c26094b909ee4fd41a48b22898350f49654223839a1b8436283b9074e4fd474a85bd0d82126430c884705720fcc1c989830de2218c3fc858d29724e0c2608fcf044516360e68847129a13da0e6c61913060ee49bc81cd0b1904060808317219507364c18847039a4b2a9bcc63b108e260c30c83930d8a1bc49bc94292af154564b184f68efb192411a85cd07e60fc417f8fef20fa1df48159343aa364d0a8cac0cd2329073616385bd0d8a4d6490385bd0eda4fd431d82c72a2a0734106554b863254c618b8be6a0bf193482f54c386323242a1ed3590b7a4fd436294bf05922762965c101063e4b2a91ac64d214d482e10782faa3f31aeca1e94549ddf4e744c5920a89233bbc2488fe0972b1aec5ca4b0b8ada006c08a80b894f7064417848478eda0ed437486191616260c2de876d27ea18ec362861107720e9c74a91f914f6211c79f83d294f7556c37483d30bea16362c686cd14f61ba47ac8ab316ea193ca6151f98eda1ba44c18b0b07724fd41d38e950b7a1b1498e83d2961716f43b693f50c76))) (q (ReplayFast.packedGroup 6 0x2f49f04ec79d8e3b52510c29f053228825cfcb9f053e0a6c5bc4b9f973e0a6466b53eb85360a6453153e181560af2463c8c71f9d4f761138264a7b3096415c4b2fa7862aec57e829d165d4f0e9e1944119c9479606091e4a7a3350c05e93c6871f0e3c20953c781c20af287bc28321ed4f0e14f94429e533b740988f28a773117422d9076a74b542c77e53a382723ed29cfc2c720b257ba9cec4630cf943ae2b1855689931adc875438389920e0c1fb5105a04a11648164b4196820a648824b4195820a745a05397a0b24adc9ca538b8a1a20c41e94273837e09cc6af53818a76443a9bdd72d2e0243da2f1d3832e5a0c321dfc3bf0ed9170632485c103da178a881c573220643ea69fc6d11a7d4de69c086c0a68736bca1d53158b7a002a975c3931f39449e8939377051e43da96cc5751353166c4d49510a597071419752b382a648628becbf1034228d21d4c3a906d942eeb9f90baa2f31a2ca5d884d1aae50946a350cb8dca45e256ed37b234d2b1ea1d811d07260fe4b264ac586422b1c18c96c115e928160f18a0494f70a7c14c8b5c83cb07948658ac483cb07840f28adc93fb53bc893937705ea02f40964859aa3e21624ebc6bf059246c477245f98bf2275a19ec33d02560bc21d4ca7b075127d68be89fd03c628424f9d2d70c9e27e44f9882d105e09e4852884f2a221a0c342857b13e90a961638333054a55c2950c52d07be3b9294ac4052f490f7e08a83b728a90ea6b73962c8723170c1ef840707520e42908c5711861483636d86c321d71aec35f90eaa35b04a479c4b7396e62d7c18d8be296e70c845b94d079a0e0c746254d0b9a160c74627519f987a52d460c4d579a5e0e646ab5199858e0d24977518faf5e402a8bec1e52ce934768468a33118228aa688cd1d1a21073637081cca2f3563407994eea2bf3ea4ad8515b8d9655b28abc2c70b8940762e6942e8143407431a84670141447e115888c96170234585505f8cc24a52338d6d90c6a19c4b974fcb8d665ae255ec83b10f22af2772d3151dc93f0631e83bd069618f41d484072f493ece2b7808f29c536be049856f25ea36bc0b94f3f8ade023ca6a4009a1420022791c15106253c8620380349e2b295c18e8c1080b3024c31e856f00b222fc27692f502e6089c115950d01ea0af49da93f3088d35de9eb93dc911b158c0a9888c9a9335dc6a44eef87263e32740c3ed0c190f5e31e840508c65e921eac3d707a936be07a96ec9b0731f47984d7f87e60fd4a1d4d5d90de36ba699d0a11a653046a2c851f0a423042699c63d266a18bc11794d69a2703ccb304ca98b2e29ba63ec03329fd2f2eb5883349787344c9e18c7c978319dc4bf4bb983b20c8c54485d28b9321ac41488690e52218c3f192e5227d0d2e5dc8d98812307cc02a408b8c7a08b43ae80910116172403a8d7318f2557c1a58677080a18ca5dcc23118f12e8e04883b325f12e76326889e972f53b482f93c69727129c992481d903a198a55cc2cd15712e3e367946c96e3464c37086770e212da629592b327b12d9e1cc84c491971b844654b658426277a5b0c5410a112d6e39491cc964730fc60d869f18152b9e2888b26957b544426f9476834745f40d1440b805a102a55cc5cb1a65156e2b1855a8923085c24844238c76108a55bc6c71afd17262e48d8292d3044c4b44a77830e463a50bc27d1f81275606b97e6924f4e5c88f490f8dc2456a054c283015122369cf888c89e3060c8af4491889a2752211c0c123310a263698f2083eb03440fa409d943a027213fd1931b99082e0b9817701ea5ce20ebc53f1c9901560808055119e0514374866f0c3d01560eb827f04160a2402a84850c0e5d0418c8ca90d3e321a144c27f03ae082c02a897905125aec18c8c7715ee321c0f188bb0a220b4c888427f83ae082c02a8101090a45e20ebc0550c0e0154487951903ae082c080849104fe54f418c842315cd09fe080863f231a21a439488630fc61b2c16a8a17063250b45738753239a484432682930b5e099c13f862e89230154487951903ae082c08084f109220c6463844918c7e4634434872910c61f8c8d68753239a19343278293063232ac2488266921f0154242c63f292e1d74a7a8075011a121419a92650d7a19440a8932088474634431831903c62ae4520428980aa4e74b5d86b30d5e108a0ebc0550e3201541058645121e075c158918d10c242941448a77124e54f428d8847063231b2493d18d10c2429443182d50632290c4938c7a94ef3f2c113864529ea4e9c15894290d5e3b5c061833d27710a2602a820b0512243c0eb96d3142f463443182d52e35249e2908846921f423c02a81d70c8a082c14493a70562463443090a502021ba453b84f1108e269c4878319192d243e74094290a7e235671e82191c15075e0eb80548f03050c932841285ab20bc16a44c183c65d52105c20b0202311c60580550c7e4a7c60d8399147a147c7c644238c7e53d4a4b875d24ca3c54242420baa321e0402a820b0846181c600890f0c7e4634431880f06aa13045fd8bd31f062ff47408bff2b6a15cc18194708847015431f95190f02082c94f84228c0f1b1c2b6892a890b08b444b831112fe119c7914423a31a21a439486cb0c0e108c14991cd0909108e8c68863105e21a43948607124e18fc3fc87e30d960984133807d0846) (q (ReplayFast.packedGroup 6 0x1b406f9029089e03140568419232a11e4a04823504761faca0e90132412028c9ab8f7506124082122c06d01be40a4816844f00c2037c81480c50e5e1fac23c841d20460f94815803924b9037e06280df1d5a00e462580630e621cf45db902f01be3ab40729017048a40ec6954d2d847634ae3159012848b409c5d0824520561cbc3e688ef1a0f137c816424581c63e7c06f8ead01ca405c69582451de20fa468342458e621cf412280409a5706048164d07a04a312c5db902f01be3ab407290170156441439787cd0e660cbc8098d0709ba40b483280571e75341e4778cb38c56409a625c0e31f3e04f45e24bb7976e2f161fa902a834f3e7c8988b3902723bc402b84dd09f2069c8124bb781ca405c13880df1d5a00e403680e31f3e0314933872f205a11740c0882a97430fac8124b9180ae3bc25afc1b50126192c2b3930f1b5e4a0258ec1b11f552b769f981b6955b18fc133922f1533023488f4a19a8760e4ca5d42f99d2a0be24f2d4dd0cf9256ea68868d24fa3ecc49e489d913a341a496c64b09163cfc76749238bae1ffc491489d801232cc18c8c4a910712948d697a6908b145c56e47bfa06e085c830428f8bfe0a3c9bb47bd8ad2169a2a5c49d28ea218c3fc880f2ede152c86a465f8aea479c8ba465d94e22ab42398a9c8c5b0ddc20d88832d1e0202082c6bb0d7a0412311ca35147a35f451c45e38a26143c519458f8d9a2274abe446b80e249e20d3d26d07a241c42f69022819334ac69695111a5d002697b80c90c5618b4b60800903f607cc31c867f045e08c41638fd72ae20ccc1528355029a069c2248ed708ca101422f80551fc20efc23586230b1e404480685e31f35188e7c88ff91fee178e2cb968a8b1f0c0413e858f108a1ee43de458f84fa197c32e87050bca40042f185ed1fa111ae9b8815f1259069e79681b10185032600482c71fae55c4199814d019219a4330898f2c09032697b8231058e002486e85e3066618e494f9571084a5b040fd81f3054a0c041aa862f0d5e43a4380805502ca058c4f2815f077e11240648fd3200e3fec7558f9b04f211aa064c44906aa163c3118fc91d4a3e447fa827b01923fe40c0936b0e761dbc02081a70b2a0c8458e46238cfe0d5413e86230f7b0cb4801817f1f31188e13e84490f7a1eec3df865f0cba1c147e8827d089217b480280731f3205fc3a780d701923aa41f58ea68b1f3ba477580031db209f4235c07302fe032495e41fb8c32002600482a503f61b1430f43bf877e4ffa0fdc58f03f61c02221cd4503e107ee00482a50c76187a004c58f25ee0b1c7eb96c12ae20ccc00481fb08d61bec36292bf153207cc85080552c0a44ec072844288d75b040fd858f25fe07cc916805487b704544c341fb86665b042c792f7045e07ec8c381b5057603942d541fb866655c4b608a990012170c1638fd707b618f40028d332c0a02240fd93b487b70a9419995712d822a64212858f25ee0f6c3118701253e1b1450c43db854a002421285c30dca163c97b822f04620b1c7eb96c1263e4afc50c86fb0d82261c1db811509b60f6c06181b1010a05da1edc3db07ea11aa004c4250b1e4bdc11782c71fae5b04ab88333054a18944ad82bb0e022a6436386c5018607cc0048055230e286650c8f59077e2c741908bc517422e44b338bb6963b302460c8c332cce31121dfc3bf26e657ac5af495ba5ee1894212858f25ee55c419987010d8e02bc0a89605036244ec07281772a525bb44ad458f884a0cccab896c125ee08c41638fd702ca058c0af836f2c26163c2de86fd138e1bfc1638b1d2246104c30885e32612367258ecb1d0ed9163e199957102be0dbcb6086ff0dfa5ae4b0989c726ea0a4c94f82a502a22a640a082c703e60154a7e86e50b8659fc360972f257e19342ff85fd2dde4f8cb8683f707265abc342884f105e163c6228b5f277e2b7a2c7c321178a2edc2c795eb22f153f6152861e9eb32b1456f4a199eb2286254cd35b29f90efe5a1937317890eae1a495f52be605441df8231075516fe3628a988757191c2df83ab1b3144260d09108aa17076402a550398fa1e02a7fc6a70f392d065a094fea4171afc35b920aa9ff33fc581829b170153d627b94f183de07b401a54ef8db60bfa6a4d48f00c52abe6a48aaea9c73b2c09654db94020c644ff4d1f9a3e3462a6bc07308a645b2a6ac26d042651e2a64c41d298d17762ee94d0a98f1d143fa873f0f92459c1ba914715360e7c2f2867f2eb13a1e0dd82131d0e09b410154b994de068480ed01d2ef22fc40ef8b8097372e6cacf8c12a96b066402b5157aa2e455a983c07500f6110a6acc6c7260e44723dac7b51ab235baa4ac61903e5516628a9558a8874c8435e8142a883498421193568ee3143c2ba849b0ee14c3e243930e943328ec61e851d18311576286855d143230427acc3211eb12866286855d143150f618c8bc294330c641908bc32d822862a17d3312d5652529f5c41d217f42fc8a34b9790c6218440790a5172d0cbe06591f0841b4e0c106832ea663112c20b9160a53b451c3e7873d254e078494e4307860e4cc2832c7570f9a13ac22c977b29013d1601f80632eba033c7d049afa47653223dacd59135d10ae3da9064885310a42154a21a7d6288450a47b58f6a3d2c26f8f44a7e7064ca6c53e1a802278ca78867c9dab) (ReplayFast.packedGroup 6 0x9141849025001b00348134297818a037c814902d089e036c75681a71f3e038480b87910b16408c00085890ede3cec173902104de0a5a3c8c0391036206440487330e7a1fc44ae807f053611f20d3c0db1d5a037c814902d089e0004062819b0b2e06040d3902105ce3cec2c590230ede162440f8777167206923b7d02d09d6138462590248b171074b489258834f40b40c080df2052165c0cd80db1d5a000406280ab0b16069459c88d901fa04b481584f9034e40922c5d02d0302037c814859700da113c062876f0eee205c3fa858b08f21c1420c902f204e18ac13a882a81b7037c814902d089e000406280dd01b6405c7cf859703021dfc173902106b609bc934876f102e48242c48daf1ee91dfe06f9029205a036c7cf8597018a3cec59c891d0ee61dbc39990651e8a2edc81243fb87f640823a4c4e510b51c3e4808f74865f0cbc815444180021af435c86bf015a385411a823b0881196e0ad8f9e8aef0f9c812444183aa404a1fdc2e71e750cbe09d815b1de10a5e01c806d000203148ea941d03924cb211fce150e01000606f9029205a00042c9902b002608861f69024802702ac05680af01be40a481685971f3e26ac75685932056004c20e82008027004c81380ab015a02bc06f90290b2e3e7c4d58ead00da038480b844f044208ec809862b205e09c434091df240615ec92187f2844302ac05680af01be40a42cb8f9f13563ab401c80e1202e164c815844f018a212439f874522ce1ccc3fa895d08f60a5c8e38577229e08061f990228027037c81485971f3e038480b80ab015a02bc4d58ead089e0de420c801314e61cfc39d91670f8623bc2b883fa8027037c8148419018a0ff43ee87c30e661fac4ae829b08f5000606f9029205a113c699902500023ab40d38f9f01c2405c01c800d204e10641849195052a5022006c0e1202e003406f9029089e031400984790fda1cf469688488027038480b806d01be40a422780c5015e02ac0538e15082a107431586272046404c1c0933f04d6004c3c8877f0f261ccc3a493f70c52061c79d80531eea03eca714013847609ac1c08221262206e40098fc713e212d4100832f030e062c7ba80fb1e7508068b383cb09ba13ac95592b71e75069e00680df2052113c0628039034e1cfc3f784790832409c3159013047e01fa0d3c0390336037c81480ab22ce1ccc8989267167204e48158ef101e6015c26e914f00c3241c811400d81be40a422780c5001a409c1bc841908810036817800d202e03847cf80df205202ac030870f10ee1fbc3f58733034e205c898865b04022ce409c84dd17211c3e006901701c23e7c0c080df2052113c06280af0ca6195c9f59023034e1fbc40d84790b161054177c541267d069e05591670e664a5c8a5913109ba3cec09c8b9080c300e47cf818100da037c814844f018a02ac030916d0e5e459c933902b07e6069a006c06d01be40a422780c5015e3854149827124d61fbc3f687eb0e661cf441580a3241218a40c590211eea0c2479d8039204e03ec0408415083a416481182ef2b1243244f840019a66409481680df2052037406d90171f3e00048138073001a40bc138868113a9003681380df205240b4387800d20451c3e99887ed0fb64552006d02706f2036c7cf818101ba405c06f9029089e0314006901323e2459c1e584df10950036026902701b63e7c06e901701be40a4006862904a252ba314d41d2fb63f1a006c37900e6037c814844f018a02ac70a872f0e721f34a1987f523c20f2c810847d0bca1374275867f13c63cec38786290049000606d8f9f0302037480b80df2052113c06280010e721ccc3fa91f124d634aa003c62b205d000606d8f9f0302037480b80df2052113c062800124d640bc315901323e2001c8b3800c800f036c7cf800706ea499c811884b87e640aa006c0df2052037480b926b205e113c0628479082a189c23e867f01b63e7c0c080af1c2a212c2f2862b13c6404c38191651012162c2a0972f0dc21b02000c0db1f3e037c814844f018a1fbc3f591671d4e01840009209001a2ce47ba83cb1b5f137482c4d33a05a34cc6d790271d4a3ab4753c0dd1d4d3a968168ea51a653a9e75390169d4b36bc813809f018a3a9c80b80e11f3e3a9477881391d57496c8984ea784e209ac695cd2b205d3a9606f9029089e03147cf8ea50e6a1ce43ba87f508f2107481183e511b240aa752cf9f007202ac75391309b5f037c814844f1b5e1fb43ed8ea49d4f499c59c902b09f2015a752c0df20520f9c8aa90229b5f037c81480c508f2105c5db4d3381be40a4816844f048a3ab406e80db202e36bc699902707ce4cc48114daf9f3e037c814844f018a1fac0009209027a2ce47ba912d205534ce06f9029018a11e420a8d3280031fbc3f5873300c200040314d338a12037c81480c51c2a11f4935867f205e17f43139057297e278a122c0df205240b422780c500da091479d818b10561d443f5881f08f2105420e84192046409c28485410b121384625c3e52055091606f9029205a113c06280af015a029c1228f9f2ff200e41849027070e34cc9048f751b5e312ca044daf8072037c81480c5014e50746d791310e621cf462580809b5f03ec70a90590dce13e427e902b1e6204ec7784d3381be40a406287eb08f2312e20e8bb787ce408a184c039202e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6140b38ef0830b04ec1f6902a8293459c94b40df807213741c08184801b00348118ead000e3e7c01c80df2056527c09d8ef1256e052426e838d030b0dfc8139763204905260038f9f001a408c06f902b02763bc4a4f92b70dce137402880f31d5a00e41f390252ec6409c03d8e9501f201ec0288e150dad03de9c68d8281bf0034100409f81e6241a030c0cd2efe0202006cead083a0e4c23680071f3e3854030800d0152027a006c0071f3e003420e80cd1c2a02a407b8235254e1d143fa916108f6164433f93d1000e3e7c11a92a70e76408470a81ab0552037c13a827d049e40bc38092fd08ce057c778902d204e1dac7ba40dfa042033403680de81ef001c7cf8e1501524084006841d019a01b400092590e761d143fa847b0cfe0aec13480df814640b204fd02100ee01e403d96191eea404c21f8305128901867569017013e1f2480b8ead00c2027e20e873f0fba1fbc4249203047640bc809862b2fee409a030d017083a01141c9806d000e3e7c8b3873312ba507410c80611de2013c04f80df204a03dc95b84fd09f2503207bc3ed293d037e77880071f3e0dd422683cd229e0e7c36a84dd0b624adc4f3815b1e7620ec7ba818323be469204fcef101d203cc07a8f3b293e3dd40c191df07da40941ba844d079a453c1cf86d50b7227bc8d24061800e3e7c09d813120563cec1108375229e0e7c26e85cd29a25182009d4611e750036227902c800f066c09c813d16723bc481580f3205a003400384f9025a416486580bf1eea490482b9023204e0fa42a190872051001e006819b027a40ac09c8ef11672037c0308199061e02fc0588f75205a060407980cf0336241c811803f000e39fca1f82f32e4e1b2436d80132a52597c29f8ead272a13fc3168413204d004e7ba9105205a066c26681730972066481080bd204a060406780f709ce027c0098375007e066481080bf00de060406781c702920f340c2873100ca507412691f6830b071c7e381b900660dd4810806f03361dec38e8023074203c420a85cf08264d948fd9027202e0da48eb41498f9e459c3bd916d004609bc20a9365202d03de25c902506ea00fc8108181019e49b407b85370f9e1f5c00992190ef61ce40e383a100ca078c7e34007a046441481280f31c2a137427a84fb000e3ab402486d680c3037c0cd813d205604e47788b3901e604b40308ead0a5a597a030cf75220a40948168181019e00e4079812d09ba01bc0008907204649b431687cf22ce018481340df833604f48159105205a060409c8ef11672033c0b08ead20b2137481280f30072037c8138907204623bc20d899881bf01b482c84dd032a03cc0008907204649b43e7916700c31cf48b6925904d23c94814400d833604f4815902d030204e47788b3901e6033c0008e150d7e1ae435e800d1d5a01b401c82e7058e0b2481089072046037c8129105030a01847ba807702b2065482c970508163c9426e81491e6240a4a48922080c300e48168181019e18b40309026830b02f4134802522da13748b3926c80c305048108039205a01840a4809fa02609d404f414980da08cc3158235205e01fc13e872681bf03cc70a84f9025a41640588f750c5a409c1c390571e623a047e3862b0086404a030c061000f3dd4810803900da40b4316926d000e409a006c19b027a40ac816818102723bc459c80cf01be003207bd02520264a6cbf4801128cd037e0ca8f7500de066481080bd009201d48168181058e0b2474a812b06e6156c009901304ea0c1404f8c890a86409c1c39025220a1c9204fc30500de15f4182806f029206143b48ee0802740840cd8233046a0934128901706d250741ad87a515fe15c457e400d809201d435e86b9167203cc70a802505ce0b2417c84dd09f240840b0811706e640948828f7512d201bc1e58007a2ce5fa48b6901304fa001a000c00100263ab406e901701be40a4816844f001a3e7c0c0809f0eea459480981d3015a0b1c0438232813f004c756877f01ba405c816800d1f3e037c814800124d20d6c1224013a05a00347cf80df2052165c22780c5002611e43f6873d00720202009c0df20521074811809f01be40a4057841508324cfc813400da05a000405780ab015a26ac0708ead202e03dc778800d0ece004c11a823b0882404c7ba818703a608cc07692388027003439f80ab015a02bc4d58ead0072027c06f9029018a4a9c53980832046409c20a933e801b03dc77880ab015a02bc4d58ead205a00048b38733226204c409d8f3b205603f4a30830909ba409400988ef001903de05580ad015e26ac7568039205a000435c86bf01be40a40538e1501ee056c7ba8187034e0a540e48f3106e607dc0f885cd0bc208d4811841d254e450c1cf4295815602b405789ab1d5a01b401c80e1202e037c814902d089e50747e3895d293a090c398827104d61cf4817901314e632ca0d3c0e1202e02ac05680af13563ab406f9029009e0144a0e8fc72046257412180dba3524a9a04fc54101be40a4816844f0002031406d8ead034e3e7c0709017013e164c009902b204a0a5c1848f3b052a493c1fd8f74852b00e403687670ed21ccc3a080a512ba0a5403f43fb81c2405c220815b10de04c4778430981fa13e4a304297a05a00040c5818d07f509161739020813f069c7cf80e101b63ab48168297013e) (ReplayFast.packedGroup 6 0x164400380cf034a1dcc3ba873301be4d2c7e340dfa44e46fc1289017202644148b2409f801e3ab40b38f9f02c23dd40bd800d0b22001c81480d7034a1dcc39980011c2a4d2c7e392132d71003e0068591001e3e7c063800722621cd4816877504ed02061f7902a801f00e4007902300a20034003815b1eea020479d80f3256e13743f3809f2052037c0c284190a62409c03d8883022d027e0638591000e109c8169027008629dc2a1902504d22294230899281030124003872f22610126003922a801f031c007902b001a1644003902d251a40a42d28f9f03023aaa007c00f1e76027c7ba850d008a00342c88007030a4a3446d9131082a40a4813873508be1dd485b8f9f256e1b9cac487e70a121402007c00f09c240b2007c045000e01243e98741001e020481284150836409c2848541013e3dd40c1821c813f056c04f4049801a164400390cf0eea425448e865b1ee9003e494902c801b3854006800f085201220c2d131018e4a22024c00d001e117c0038001092e0124756869b202e06144374121a7f6467a024c00d001e117c024400f801a003c5e24049809210e40b6823e801f409c006800707d640940078ead1a0e010a007c00f2046059c04fcf9f029640b2007c3f1001b00340d3902300a25ddc79d9029013e40ac090902509ca003a090c1a7176d00463e687570796004409041a7813e40ac81681a702963e7a0d3c1d32051027e814809f000e0fcc811975d0e6a1dd47cf80d7251a3ab40b08f7502f6069a04fd02903a6408c1f29025000e059c75691310e5e027c79d90652059074e0038167251a3ab2007c00723ea1d248678f9f212a056c7ba400d801e40ac006902903a608ec81192a903e24094683820083e3001cbae87390fea07c4998902720ae14242fe8415205e11448b04201801e08ec811902b001a40a425c800704025d7211dc1d3001e40ac00690290972001c1f3902504763ab40b38f9f0b32341c541423b9a0e001c89882018e6a1f1c29181f18b2640b20e9c00f2056003481484b9000e13740e99025022a044c3cc83a523ea1f1c29185991f3e059c7568043204e01ec79c41d387ce1e62007c4cf2046003481484b9000e0fb4812837503a600fc007975c83a7133c811841d1d5a059c7cf81611eea05ec06b80072eba1cd43ba81a7834a165c8164023aeba105c1bb800fa8b61cc2006c00d07ea12e4815902707d64094007902c801b00340008e1508be125c011902b099a37820a3c007150240b2011c00d0002117c24b83f10a1a4aa4b97850909a64094683816d1d5a409481180070d1e40bc898845b0e5e1f34936400f86f2001c26f88070086003c7cf400d9742003481584b9000e008c7cf83af20460dd4403902c8047003401184351eb502562728043aee244c2011d02b000e408c6b284a502b64adc8168f751e7613848688928801b105425c8007099e408c01f800d07d2409401187cb0e7244c4007c1671d5900368118f9f019e00fc00383e900c64094398877b0045001e0038f9f012a40ac09d8ef102b6010c80b80071f3e0254a4f8191001a40a400784810002069c4de901304d640b42c8902b02763bc495b84dd028e3ab40638f750fce29dc813838d111d069e0069029000e3e7c007902d090e16440219017012a527c815813b1de24adc26e81471d5a031c810943f279209bc0d3400f9c2a00040038f9f001a40a40a38ead012a527c0c8902b02763bc4021901703a64adc37380f3036e056c1aa8f7503e24084a1f800f1382404ca438343223640bc9a08fc7283a0b920f8c0071f3e0254815813b1de20004a4f819102b63dd40b481b7256e03cc0a38ead0072031c006902906763c94813902d0f3618b4b76902283a705a434a4043812a40ac09d8ef1000e3e7ca4f8191001a40a40008e150086123c34c81b7254a4bf2021c0071f3e0254a4f8191001a40a40008e150086121c24089c30152001c7cf902d0b220254a4f902b02763bc495b84dd028e3ab40639021287e4f2413a81a7865e3f142848f7514ee409a021c0071f3e0254a4f902b02763bc495b86e701e606440a38ead018e00348148001254a056c810943f1eea27044e194872026446c02193411f8d061611a8243292a3f1a0a3c0071f3e059c778813b2056025600683f5205100360c29025089a00340038f9f000238540b3815d02d63bc47ba80ed01a604c409d8f3b2056064404a81b70392069c8118375205a074c81081470796137426483a909b214fa0a3c06f0f9e459c3b2916d2fc6051c134902f0a8626ac233902683a705ac0c8803b02ce1c0495281d309ba13ec27a8873283a012c2ef923b246d074e09693d30992054c95984d9021a2a348ec941d164d07260c3902c834f0d540698e150e020134000921308763f1c9be82bf04aa405ca0e91452025025600680071f3e034c0ae8f7502d60614812844d000238548168701030e069c811804d242610ec15f80950c52405c12a873323e2404a0d3c00d000e3e7c0ae8f7502ce3bc481681870b2204c479d819100760614076806f204a069c0e490270a8650ba0e4c0071f3e00340b58e150e02034c0b38ef102ba3dd40768185204a11342198625135e404ca0e929b015240820d3c37501a6113403291d528121a2439c8269082e26843fa89ab204e11f42338653205d061600680071f3e)) (q (ReplayFast.packedGroup 6 0x25687e8ab503c201dc15c8b872c4202040248473169e446c502851b05fe413a040c31d203901de5c382b921fa020403b404d8c0a0132040cb872c4243f436789dd13be1144376886309ba0ae417f89f50c3e0fcc1f685e52092412c01e85cf06ea0f343e787d70e725f3c0f181e103ba237c38e811b09463d0c3c3905901e23dea03bc2ff13ea1464827404d8ad22ac4470829f009a596c4ee850d0d9e1b2c0248e8f2bb10136558829f0bca013428683f30a6e0bfc4fa904916a2412c02f88bb089a42fa026cab111c20bfc4fa941d2a4a146428f820f00922d4486b8ee480932b4c0f08b528087287c51a81df1415008e4c9801b8e220a4438a40139e6604d47c7400f9dce086477e400d86e2529c1b64007805200bc21e400180022edc075902b001a3bc401d8001001e409c00384bf0046037a008c0490f8900060068ef100760044000800f204e40941bc80771f3e01cc0038e15008623bc04d8ead0fae44d40ae87391eea019cb7880ed01a21c74087901703b648947e3804b2461004681480d3001e409c000902511de1f5c39c800d1de2001cb78400189ba01dc7cf80110322003c813800d1de2001c01d804d28c2004c07d80ff1eea00042d2902d2052061c2a180d312bd000603b8f9f0002006c0db404da04a341c815401ba7a643ac0a340119e7640940079027001a3bc4003803b00220134477401180223cec81284e520560034778803b001e409c812837908a6001c1fa902901a6006c03140498f864552008c00d1de23cec0079027204a114c003804920520044811808109ca2f12040c04724da01363e987d7219e1ce404b973480233cec0249029204a0044756800f204e001c1f780952055004679d80492052003c813902508a601dc7cf800d1de2001c70a815d1eea060c02690170076034404084e500c60044397404d809a48c49124049801e409c03b8f9f08323ab40ae8f7501a6003477880070076018c024872e80ef40b403b90290b2e003c8138007013e069c811409f8aee01dc81690290302003c813800706f2027c81183f32056137c45587d30eea420204fc00f204e40b403b90290b2e001c0d34077a05a06040079027001a3bc400380772046011c088809f07d2409406780630e66535a04fd02b001e409c0398077204640b422a8181013e0446088902d07d6409426f8bc4822302640068ef100ee408c023800f204e40b422a800700c61cbc39a87cd0f8e49b481283e920561654999407782223dd403b8133032a003c813902d08aa06040068ef1000e000401d80cf00c61cbc39a87cd0f860c543ba8269034a030c230902506f223bc2b88400826740b40068ef1000e3cec01d80cf00c61cbc832821c822340b40079027001a3bc42a18900813f033c8a6809e81d70fcc1fa9023001e409c088902506f2114c00380eb205104460079027000e0f94811837707d240a422580eb882e5d7400dc72f0f860ff2007c01b1f3e03ac81480d7000e40b40c08597034a04cc8118007001d03ae1fa8110803704441fa811120520884003813320465d7439c87f50e5e1f3439980d303a606a4756914701d63ceca3080fb0322006c7ba806f0392113403d800122da09a40618467205e11ac329827120262a6c80b841526c503ae0e98013000e04cc811975d0e5e1d5ca40902c8027003477880e901d6004a0e9c1332046001c0e9872f2eb9074e26e8133204604443e68757229e4094100902c8353074c03e81332046044400380c703e240b410090cf035107c626e81332046003400390251a921cbc3e6910524d9074e09981f10266408c0068ef1000e03ec79d80eb205a08ec11f9025220a074a11fc3e9022108ee08880fb1e7640b40068ef101d604cc81180072052088422681d3a90213ac3af87d724d903ee07d946082670fcc088d02d04763dd40998ead20560fe40008e15022208fc06880cf2052405c7cf845f085a0fac812816b03a649f4bb4423f81a6044211dc1331d5a40b41fc815d1f3e033c088413387f240b40638111a056409c03d800d1de200ec0038001047640a42c9844f00c6362439787350e721f343ab87d90f8e1fd409984791e7610541278245204612fc4948523204a137428490570a8215342f285fd047e40bc06182690cc6161408889a31055093e40b87cd089e164c813800708ca119c812902f09be4a5c2f5864f1156149c32986ed0b0e0dec90490f0848b40ac11d90290b26113c003800d1de200ec03187390fea11e420a933f0a8240ac814800d1de2001c01d80630e5e205c3e68593089e36241f3902509be22ac1e885890b0e0df40c68d3e847f00347788191032a1c3c7cf423b87e240ac0068ef10076001c81180630e5e1f344948ba0843b0f8c81241f98bc207e2030c44d083a0182100c00d1de2001c26e84f9154e3cea0f8c00d1de23dd4063800720464a344458bc52051074e0068ef101da116400384df1e6e1504213902312525944924411187ce0fb408841a7aeba476c9984111801a3bc40d38f3b01d6408c814902b01a604420d3cbbd0322408c8148591000e3854bae87390fea4cc481390570c0217dc01240df87d640a204fc03f24cd003e3b987332eb9003604f9023001e3ab40b38f9f02c23dd40bd800d0b22001c01f80cf1366069204fc00f1d5a059c7cf81611eea05ec006809f07c6) (q (ReplayFast.packedGroup 6 0x88451a424f849e09d630e8a3b021e186451a424f84ea28d451c824f04ef1054110427594721c0c846810f147627fc128c6151d2e28da127ca2d145e178c381908d146628ac68e8473104a26a43fc8a372d02184451a41af873216c44668e8d105e2af2003c7030cfe17340038a330a560e4c30a8623146d001e0038a310ae6514c11d40078b9a14bc36187030cfe129444a855f255246c41c98623146e0f7400389d70b89046e9e98250821f043c0d7811b049e28f208dc6e9023606be31f82751472233c51e918d10c606bc5188855038628b45158b8f073256eca1482d3290506be13a8a39119e28f48c68861214a0ac40d7864d214e53b41919187146506be2e682751472233c51e918d10d620a444a92e725a64b9c236923f056218fc44a92f30336038c2cf921b1466089c0d791c884eb09d451e967f028a28dc32689ff0d9a56545b2858e84eb09dc44a810f231a18fc13a83550012289c1488a31038628ac34f85c9145a061cb0f4291a31a21848528863101e15cca76951128e2193451b8303238a4afa13ac6e904e909de51982910dd209dc51585cd27a6015451e81d903e61b2c9a98979073228b2148c2910012289c18d8b5f14210a46374827784a228f413ac10f0237046cbd142558a2a22c48d38571094211c423b84f11d250946514945f049f4664bd1410f914e28a45088009021d046e51d8a290222093c515811b146e4f7c1cc8a2d125e094208dc22d2db2193408d425194764f7ca388393073234f43cc8a2c849f26ec853947114624634326857310c2227c4438a33214a28dc357927729be28e2122d73f1fe508ee30a8a3681e308ec51786cf145628ccb1186eb0b9221a40788b5a847f28ac449886b105208ec51991cd01e244fcb1181a7182108ee08086c50bbe5ae211cc64f0c2228da110d5f11455087689191b529990806b9d8ed683e3448c20941e18dce5b820eed5d9168a2f1c0ef8c46808727d402141db8812190c2b087010d6252620e9c2ed22a506a6850889e834f15b4b9e415d835250449e981a9277a31440d386c52d7605720d4c1a7004e0024b10415d834e16f431d81a91862057460b8c3b27d2069488641c9a38604020abc5bd028607b40f78157082200d20d4c5632632069e0e481a917ea310c0d38c2502ba305c288947510c61fe4ab18c0718620c7c2a58b5c8353069c612815d182e0d540d48c3b039248443aa41c982ba305c0d38c250a22310ca3a88630ff2558c0e18c068353069c612815d182e1444621947510c61fe4ab18c07090e3f820d3c1a9189255f462181a71876057460b81a9189216c4431882f0c12301c2b384870a62169a0d4c1a71876310c0ae8c170dd20f7429881a900ee28e428f88f70de2301c43187f9101e562c0e941a982ba305c51c88f7180e06d486241a7834e0724621815d182e1a7c6038c492afa218c40787f900122f8418d81a916b9074e0758c308353057460b851b035107260e48c428353074c0ae8c170a3606a20e4cbf502ba305c34f8c07189255f4431880f0ff2146c5e693bb07260c7c0d48b5c834f069c0ae8c170a36310c34f86f1180e218c3fc81c903a70e4c5e693ba8393057460b851b18861bc4431880f0ff21ba434f8c0700ee06a6075809325f230c20d3c15d182e146c621869f0de2301c0ae8c170c7a59fc2e18c51034a2f3461841a5893a2e5a0aec15d192a310a0aec56d156e1b1c0ae85cd00aa24ac0f941878dce12942b686c70a5a445c1ef89d702261b5a0aec15d184a1e64371839327be31220aecbf502ba30ec51c81a1127230c42539323282105760c393f902ba52ac0c3850d0aca24c44eb415d82ba518c9fc818682bb31240c38c4327be0e4c0ae418791f2310c0d28bf5030e3144ab493ec830f061c61884a7034e16bc2d88c490dca4b4416396d4834f4ecc85841a580121b1ca1596bb16b9061e2b286c7034a31444c18c43221a069ca158186834f218c41782c716d208e461241a58aca4f4c5fa86c7063e061e4958b5c82bb14ac9fc41478d9e22c4a2c846d07f24392099c3492f45046e51d90a702230c8c19288f3144d043e18d8a2681f70c5c4dd8a2681e30a7c4ff40ed8a3a1a82075c49d28d5037e36688210be5027e1e385b70be1026e0468262812f025ca258cd0812f5a245cc96c12e3902562b1905c810311349f54077857207ccb10804d00ee0c8404082ff1fb9020614e829b159901de03b8b872c4243f40268ab503e60ae417f8fdd053e28845a68b7f11ce1484888810d0de251ec7f7810b0212218c2da85b307ea5d547f6847321c501de5c3804d156a07cc15c807701020bfc7ee8fef173e147c510408180ee07cc5c3962121fa013455a82b905fe3f747f7829f14422d3428c911123724f0a03bc04d2c422e1c0f985370a1a1bc44318ab5057255d429882ff1fba0a7c9e18a211f462d32026d621203a013414f8ab4809b407418e8ab521fa013403b80490a6229bc0f088df170e43f4b10804d0a1a1bc443487290d0a21b43e0886b1052532c80e82b908ee14b417f89f5140a068474c8f8d0c3e0fb41af818d0bca412c13e8330809b01dcb1090fd170e0204024804d13ba1b2ca8a95d8809b2e1cb1090fd00ee020455a81e111c2012404a8a6f0ad23a3caec934d0c9e193498b85c32aae29bc80e90fd2c422e1c0f982b90099) (ReplayFast.packedGroup 6 0x61e08e88692af9047618a80bb987a19fc17681592d8202ec61c967f187e184461b811d030d02ee17681590bca1b3410980bb186d0c5646183150c3630da18acc0110660bb49c08615012e2bcc61c42edaa920cbc6008343012e0c5461b839905da30e42e18159065230ec5f78887028619341fc8ad7053e1a14a5d884f03b21f8cb4a875c8687181c0ac40eb8ff2203c075432f85da30e4197864d0ce60ca461d8bef02b25524af8809300b208b461b8ad7242e076414f950d14310cbe1768c3902b2227caa4432982b20bb461c866b2a910bb60ac83431876191419782ed187a30fc19490a70c9a55240ac8921058e08b48f58887264230dc35d86af0d6a56540ec826502a2023436b43438bca0cbc1768c3d2c6a21848528c3f0652537a197c2ed187e187461d8bef15ae214c194c159064623cc911431582b2009caa442ed82b24664aa4415985f256ca05dc10b0dda218485288690e52218c3fc8c3b0c921b14490891f18724f4c61f951129be193c0c6832913be57f406c844f22da459c2de81c903da07bc4468c2b243215fc9ac920713b21e64a5b830329e2025c608815905ba0f5405d8f7e842730e417681450c9a16c436688cf15ae30ec4ef80df04265652176cc392c6a21a4394959503b21ba41768393030e0c540498f67225230ea18ac5cd14dd047608e8b5700120c6c085411da31a21848528863101e1fe437489210012184c2e1811d18560c54585832f183e580432694a1247e4b0a197c6c7094a0e4488e4315812e30440754187987a30049e98c3f231a218c4078315030e0cba18acc3d062a30e4a859594862b30f460f86cf0dda21848528c0128da025c004967f05f2042c61f83151856486425084bb0e15061e4908186865f30f41978096823b30f48c688690e52218c61d8315012e0474600832f982256ea08ec40923ba3e5c08e43158c7e4b1a184c0552ba207da17cc00903450bb69ef8c3c85cb0f7436385c7057f1294950429793ae1b0214ac0c1082509de5e78b46849f0a6c14e8b0882172f6c085861d194e184c30c8ca315da5bdc650410b8216329c127861b1941093e0858ca717b65cac62e82fd27022bb430a9387012e29240f194f710b2322a085cbdb049e09dc5ed856d15da042c88b973d020e53e4650410b84ee2bb4524856d09722f6c4aa89571916428c431882f052a041c0858109052e3284190879d03c62db42d785b50b665d54a7b863f0726438c4939455082a2c2c3388055038e3f6214bc56d12ae0ed41d691f928aa088425594f103450a5613b8aed0ada1b1c5ed94f9194223440d14277994a025c5ed8a491786043437881a310c621a43fc860b0e5223243d5839303b23d9c02a42759e0e1bdc78d425197b6093e18e8c5c8047193c9a6401b80465d5c9d791930dc2006c4c540cd819a162a011c9330dc24ebc33a8022847f031c99d923c84771b1c49542398cee24f2045c53b011603c43038321144508861dd810081170884004808b211e508a110d08f011646ba0a3c31d14bd04ce54490b281f70c84078408b811614dc078831914920024ad4408b8a1a04cc0458c950de2218c41780f1063203ec07883210c0e287a07dd2d7149a0c740048a608117143437881d9039203c4045831d06420c6452f8a1f090a292a045c1d901e2078c07d94db01e20c84434872900120c7450a949701160a4c8e68a5481f704cc07d850d15524f6c431882f028e2a942d8967b01e1051e28680fb02662aa49ed852d151619fc29b8a0f028e29c432e965b0b91051e5c98147152504ce28682210d9e1bac43487290b8603ec33f853701e204cc1908a250632294c443864d0d062adc32e4133916e59fc099422181f614b454580f1064259fc50d86412f45073618e80f082370bfc0e640fb8d9614343758861214a3ef443588290e06046c29b852d01f622845348b9315021cb443a859d21b2195c1ac80d71d0602943ba912e81f7143436586eb10c2429408d867f2c9608845c98a6d0b8603ec3728a5525a20c5c1638a408443143436586eb10c24294afd86570c9a592c431880f023608e412a8221151d08e6afd865704aa29aa110d4050b86528431e86e51d02083c96183f50779046e296850d08e61b2c37590d910d221ac2ba8729105222848e6835d227d03ee004853706aa046c07d91ae82370024b3840fb8a1a03ec1a94111863203c207dc5c90de103c608d800784ea28e40038a3b021e28d407d811101e103ee110800781f609d451c8a3d047208ec519861b146a001c2368538847708e407d8275147228f411d8a2b08e6001c13b423b81f6446c11cc9ff04ea28e451e861b146a08e48468250847308e4236853901f508e613b89ff01f609d451c8a3d0c2a28dc74b8d7d1a7a42341c98cb68223043c51a81a701f708e451a810f147609d451c8a3d13fe03ec30a8a370da2193c4da87950e1228444098111145103ee11c8a35021e28ec51680fb14560e6413a8a39147a28cc2398d7d047508e64ff8275147208fc514829f147a186c51d8239269908fe1278851047d093e11f850d147620c4608423f8c3628f451d86cb0dd603ec4348729147609d411f8a3881f7088451e80fb29ce093a13bc61b146903ee13a8a3904ee28d41108a3d13fe18f4a918a33052228a407d8a310ae60942148c535221d088620a8a3b021e)))) (q (q (ReplayFast.packedGroup 6 0x3e0c5eb409f848208d404f800906420be4957869f2a7d090611a809f00120904190918d05f2218c435831b255e146c407898910520e4c31e8bcd21522f62120c09f033b0024047823516e9027e18f808f0642047411a8bf917d2463404f84f713760b1c8af409fab6655d434f959a811f0c8404f84130de221ac41488690e52109c38182350dd20c7c484808f2b361a7c5f486c70ada37841b48753227e23048e6977304e2407c0ce819f04821d3caca881c811f0c7c485823509ee1bc443487290dd21b8498983492be657d41b4823102a20b9c2368fc1011e3bbcaba42e7ad1a1a0a047c56f0c7a5e94223808f05cd104e209809e884f027c190842708261bc2213c6e90642233c1b481450c9a21a439496572cfe109caca8ada884f051432683210dd2233c1b488690e52090434244138a4203c2205cc190a26309a200cdc11b721a046e343fd890e416a19dc33b218502d603c807b016602d493843fb874e07da1f7d1bd04cd0446015802902210e9e019863f0b960e9a1dcc07903850e9e11581c285cf01ec79041c38c62470431a4111ac2e00d2002c1110009029e05382e72eea572c482831d0385029e17380b5016602c405381450c2218644f242e7874e1db4ab38349067e0e9c17385c109ed0b9eab386c50b7a0b9c37084ad24c6142a173d56706a20d3c1a482e700960ee4245915885cf559c9ac85bf05ce52da1dcc01f03de08cc9c843a78bc2186c1d883ef27a604041dc83a7170e31945998c7887df0d2436285db09620e9c19f861b29ea0ec40808c6487cb014c1fb43e383560dba1eacdbb0e0105ae0b58370878b532495343bd838a497a1ddd039042e418a1d6c595231d0ea676383a181e20dfe18c80148613078c1cc82d70f5a1ebc419892285cb0c6464741c18382012461041c183c6070214bd4d126810a1e10a8ff0850b0e64b328b6684ab145c144420593621c520e1d5cb128107060ef8ba681f70a1487b409f86420472045c6ff2b8500561bc80151496001407881e301f6095428686c30c7e230ca14929f1482291cb338a42802b00543078004802b001452680150c3a293a00ac255040a042c0e18a53000a00542ba8535148900560e18a530c9e1b4412a850d040a042c00288992a2221e443d887d10fe1fe4401883d0e5220a43a9808b0a6a290c52291330b3a126c86a809f13a2011cb5685b90f0e17cc0e0801484ab00140e6910f147d081600286c301e20c842b4892b1425070e0e1810b000a14f40e1810b10625e8a0e1c0050c3a03ec52781c3149a0014361863f2d7e4a7c5208a4308e6186c52583992cba0a1a0e1c615000b070c527837f14a629441d083ad0c9a193c52685c30dca5e840028a43040a291c3ef92d105920c22102c00514860b94522837f04aa294a002c1c3149e0dfc52983ad0c9e29342e1864d0742292c1d48863101e1fe41728a4514a2081452087df000a291c1fc857f253109562bf8a5107522184852837f14a6444c19181c3149e0eb43278a4d0b86195c326880110c6203c1728a450d96226c25082550216022c14b83bb07790a5e2b286c70dca0a5a1dec98701160edc1ed92928777577c1e2920a875b0eec1d08a4b075221a439481c3149e29441bf8a530d964d4c1d68a132cae0de21ddc1c3149e29441d488690e520e84525868308da0dfc5298861214a0b945229601148e57ec085839321c229045c7879714850eb652881c3149e0ea41bf8a5310c242941728a452c02291c43487290d0a0a4c0ec8aac87430ea443090a50386293c1728a4506fe294c3088a4d2c960e1e4c1810a8387186407d97a11496070c1d488630ff20b945228a5112f2290c1028b5f1481070ebd082b10c8a292c1d48861214a0b94522837f14a629440858d25108e291c0e1885514822e3c52140fb81f6284a172c2e514960e1c1d488690e520e8452082e514960dfc52983ad02161d4c327861114990eb6172898314950ea61bf8a53231a29421d0c2e5149616f488d8a430c8e0dfc5298a51231a0e8408581a5179a291a1d0c2e5215a292a172ca5106fe294c07883211426463443183a114820b54521856d0d8e29441bf8a53231a21a4394889b12f237840858a4f08e61d4cafe864d05ca29321d0d7a314a20dfc52980f10642284c8c688632236024c32580f1105e290c1bc81e30e9a12f4083954d2576042a1c8c5691d1d0e3614f91cc86ff0dfc2fa97a286ff03c41bf8a4b071a0c84b628a12871b2944692810b06fe292c5228a7d01e20c74af88a410b920e1e30c8a4e86ff2944078837f01e20c843038a1286ff29143678a431372126c37788630ff2081452083211426024c325854b2a9a291c00d810a86fb534c472965686f703c40f1837981e20c64500831d0012280a05bc4a10afe514ca888879105e203c05b88cc813f1b5404f43778c7e4f721a9c6b506a50dce0c1924e86d305746274307832e0c1a1aed3af0db90d6e35b871686b35d44a7043538d5e2e521a1c2db2a090ca62e189c480c30114030431591fe00244e442ed807a2454a6a4213823a06be18c810a823b061c61e82ed035e04741098c36823b047430c8c3a835f04743098c3a830f047430e8c3a823b047461c86150175047608e887d05da05640c38c3701765ba417e93d327024e1c61f8097183e54440d7857f1a45061e0c3861b1879) (q (ReplayFast.packedGroup 6 0x203c0c3806f049226ec1c7815680df01cc037880f25aa265c4868319012a250a0abc34d030d01b60c3831b030e0c7c47488df00e601bc407843480d701b419b807300de203c1c892d5082a01ac0388101139602540b2406b882a061c18e880f030e01ac4928429062e055c481431b863e23b2036c7e300da203c0c3831712920c6c0c3831f012a23b21c8c187063a244a1c7c31d030d0cde0c3831f063a237a18dc18704930c7421441fb83c60c520c3c07103f61bb403881870d961b3415982492cfe24ea124c319030e01c436682b30d960024b3f896a83f7061c431838f03f60cdc124843310aa0c6c1c8443388660024aae86390fc650a4358806d087a0c649928942887b4c94486406d80e601b44df443382ca1caca75424990c60924004843284931b1c431880f00de01cc31c8009119e3c64124894f12d64c340854433901e01bc039842908660c6421e4433901e252418c8428866f01c4374800912c20c641b441fb83f60cdc431424990c60c6408e8249101e01bc039893b261a50a448c4337866e110418c84328883238c1908902866f1924407806f00e64a7c19b84290632252421ed2d5129d10a60378073085110d618c92d511c626ec478442992264b5448c438f830e0e3c18dc32100120c6c481438f830e0e440048863071e18fc214929f063201c440787e300de01cc036894925aa253c2b1843d02164b7428d8435128510f618c807300de203c96a894f2d761ac499282d5128510a6431838f00e2203c03780730c0e244c96a8919087a5aec3589325121a23dc214443d80e601bc407891325aa24642b187e300e201b408e92dd0a36243421ac989012610241c992b0885301c4002c6e900090e4600488e30632237a1c7c38f07220024481842908670c6c46f442990c61f8c039806d2d8a047496e95f112190e46431838f001218ec18c87e30d8a57c4b5c894325ca042a1c7c925063200244ac418792121f941c7898d00e20e4443090a50852265423d88f30646429ca6f81868853466423d439180e201ac378918d0dda14344ca86cf12ee0e4430389810a3625c21c7c909071e15a403586390642239c4958fcb0d5e5e2423d8ed724664bbc0438346871f2604038838f130a023c4738909063224fc1639313012a4bbc4ca897b064654021c7c909063224fc01387e4860f08b431f932125de154419193b10c65061e5ce82b280e301c449a842900e20c744c84071885210d403840a1821a025a038c07101420c7c3f288de814301c43f2890880e310cc4618461088210f405086c300da01c4235822d1d3a3adc18381870db60e3a0c3c0a100da000c038845f28023ad40bb8e9f0b2e15b404b88a9021a061a235c0a1087a11843ae802712fe189ca814461814201b40398071045a3aca220c43d01421d741d38027259910f604a843281430284219c8f512120d3618b890282cb256418c8924814302840b28087011a01ac128d321045a0b3c188834d047102860b28439014210f44b540a1814219147a0871904a211ac411847108f615cc18b89491d322262050c165012610cc22080a104a201cc036846b0fc21182050c165010e02340508981063a061a050c06b00de01c4990863f288608b435e82cf12963ddc18880a11ed6165c7bc4441888210e616393208867059423b8563090210cc4c68095087110ce049806f00e2025423d843315323dda219c473086512064a5855888f724fc18c890888ef02541284461a5ba1182235c46b08e325ec18b894e88d720340378073261a550a232c32902851186219896c88ab0c7449d425193020c5c128444b810e02340498095029a0544116949703520e9c19490ba8883263421cc31712c110ce18b894282cb0594b7444298852204c21944358e56135a219c42900d610d421c89352d761abc2199265087718fc1168bca886b24d4214831912ca10d4b5d86b325dd10a6214843b088222e4214843b0882274c49a8455089626b222ac10d0a3a441a225c43b0852110449a860708691106220844b08aa0c64887853b054a252222ad10f0a76244a225c44b08aa230c4864455a21e1434039806f21e6186c492444b80e601bc96a88110ff658fc18c82a51131110648c8319054a253a21dc9e1030e0c64152810a885310a421d443d863224ea21dc93500d610ec2598155064223f4116848526423a740258d72887710cc49a4439926a10d619088fc88670c644b2442d8bfe5c02214c6c30e5650a20bdc17b03023e12213d3a7016900d635d84ab094e12a41d38781161600d2209c31917d10ebe18c8bea85f3068407842e78d3e047215fc63f012a33042b981a50d7a5a82120c563155a3514446419d96ee2d3a0acc63f00ed023e04f808f046a05640048b7482b3023cb89809f82b2027c02a82350b9a07ca04fc1590642027c11a800905f2067418d8bd90ae608d4433856b231a21ac4148863101e1b1c3db863d1bc250aca8e8bdf22360ebc6ac961f09323e720cecb93013d056618f815906360c845e84159813e023c00c8159033a00cc15f419d82b2023c00c809f033a04540898f38833b027c8858159811e027c4978321243251c41919415046a027c190811d125e0504b1492db2b61027e0478159046a56ac0ac809f0642047411a831f2c523e0caba4159813e08d41aa819d0642056418d8009255e) (ReplayFast.packedGroup 6 0x25a27fcc710632300a27ed4d100a911161c28444815706c405593ad0c7e0aa404383ef048113ee9d591ce892b551408e44418f56043400a435d860e338c18e8c22860f308c18c8009191d09fe18e81a3860e335c2208cbd0826336405388690e5259ac06f8cd50346025c3a9864d17d20c6444f8c568347068c666830719ae104c66c80a710d21ca4b3580df19aa25cc24a8cdb0cf646641ae867904fd12565f4966b092a333c04a971e892b104c66c80a710c24294b00849529e5068e5f4830719ae104c66c80a710d21ca418c94f312c6336c24a934d0d06429c432826f01b2113c0c681a2892b59ac06f8b9d19a9110622095f119a511065f4841319b2029c431882f2cd60c6462b809308820e4c2ec81d90eb911061838cd70826336405388690e5259ac06f8cd5287611b45ce86828827037c30a8cd481bf55d406f849519a50cde163832d86464bba0d1c5170659037e06f8cdb17d20c845bc91992e3d037e1838cd70b9a179438181a301be0cdc57d41a3860e335c368864f26c226d457d40df860e335c32780df03461a0a06fc30719ae193c06f86850347213c4178be92ad62bea06fc44f031a09bc06c84410f76104c19640238c9e1c0c2d881a301be54740119595214e21a4a6a88390e521e0ca3b95fd089a036423b430795f613ec66984fd060d13eeaba8495804e53ca183d575092a335427f8cd90d8616c427d809717d2174c41690a50632315c163931311e651bc66d83230da2473c1838cce89ff1254aca8cd489f713ec57d44fd83c62fa227dc4fb19b21864669849519aa5bdc5f444fbaaea191426b449597d25c84335957286b7448c96784b685cb54c45e942538cde0b1c1a4835b264d029e12986ed0d9e029c0d186cd184659fc12442538346029c37686cf06420b94b3f831d0632094a172c3210346029c37686cd0d9e2ea48cc82e484a72dec8cc8c5884932facb14831723322f5a0d1c6f1231a029c53f918d014e1bc48cb80a7231a1bb43678c29064225e45d640a78dda1b348c682490c0e029c8ae93470492029c86b915d0c0e12948c6825302521b1c8ab8b74814f0924303918d014e125427d84fd0b7657840d144fb814e092430386f1231a148427d8a25011e2a9227dc611092b029c37886ed0d9a463427f40a7892a092430380a72236024224ac0a70492181c24a86e900ed092637884fb1e2a148c378850d0491149e0f793cb0201148e8c684fb0de2148c28f95368a47463460d918d09f654ba28bc7bb088113ee27d86f1231a1ba42fa8aae89f716343784495892a13ec37686f1231a18e43098f190d9a354a24ac4fb092a1bc227dc4fb27a61bc437686cd231a184c27fcd8d0a422aa227ecd8b011e2efa27dc4fb211e1bc437686cd0c260c7479544fba11e295c37844958dc219b428686670c724a0c38d8b71092a26c42b4920489eb11c4a45406b80d649fa273c06b13e5136603590e2899f01ac8a0433180d60cc2266c06b142d12fe0359018897b01aca1944bb80d64942051c06b014512ce0359804894701ac4ea449780d6477a245c06b284d120603591d488f701ac32c447780d64da2238c06b0e3911ae0358750814b01ac052446180d620aa22ac06b22d91106035874e887b01ac38f443580d61d1a219c06b0f3d0d36035912a84ef0d34726424f84ee093c5c4829f15910e4622c8390885353a4108424d9e9225ba0b5c24d02d50c261cc81e306121a9c35485d72a3e2d9a202d6d711390d7e68193c119b50be6381811a835b54d4616411b87ae046c17c88cf03590be60d682f918620c840b28bb4865f002417ccc3104770c6464d41b3aa822f620d6c1ad2a8254ea0d6d5b7110254cc618411b87ae06cc08d8027035a4f4caa0411b87ae10140d9832f27a606b411295410ad208ec2b493b70dbe046a114c0ad015e3732112d3d3035a54d49e981ad08520d7c112831d18b50896112831d19821a7c3038cce844b57cc11282292bea0b1c1a4961905f10d7e9e995a703590cbe0d983d7035a10141af832e88530c640d6435f82ca3b7a197c3d7080a5a6a17cd6a702a224b20d9c3d703660c840d641b387ae06ccadf81ac83670f5c0d6800906320c845b541ad880a30cc56a93d317da0a7c0d68bff036604742d189dd08da2ffc619856901e23a4460788f7185a5b1cad841b397da11ccb2d95b10a36181c60741ada7a630cc0d681b30de229f428d8c1d2236303a0d9cbed15aa0be443687c110d21ca45f6829f06be0c5cad8832317b21df434241ad98662b549e98bed053e246c19785a30dda21b43e08429033606b40d9835f062e56c41918bc117b110a69e9832f090e19fc1fe8537268642b403b4405880a10a419f8bec88530d54ad891992aa1101618e8405067f0cfca6c4405863255a462d43d7986a33d418c8009193d0e461c8845d089e422a1c8d08908a242421c7d3410d8e3cc211eceb111ae08f47ee434d85a636ea19cc61f0bc20fda19bccd319b63a5c66a431b981e0aceaaa831d0012333a124c569276e3a3a0c3cdc3026e36ca0b2c339045a22b20abc22d217101ce078837f039a002453240718ade18f4af893c5117e5e244ad406f81d62b1c412930480d701bc038806b10c61bb43668179056501be038806b10c6061c8c6845480d70cdc303806a80db18f420283d70c5d01ae1c8806b00da))) (q (ReplayFast.packedGroup 6 0x82c36286c70036015402482c1041e077c15681dc85831b0c363850d07fa13ca156c6cb0d8a1b1c56c9169163d077e36286c70036077436581df141a0c848c883192bc610945a541df9562546404740498d86075c0ca82ff00aa1b1c00d806b04160d5436281df1cf6083c0ee82c100920ab450242c186aa01ac36286c71842304c156cf8304f3546408e41df814e218c3fc86c70d8a078c0ef8d35041e283408690fb06322ec421282c0841f35fc97a8df303f604d46ed420b8d8a1b0c363807301e20de4021805503c6077c6bf80931a6a35720cac06b0d8a1b0c3638de9032a033c03980f106f2006c6ff934b03c61cd469a8aa50eea3a0ca3f41d78dfa1b1c50e8d7a832b06540eb41fb8dfa1b1c82c8d12832b37a437e86c70df607ec09c81951a260f520ebcde90dfa1bec0fd813900ae0f520bec1b52716075a095cde30dfa1b1c1078195024e5982040c20f0272015c6da406b855a01ac2f284dd0d5a1acc363812b02fa04a404082f306ce0ccc27c83f307ea09e4067820b040e00f470d8e231c32387c962845925724a7409c8da32cbe36da13ccde51bde37ac6fa8df11bda09e40c6845901a653041a0c7d708d5082e19982ad0d6604ac356808105e601ac0be84f907ea0fcc1b385e509ba1bf436386fb041602746bd420b9bf238347028e011c06382422c827904165302199c06b0d620ccca90433d86b20152199c3dd00d5082e3eb848a81030ab4199836506c205f409480811bd2137437e86c30d8e393413b813d2cbe01cc2ae820a81030ab41b0817d1c9e13e472383651bd2033c095800100d6179437d83f307ea081c7228e4b1bfe165c04e80811b4d05f609582ad00d61ab435982f706c25bba095c2ad00d6179426e86b30d6217fc302812b02fa3a1419e81fb06c20d046f78df71b9237ac13e818907e60fd46f68df101a60cc21a0c0cf026a375c6ef8dd308b609f40bf918108a9083e36286c7027204d46d982971b9507ee0fd8dd082fb0bac15682e300d6181472385ff1ca2390c1aa85e509ba4a5c3e987b92006393a095c06b041e0a040fe82ad05261b14361817d025604a403980f106f20b340f181d9008622bc496805482fb07f414986c302fa0b360398379233a029a0bec6b3055a0cf40be82cc867b0d9c1b288b2859b01ac30285ff055a179426e8de91bde37dc6e483611bd60624301417d80d618142ff82ad09ba033c0be8dd11bae377c1b0845b1ba605fc13e874a82fb033c01e84dd02fa048ea62812285831b145b78aef03be2f7215bd13d1da90ab635686b30d860ab414182812dc10ab615b97892aee43bc36281f30dfa1b0c17f952b1bd240741568042856f4f1c03586c50d8601dca868ff3046a179426e86c30d8e0f7417f97931bd2392c723844d2442216c1e88e451ba21f3c094873d2dda0104bc0406b8d8a1b0c035861e856b0fd41f983ed1c8e392c9a88e4483f704d46f4409f8d8607ec1b4406b80d61b0cbc486fd0d8a07cca9582ff0086407404f80e101ca37a4156c1a10b5629ba04fc6af0df65cfc15b406b8d5e0ad403589a5068101ae36186c52f1207cc15682c10cfe0a4c03583bf1bf237fc9b883611bc6380413c8e0d09462a42035d78905821b140f982ad0cfe0a4c0488415013e37e45488dff0d22034c9b883611c1e378c700827b00d5027ebc486c50d8e0774166809f141a564204fc2cd05821ab4359835b05e6000419e8365013d0d6ebc486c50086147c15682c10d5a1acc9b8836105f604ac04f8de51c421a6c2988e1f1952388a04fd7890d8a010c28f809106aa08541ad8865224a063413c94b3091a1e1404f87b9116a2ac21adc215007a09eca3c878922921f5c39784dd0dfa1bec34d9307131e4db4be783d91cc90b36bc486c500861b1c5cd851f0d96024420a82ad058219fc35686b3059a4dc41b082fb02560d6c02f82150d361a4470b8de51c4a387c13e806b82fe01aa1adc6c52f1202444698ad9131e46442018b34859b1b1435686b305e60bdc0008e4d064613e410a90a71c8e17b459f42c1a7061abc37d978e84a7089cb9f921680df14742b9806e84a3021c04688f3058e0d1c990926502a21942038c22d00e1092624e857325d6468a121c43b0b864992065c0cb04860a8a11cd3d3282508969e986e923324c4c03b41e1a1ce23eca4241d580f201ec94240eb859a4bea036c075010e02341288151029a08e200dc01b00da03ac98988dd0c324f4c17240eb80da4c4c291406da7a61ba4075919900ee57cc117894d233257d4163834927a61ba437086c50b7a0754036810104a64ddc0f0835a80db18ec2de86c52be608c4afa8151058e5a9cae586e10ade0eac78f806d01860224b178d7a81d70b04af893d329e60b0437493d3092a0da427b801b023a146c31e80a710c64f4c04980eb1f1608945e68248892b0b0400d93d30c7a12540ec83190216146c05388690e524cac27b94111aaa3e3224ac0a710c620bc24a932b09ee174c049944485834f4c11493d30036125437080a710d21ca49e982c128210b96109932b29e61a7c114c2e5063a315200dc52b003615a49db401ba332464c00d822916e114aeab48523a7a613da1ffc3ff21a905e66888d1e828b05e40a2423d9d6208f49568eb8828b0cfc0a288cf0c3d05160d8814503565372290cc6906322fea28bcd7901d6) (q (ReplayFast.packedGroup 6 0x5f2030c60500c2020c02680cd0bfe1b0c362807706aa07cc2f283f30196034c3408e0f1cf2086401e83bf01c239ac28892c481c31b1c5068ad081a71ab43588315043237fc70580d305c6141a069c6c30d8e34da065ce751cca38241388219007a0ad439787370f9a1e9c8c580cb1cda5d946d640cd8d861b14302806100ee0d540f980830bca01342ff80cd02923992066c12b0092013454b85e5019a39ac7318e0f228e480415a40cd8d8609c43408369062a08647028e03228e1f543d38321054d0186041804d0d8a018473285ff1cd61a0418a82191c8e381407083bd05be0b8c72d8dab1caa375c20e8189092d01862ff82350106179402686c501a605240308e63007e451c3e787d70e7a1ce495382b51b620ef470740618092013454b80830bca1b143408315043203346ff8e45077a01846d340cd846a1a0436282df05c603346e58dd5077a01846cf40cd84e2113436281951c02033472983bd286e36a20cac68104e21134bde84be8293012454b8e751cba09c41988e4b05be0b8c72b81891bb1034e02486fb01c2099cbb280d31c1239b401e93e70569034e0698e0f1cde00f415a920123c1034e1388681062a08647038dff22de0b7c1718e010312372a041c5e5009a012471d86050bfe034c71b8e410106369471882df05c638cc6e7827d03120cc48b781951c69020e0248e3b01a6077c6fe803d0dfa1b1436186fb00fa099c03b83bf00aa105422383f31c7a091c04193890e7e14640a441df80921b1436180e10f1e0ef40f98e35006e369411a83c4832b5d9471c40e180a61e3a033c00900ed01361fa86af0df6083c07086c50d86013470583eb0412187a026c19501c2012413c83eb07e204ac026820b03be07d439780671bfa51cc6fc406780920ad4709821500cd07d602487cd22920ab40fd82192eda07d470842ad809237f46fc8dfb042e458a105c2b70e5e1f348a482ad0092082c0fdce371c2638d41ba821503f5082e10c976d041638644948e22809b03840ca827907d60fc4095804d05be077c15b872f0f9a391c72289291c9d0ade02492671bce0ad46f141df81c6273a026c28d07e2012437d8261009a1cbc0ef926700921bf436286c30df60ad46f3819313560efc19e8076856b0864379404d80921bec13083f10f9a0ab40268e2b1c5a24a471742ad9c0a380c4948e0c809b1f34024804d1c6e38d4a6084e505d6373a026c6c50d860864068826b046e019439b87a705460d5402642798bca061a107c45f08c618ba105c0491c6e5db470d419587ea061c2f280e100920fac0ca8dfd1c0a382c1f8812b1c060dd40ef872f0f9a45248c583cd1c0e116c70785ff1bf2085c8b1862b1bf5077e0248dfd01a251cc0318df9026e37fc1718dca83af063422c8341125106561f581870bca012401e81951c6e395410c80d104de019439791492eda386c2ff8e6b03ae39a20cac3f1007a061c1f58209009206547298e3504de08640688e61031a077a0cac03d0bca01241ba820b1c66083c10a8e311c2617fc720845b079a1f5c39c92671bce09e40ca81671b720b4c26f8e3e84f309f4024833103120b8c6e7420f807a179402480670e5e1f348a483cd03f6116c70985ff1c81019e024806524ce019c0ca8de70276059c6dc420b86ea00f42f2846d0d5a1b0c363821901a20c54032872f0f9a452449483cd079e116c27190df03f6388c2ff871315ce2d22104c5e5009238f473383f1007a08640688e5f00ca0dd439787cd22920f3422d8e790bfe38840fdc1bb2815077e22c848083af063422e8480832b012406880c71b49061e36286c30c3d03860ca83eb01c105f690d81f281c31b1436186c707ea534430f85e501c24d0408c96f502fa061c3e88dc482fb04c43e897971ced038636286c7052e1b0c36280e10c3e17940eb8dbd1b6600fc0248db905c605f46db41d78d861b14070861f29a20fd402486b105fe075c170836f0322560c09641d79bb604ec078800906fd073636286c7052d03860708e45032b014c02486c50d8e1bec0f98c7d25820f0c21b83ee81c3012436286af0d5a1b0c718803f0c3e0fac1fa85e51c8e393407080010c1a085ca398ee30e5e114c8a48e4922c618ac71440e1809238c406886fd0df60a3c0708e5107aa116c09d92b882fb085c136820928e504ae01f803d1c050386027878e819b4ae4729409f9a82353a035c6c50d861b1c090927b0baa078c6a08d6c809301ac0244081807a0fb41fa83f3056a391c7258e451c9e13ac06983751ba211ec074946080d70204070806b0d860adc17f81b7230639440668da7143a54ac04f8e4d07da0fd47238e4b01a64f54000828121de5e249e3409f8d8a1b0c363809f00e603c41bc81e31a69033636182ff0d8e03347268a59013e0732066c59107da0fd41f993b91c960334722409f8dfa1bec09b813b1ba24adc1ea408180d61b0c363836702f901260eb806b05261ab435986c3032a0bfc1aa83610092378c700817f01020b344f581fd00760bec0fd8db48103378c095808080931b0c0eb819505fe01ac363820b0092027c0ef82ad0815027e36181d7032a0bfc3628049077e01ac105820f0d8a1b0c1df978905fe077c04f82930d8e0ab460c8c092b76213c8e68278855b1b0c0f18ac483bf1b143618c4506320024657404980d6075c361819505fe) (ReplayFast.packedGroup 6 0x9bc42187b5042e032a040c049152e013406d867f0dfa1b0c363853f0b2216ac0408dd11b9e37646ee82ff089e0d8c23e8dd30fd609bc05140818d861b1c29f804d0092184c37d869d0d8a518401794d12e0203340da82ff2a56020400040db82321ab4358850b01a6013402486fb0d3a1b1409581d9271a07cc63e828f046a05f406d8149030e199c02486fb0d3a19a435790cd0d5a1acc36186b11e5e210cb93928f0cc218acb6141878c9a1b1435986c70036061c6108d6f063244941968c8c830f5654332835c82931b0c0698049009a19fc36286c71ce638fc7348e2304da113410b84910f522cb45988b190bde245a06dc049009a1bec34e86c5025631f40be81f3046a0a3c069864d0cfe1b0c36380db1ce638fc7348e2304da113410b84910f52184c0c385e902923a3459241878d8a1b1c00d86cf0dd6218c4178865164e2bcc5a240db831613ac06d417d88d2495206dc04d0cfe01247328e371c36036c227826d042e10ca095c0d3009a012437d869d0c9a1b1436186c7025605f406685ff27065e6c1308187077e006c0ee872d09d6086471b41879c1a13ac702417d80921b0c3638613029205f4592889d0b623a3458a93850d86184c44e80490d8a1bec34e86fd1692061c73b8e0d07e60efc42e862b04c1061e36a86c70d862c9424d8adf00921bec34e864d09d615fc8fe8b370586076c57a417d80921bec34e864d0c260524363801b1ae21bac434883902fa2c8459385b10e5a13ac2f8417d8d8e006c3098d71029251b4363801b00921bec34e864d0d8605f4047949309da2c44afd8b1682fb1bf436187bd0b5606d41f682ff2f05052636286c30d8e2d0c58f8ad91ad21bac4318fa306f104ae02686130d86034c02486c50d8e04ac5968b3115a62c6400d8d71122e2c3419084ed157504ae024804d01a61bec34e80cd27065e6c13080e107e604ac7048e0d1bfa37ec7028e03152e062c22791f122ce453a095c6c50381038602488d481a7013402486fb0d3a1bf435686c30d8e1ac428685a701a6046428284f30c2649ec03580e11bfe38346fe80cd031613849c182df2f363f54704844f01b21a4c70240e18a1a1ab435880d302321414363804d0092184c36286fb0d3a07cc63e980107ee0f94bca809314e9036e0248a9681a7012406d8a9701a5036e37e850d0b4e013402486fb0d3a1b146ec8e7301b6370416984dd09be3994309846907c229e463e8e0881b703cc36396ed00921bf436286c30d8e1bec9a0965f1c963824b49826705fe01541df40d381c2036c3f787330f061bf428685a700921ab436186c70d620f4c26e85050a020b4c0698e3104ee5d840799341007e0ad46ff40d380921b0c17f82e305c20dbc06981cd1b721d6c6db40d3809a19fc06680d32375038602486fd0a1a169c36186c71c7e37741e98e4f09ba0b4c17181291b8a388c9a082ed1c19036e2c9844f23da0132069c03b007200f46da81671b41032e047843280c3043408484d8809b01840268049030e179406980db0196389c7098a9722c6452439780490d8a1b1c95180651bfa00dc01d94d1022e36e2065c0db01a6061c2f28061009a012436286fb019607cca688235243600740dc8a970256387c136976b0f0645243d1872f05460d54070412b80922a5c37d86c503e6486c0dc801d046a534418a85e50d8e04ac1aa814900ca00ec08b8db7080212442fe8dbe82931cbc39b91490f4e5dac151826b1c2104ae36186fb00921b140f9921b03720074a6885e501c21cbc8a4976b05fe0002070c6c700ca00ec08b978081b7034c0c38061009a033406d86fb00921b140f9921b0372098c63e85e50d861b1c54b82171c3e000470880e1052e0bfc6db813b027238846f283f307da0d8c70c8e1b1c2e388c2269147031a4c02070c26b046a038470c978b2eb9038636286c701c1036e06986fb00921b1403080cd03e6098c63e8187009a1b1c71d8e271c262a5c06d8e3501c3024cbca40db8bca012401f80db1c6e451c0c787d481b7179402483ed1c7a036c031872f22924fc206dc0490d8a1b1c09d82971b71034e02680490d8a1b0c06981f3038e46dc11a92c1006e014c02780db1c76369471a8db9152e4a9c20e94c7271238dc09d83ed1c79036e06d80d3038e4b040278053006e1b140f98235236e061c030804d00921b0c96482171c3e368c70c8db7254e10743a294c727121fd470d813b240617f41f68e7881b7034c8db804d038e4b04029804f006e1b140f98235030e018418a80db01c208fc6d640e18bca1a040708e191cc612442fe8e5a81c317940e7872f0e621f3439e9147254e36c42fe8daa81b7012471d8da51c6a036c0e740d38092032c6fe80611c26013454b81870bca081a065c18700c2033418a80d30bca013402486fb152e038470f86811c4a032c2fe82671c364a8c39787cd23c2451c70e97651c3103860c38061019a0c54069803d0bca2454bb640d38bca01840268df91c1212443408e050bfa383a066c0cd0432085c6fc40cd809237f410a8e128197061c2f280cb00c201340248315019a37f47098a97040d03362f28681019a37e470784910bfa3812066c6c50d861b1c1df801b03ba429c432826f089e063401e84b28197018402680491c3e38ec7048a97042e44dcbb640618d8a1b0c030861e8107012436286fb038a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c09992190292043c2ba8cea8293028c02c8cdd054a4d22099c11b014601640998cdd0c3a356c30a8b291d2e0c1a099c11b01460164087861d19e22bfc74b812b8c2a33ba087c11b00b20a9430e93810c2a0c6c08787710425043e08783191862193c617410f9936193c64c40e1814601646768c2d06320a9464b40a3863a028c61680db8c360162051c059063a028c30e8c3081470c7456a891b05f20f5c051967d109e213441790a5062e2f64ad780b98c7e08b4479825117720992051c31d00b20be41eb864f0c2a30ba038c2510eb9018602496ba80b3046c024807101b6016403086392d721864051808f2cc5028e030966c80e30124038907500b102065f688f32a8101c6024808101b6029c02c80610172526c051897d19da316c0d18ceb00e21a7c15f40a380b202e404080a3136e01c403081b281770c8c91a40a38172020406d80a710c6028c05d8bd918da0b5463d40bb80b226dc32280db014e218485286cb045a094447982650646076409940b986320184a9c405980c2016404081ac81470c7461640818102009c051806124e5028e18b831d17b10206030966d063e0184b3c405980c2173403b808103b2036c03080590146181c00d83d701b6008c0ec80a710d21ca443180610172078c5f68c2f03a20c5c1168bd881732b5458782d51635028e18a81e3186102062e680db014e21a4394878b10c620bc03080770c7e02040518bed185e2b5461886e50b860a7cb3e868b043619342ec846d03fa18bc306839328761422051c0610b9a01dc31f80db014e21848528863105e55042e98225045a23cc85e83d68103565406d406181b64f4c1eb80a300c2008c19780491222028c03085b101b64f4c1eb86cb12a60152030c0490102018405c8009017615bc6f0823a8177036c0518009014e218c2e6805507f60764585874d0632549a05cc04900c2036c0518c31211e303c08788f7138e2ffa040c04900c2036c05185cd012215bc6f0960280c30184004814880c30384030804901b6028c2e68009012218f4b5c808f2aa60202030c00900c2246c18c895080c3002403080490dca18fcb5d85c30c0e012406d80a30176029c43487290b9a4f4c1eb8355181e1a7c28d8f831f1a2ffc60e83930ade024caa78f670962126407b80b880c3012406d80a3014e218c41793d307ae1b2c0f191110f3a0c649a986a50b6a16cc31f96bb0216018415982d52a9e31b2030c0470726041ca2a8015006a105403040e1985e0c640048c98814705e4051800917b1028e19080e101b60724095912302f24f4c1eb86cb16d618645da86ed10d21ca405195fd031d028e4c18baf0c764fd42368473171a0ec47d991150196028a0c7c611176505e60bc80e08317448c0c3c5bd0c76070c30c9357052a51020bcc3192e1204ae09580db2be24f4c1eb802713064634434872902f20c64636810b0ea6193c3088c9882f321a439495f107ae04745ff84732bfa1844617414995aa0c64575412b8c3230c4013823a81c303840048c9681c30c6461640d581aa0d3206dcc3306323274004952c81b3143c14440d38b7a18ec93081c30702103400f821d0ed903361638347061a0c3c117814d0185032e23f929481470cd41a5409f8c9a193c2024083809242ba040cb55011e30b2035c0d9033e1682026c7f508d5012604083f501020134244848f00921b1435686c30d8e1ac4065850101461c54066809f02f2034c30983f124f601ac06d80831c6a38cc71b8e410732137c3828d3a8107034410b80831c36386470b826f03ad020e024938301063f547018e0103ae381206dc0491c7e383410b8e232706020a069c04d0d1e0202066c081009a1a3c73b80cb1cce11640518e59031a012471e826f01a20204026867f1cf2184c26680cd0bda00fc71084812706020c07040a38d621ab40658501010201342418489091e124c051804901a61a3c30980db1cee38f47338e7908ba034413882e11bb613ac0c5834124d9036e36386c50d86027c090899f02f201ac1cc80970632036c28a8347299d036e36186c706ba565469c40d38d621ab40658501009a020405180cd091e012436186c707e249ec71a821705be3862066c3f11cbd032e1f58080814702040268e4f0196028c6f4848f07ea39342ca83eb1c9a393c35686b11c8e140426f975e8147013404080a301960644071848f036d032e241804906e2038c1b586fd0d8e4edc19d40a38d5a1ac405180cb0a09028e040804d0146013404086c30d8e39f472640cb81020fa4a4640a38d861b1c24783d281030204069804d00921bec34e8a970146032c02480cd07da0f9c71e8e771c9a397c22782e3007e0b8471080db1cb1033626e80490d5a1ac428083f3019a391c7228e3106ea00fc4398219042e37fc1478000819b012417082e3019a396c71a8e611ca63864226826f031a085c25d40cd809200fc0668e691c6e395470d844f01b7063413782170901033601f8049089a453c1ba916710e6036c0668e3f042e388a06dc0491c2e085c71940cd8092063423b845504de384a065c049152e13747388e731c9613e4732845907e6397417082e324da395c70f916708ed028e35686b10a1502060248a97009a036c069867f0dfa1b1435686c30d62020471e8e4d0b4e39c473b8ddb05c20b8c22790591cb21c547108557031a) (q (ReplayFast.packedGroup 6 0x8c0478b4527a65e62047c06b016a008c0478059014615d48c48b2c8147023c02c80a300d621d41919468811f028c886886b105221848528863101e1fe40358023011e2c4c18080b50ae6436ca76888910ea2304237847502fe09f418a80a50ed2487c8478b1e814702d40119402811f02d401180a3059a2d14886886310d61fe440788290c7a035402c8249011d03564dd806a814702d4011851b011d01ae0118109134e57c405a806b0212028c28d935e814701ac00d80b50212035418a86f110c2429418c80a315ed035600d80b502121bc4434886b0e5220a418c8ae515ee0c843a991cd2ee623042bc857b0cae0c7406a406b821202d42c895f1034e0de450386f110d221ac394882906322b9430c83150ea64734190831d04e2407c035410982122adc0f78619062a2c1c9e98ae1231a21a439480b5159e11ccafe86112f0d07be0118ad88213008c56c801b016a16449fe8ae12be204045678109062a11cc55990db03da07bc111c88d00b1042600d8ae1016a16449fe910d10c24294051cb0701462aca05dcbcd00b102e642f9246816b008c05a8ad91306047205ac02306420c6405c80b51566018408540b99676018456040b58642009c4c18abe811f2adc58f4035894e12a435d863f077200d203ec63f04c20914132404589a20162011c08f0c7e4a7c00d808f014e218c41780b9008a008c31f80b500fa088c47b81d900e2005203ec07d008a02ec08482ff04510426047863f014e218c40782c711e608b499083230282429c326863307f24b5404a8058817702e400d808f0c7e01f40118045014e218c40782ff18ee0b1c9908141012a0ab4b29805880fb023c030804505fe008c004801b00fa31dc05d81d90d9631bc2208bd281770bfc02a407d8012023c31f869f035a042a011c045011e0c04011869f00c2084a011c08f0c7e01f41aa80b9003602d41808045014e0bfc2e686e901760c641b480610046084c6028f830b862ff40d2805900aa31f42b181c11a62023442f8d4504a62c7205dc01b05fe0c64605404d809a11e203ec04500fa23dca5e407d85fe552a022c04505fe02e468b85210036346c0118d15011e23cc05d889e808b02e402282c7011e545c00d80a710c6203c417863f00124c84038809502820ab40ec805907f227b42e9404585a602e40538861214a21a439488630fc6006c0478235285a018404b84730ea64734326827100fa306c5ea86cb1f7a18fc95f83f925ba107c210804500fe1cec230832b0af651c203ec0a710d21ca405c942d011e53cc03080970ea6473413882930c9a11cc1aa82d310c61f8c41782350c7e4afc1fc92dd083e108403e804500fe0e5413387a10e7e07643ce874d0b6a10f4084886e85a70b4c99c8c8085a702e400d942d004633e205cc08f040e0b4c17f80a710c620bc43090a5011e173417282e7136e02e2173c01b060e0c740d182e719950c1e00d8b2285cf029c43182d505cd0b4e17f8055011e01841838097014e0c6c0478861214a0024169943d01450c6e00d800919f10c1e0ec82ff014e218cbaa8399105e002430992d7060d0b4e1588645014e2184852820900c20164169811c860f31cc18c8c0485ff073c04742f9890e159c20383a283fb2e8c0fe422ba71a45fa08fc22b023d0b4e6088846859b2adc00d42c38d024142047c08f0b9a04ac04842c18412016215ac31902b906762aa8058811f023c2b485cd0dd20ad2047c2c1003656acaba84f7011e56cc05382c70d3e3ea402c89bb03390b062e686e9211e01da15fcfbf21250adea5495870012340215ac1fb00ed0acea188058855b05441168465028618cc04d85c320650a9e322820880db01b43ae4295aba6414a10dc27104f6086a147c31d048d09e629e827883a323ec90681d084f353648878061069213da13bc4710f9d091e13b861d28ba0a3c13b863f213e337c1d78c59045a02541d38beb04f23384672945d051e32fc57e921b048e0a4c42791cc851f2fac19081cf16f509de13b8ce6848f20bc123956b06b909de374827919c209dc0d18a59014e218cadd812b197d09e65f5831918b22fac190802716f509de5f5856d0642083c5bd42638a3a04348814247848e18546734247863231642e6832116f619ac11686410c7e227c6728ce922b6193485389df06460a4c9f24049809211120e9c04903a508fe02493788477012426442258092454a07bc04901ed0876024911c841f0124495420b80921b5a104c049285102a602480a8804b012401242078092526a0fec0491ec907ee0248de083eb012434641df80924bc20edc04928f9075e024925283a301248e941cf80925afa010c0490041073602484ae8387012498e41c180923b2a0d9c0492dd506b602496b8833f012488c419580920e2a0c7c049247505e602483848293012436041338a8e57dc2ce412b8092271a08dcf991ed2150c7c9410f809243e2070c10d0c161eaa06dc0490e0101ae460977300d606041a640a380920ac4322884728520162040c64f0d0d0166051805901c214d4887812b00b2028c0708535221e036c6768aff02361874678879516fa193c36889b526c20c8c04040e180b2186c02c810f0a7a443c05180e115fe016429e910f01461854677811b0c3a33c43ca909f16f9043e07080a300b2043c52d80f1054a0dfa087c11b0e06) (ReplayFast.packedGroup 6 0x13e030801e809b008c4c180230dd2001430c8368800b029c4318023008e57c408081d90426146c07080048047007c31f801b008e019c2138023056204ac104805509fa0e9c1fd921b011a013c11391f3036206ac82f4023809a011c01180d480cf008c023932a809b007c030801b0092029c43487290cfe011c0118067230a01dc047831919560134085408f823a45ec6204077808e008c27f4067839e007e00f861900ed007e023802316c604ac023801b0392062c023801b00920724a2085bd003e4fd420881c120ae18ec3748067236a4c544c1928b0a7e07e41fb401f8392006c31d8047003e08240c340678036011c033801f00ee16f411083c1156e061a033c56d03f6019c03bc023008e2d8a033c01b008e4fd42de822122464b3c8da8f05114619344c1821300ce57ec5ba4067814e011c4c18213156e21a4394806b00ce530c0ae4067acae1d4c5c5401ba7a6011c27b86070035011e0239199008e006c2b681fb27a6012437480770c7616f40e481a72596243a023c067130604ac0478059008e143403381c90dd2009c9fa86190b7a18ec02480d3046208bc89192cf13b2231498f8d9d273a11a419c408f80ce072401380a2808f029c43187f9008e43ec03380270c76002494f9574808f024402480670c32029c43187f9011e18ec0e485bd259601ac011809d23460fe40239261263e108c6ce91b7273a1124a03841b082e0422048c1070122066c0528067004e072405c856d012e506c2b99696814b0244033863b02be036a048c0910256150404780670392009c06982312606110c2b6836f2ae9024603381c9004e03ac048409d820e150403380270c32072402480a710c6203c96a8141001204ac069809d236e05ba04ec0270256448c9f09401141102468a8816e811f019c0e4802727ea18649ad96130b7a18ecb9f80c301ca02748ac80a3009207c46ce4067809200241639517012215a40fd80a500ce0254116807104a24c84ae9923302a2023a033c6e9012215a40fd8066814b1ba4048856903f600240ac4091814a18fc31e8639012102960118049014e218c40780a50012008c87e40a5aa2e0b1c0048095045a01c4128932100b2574cab092330282054404782ab0cd2499449e86330d760f7c1fc92d50a9235442b98096811f002c81991e52a1a0ca47d9933680a7014c5e4829f1705014e14c829b1a090136656917b18e1012602680490c22014c04780910c723f2a047c0610099014e02680830c22008c02482c716c5013602482c70c22008c5b181cf00920b1c308802316c6184c31f804905960b2416386bf014e218c37286110b86008c109804d011e0d5402a81d901ee07dc029804b28aa029418c8c71195a31fc28d80e10b91029643588290046304c6238c031886146c0d29773269e0162047c049058e1844047404d80920b1c30880a480931844024804d0c260246374809100ed01363098ab7003618f402480b50b861b940a480a710c2429443487290c2201ac01186e902fe0be4081864d023e0134a2741038b864cd48ee88bd096e03fc081813303c101360bf84870ace16443088ab70036008c2e181d5009202d43728149014e21a4394806b023e429c191804d1ad615fc02c840921c215641d98f5320b2482a026d0a7031a105405388690e52008cb1c8ba70d0a1a0c2c182a104de01320bfc611156e006c0118049016a029c43090a510d21ca42e1806b02fe1f7c326811f289e495cb1c91d1177505fe55b801b009202d42e186e5029212640538863101e184401186e900b222f43da85450a8e0fe40a0828b026755c403b411f978e595c6cb4093829249940a181c32e5d0126030863f016a170c37281490932029c30880230092024c00d8d4102fe047c0e181330425070e0a1822d03b504ce05a8611004604cc2ba91768267006c30880232309047e0248611014e170c3728149093202d431f80930036008c6a0817f096a21ac41481330aa6153c990811f0cca084c2cd846d25ce4caa08fd3210426008c31f886b10522184852859d0336047ca27864d247e21c485a413390d620a443090a5004604ca0bfc86b105221848528863101e008c02c87b50a8a0fe4099d0dd257e1934a278d8b023f34a44608d968127170c37280350291012605a8611156e18fc2e186e502921264053886b1052218c4078023003635042b780930092047c02c87b50a2e431c099411fa4de170c08f81fc816b02d40e780b50c7a170c308917103861b940a4849902fe06b4011968482ff18f42e180590036029c3088023172e5a0a05ac17f0c2202d20bfc17f0b86070c8b881cd0dca05242e1863f0f02184400d86e90046016424c80a710c607bc02a81d904262e5c5578cf9188e038455241ef8b861e0430882e482ff01842e181c30dca052430885c30dd2024403b90dd04025cba084ceaf042e3aea06ac2b5195902d6011809121f902969e9808f80464caa035c0a5011e01acb4c408f80d64f4c55a406b811e009c03540a5811e01ac013806b014a02d44dd8058816b029404780b50ae6035455b861116421864a8e831481ab02d404780a50c8e146c886886310d61fe4407882904910296047810100d602d405280a30c32016418a85732a3a184456d40a5811e040403580b50146186402c83150ae61844a8e935c8147158c0aa80b8811f))) (q (ReplayFast.packedGroup 6 0x18fc2cd92bf08da026c04f40498012008c030831900ce042c0028049034a0c24027806f01750126011804900c2042c03595f1009e027c30881870c9e1b4405a90df0ae6007c0a7812129e205540ce40b58c9e1b4486f87530ae6213c0a781210fc606741fc883f07261db204fc10b08e6013a035c06b016902768808e9881372b1c0ab409381d6261a047c06b27a605fa03bc35d0afe4cba004c00902b900b62b68607011e445c03b95ff00a214bc88786e7094a00b4089809189ee0b1c105402d805a0442047d11700ee57fc028852f221e1b9c30384a50a660e942d683e702b6141c1708d0d09ed01de303807702b9021e3b0813e80ef181c0044073829e0162038c6d31e12544c98d406b80460026004810880474664030802280ab043403940238046009e0a7820e804710e4038809d0256009c02a814100d601c40c08023012206943038133012e13042ec8879105a2034b29809e80e301c4004805500d6008c1078159063a15b423981c3034501c6303806b0282015409582c70ae6034c9aa881510fe032437285c3012501ae03888f280ab01ac02a822d0622043c047406b82560154013814d02a608b42e1863f01aa499431a8087110a31f43ae405580aa039c0474055804e0694095806b0c7e061c2d88055020201dc0e0809b109e20bc2e8929f02bd026e11681a70c7e1a0c8e6864d0526026c49e41c384c601ca0e0c07708e601520d5c1ab20f100361b880db01ba096c00641aba0fe150c7c04181834a078c02381808353006c0a184d48317054c18941858a8212da0b2c541224101662ab805882af102402c4155882201620a9c15500b1053e2b180588287157c02c4121895a0162040c6d10101043e93782428207066c1d640a7894e029a065c63d0195035693781a8817309e456e40b5816a062a055c2391aa1029e2528382814b00e40c240a3851a074a04ac2cb047d011e0238369004602d2023c095034a011c05380590046018408e8573015602e42399453030e18fc05280a307f24afc32680d5109a1d4a06ac573214a5094181870c814702e408e80590c0e028c0a9929925d220fa055c0a700b2011c041811d156e028c037c06f00e5029e053810f0171029e0818415014e008c0bf856301aa1934b6c923f0c7e089c95f8411081e02ac06181ab029e21c47a9821c8157103c05540d580c204742398415008e02540d286070146054c09080d52e0a0fe441f87e910ae1a0a090c50f0cbd029e05c8095034a011c0c38061023a11cc6be860702a5025601195f10172011c04a80b502fe0da4030811d0c22061c30380a32962018408e84730c0e029cb828acb0c9e018408e85630206087c2de8d310822066c0e082a9003a0902053c11d01aa048496c4095816a0164324804706d202540d6811c813f050c44b85c30646537c0c34095abe202e404a8607014502562b9809f2a0e0fe498f864d012a3d8c43e409f902a21fc04ad5110c22061a011c103045a008c1b48071112e25fc18884670c4e053415581c3010e4e4a011c103012a016431f822d046a009c0d2802306aa0184b588165090a04740ab804703b215cc0c38e9709cd008e33f863f004620bc0e481cd07f20ab4a214023814e008c8cc80468047213c31f822d013e59f401141c9812a0164417880f039a072402341cd804e0694320806d1e9a061a0e4c60701464b54a838141023a15a418541c3934a19820d8ce870001047e7d786f71f75037eae38412816b05fc073815c80e3423c05a864528ca01c205ac349039e08b410383230c32039c0479457030e06942d881d901ce1b440d8831d016a037c1cc85d7105a0254852811f0e1506c62d88153023a175c4168095214a473c02c41a7859e3c8a047c047063a023a073c0e7034e089c0d880bf274e0ac419d83e283634e9c82f41a783f64e9c1588619242e48bc02581a7054e0fea0d3c04b086253444fb4105820a1942073c2b10926021c0d880e680830c640204005800a551a0d2c005056d027e002809e831b0014b914073800a01ca0c5c0051339061e002889c830300141df40c9800a03220bfc00518c9057e0028d5682bb00145b94159800a342a0a9c0051545054600294ce826700146a3411f800a33ca084c005170d040e0028936820300144fd40f7800a1492072c0050a5103860028c9281ab001461340d3800a346205cc005181102d60028cc8814f00145fb40a5800a2f8a051c005183102760028b3c812300146c7408f800a343a03bc0051b3501ae0028d2e80cf001465d4055800a364a027c00518e901360028c84809300144b34047800a314a020c00515e9008e0028ade803f054c02c401b894e0162002c0230c32008c020801b000a007c60d8047014e218485288690e52012460a8bd52be22fec60b864f2da257f43a981a308da3f8408e40418082007e303801e8083008c0238319070e010402480a710d21ca40028047004657c418c8c69190201348bd8c82809b18640114041800a007c00d80470c0e33e2002c04f000a007c01180a710c6011caf8810103b2013c109851b009a21ac41488690e521e2c3fc87e303da16f42938235003601ac02a8c0b0ea6473446097730c9a407c10d82a103024c7c446846107f2016439d92dd0082472a02ac01f0046029c02395f10202013c10981ed0b7a149c31f81a50445) (q (ReplayFast.packedGroup 6 0x4043fc956f00b1037e002803b00ba039c1918255010e0b8408385350c3a01547ae80df220604047c3927506e5037e00591ab0345021e002800b064614740d1861d182e2b44429807180aa305202ec0e701e2017428e805f800a002c06f88f329e50176005800501e2041c073805d2206068c0d0831717aa0b1ca0a807102b6303429a8fc280bb03c408380e70202040c02e807f00be002c2ba859b104a1fe49cc81a3062e50545ea405f80be0c940d0930b1ede209c2fd808680bf002c02f800480ff002c00282891f72068402fc535048d0176080814f020e039c0cd81670b42209441387f90ec204fc02f818301de0dcc02e876705121d64092405f800a14d4073819b0b4220943fc8f8900b215d424c84c31819017600580e701de0dcc3b387690eb21d049f785752732068c5688ec300be017418f807e820703c4080814f020e039c8428f870206066c2d088270ec204fc07783730ece1d649f785752131040e7e181a11f86598407480f323363d72080c00b029e00ec073816102b635ec08090091f8604d40d08f5d159a0b8ca564101800a1bdc01d40f7827a04ec76e40eb825e3c6a073c11d009315a4a72800480770014005803b00923fb430d80f106f203760f181468093015406e804881c3018c40580f681bb4e1c0024049800a186c00286db29a200ec078804913f90356002800b059600bc36d821105ee5bfcb7340d3829e028cb3040bb80162ad201dc0050016187401d8fb1027a04e490e907d1e0e14ec29a80f3296a4d04b2f805720ce3fb47608ed5209a0864a87403b8016001430e80d3032200ec01685330a6a04a4a00974927a241f430a89ab209a04ec7608f072c9e4d0410881b11fd900ee002800b01a6064430e92b7025a3c1c09d907d0a7a5d249e8904d00760fb4839403b9e0e04ec83e803b000a03a401786150c3602ec10894d106ea0004af38fed04da06ec27a40d38016001436d861d1ea2115c09b907d0a7a14ec29a974927a2593c0ad8167209a3e0476080ef0072034c83986150c3602ec1088375000208ecaf3826d09ea075c0dd8fec81a73d4409b83ed20f9033ea268004816b002ca9b40a38286083a050c00b2b55027e00581f303ba093c15c8fe4811b002c943408b8016569202dc00b14c24ca452e400b800a0bf4005400d893a009a005c00b028a0032011c64f0045011e36886d306b9003600282a50019004e0a08153234e43fc2bf8d90801b001400581b5019202d40458319002a042c0098cb9285a04344cd800c8027001400581b5016a0c64085819b221e1434045812b0026321c634821f0c9e18546404013800a04ac00581b5016a0c640858015021a0a4430a861b0026266c63b8cb11eae32d2009cc6b191a0c24574400d85223242005c0050016011c30a8291102604ac1b683710506032405a808b221e0d54b0982bb21ea031406e817302de053ca9480a1296a2214420972d0356000400689cd0026085401e80650e5e1cd43b18775063249a4793933d1ed900360008379042a0fcc751928d1fd1002e02380c9001600340b9400b800a0cfc00580050522204c0a7910f07ea0fcc1f6861b046a18541b6808b014252d40b6972d00b6000404682970145023600282911026443c1f9861b01160d5404f89cd28a2165c06b9269089e025c907877707324932005c0050522204c0a786ff06e20abc11a804723c618541b68283019205bc0b58257011a002c08294172522000422480a3019e3e3c7d2821522d5033e09c817b019e09cc77c4009a7460022051c37900ce0a1a023c005054a001419f800506da0dc4141829120b2065c30a80c906a6011c15d80050db6032431f820d058200840b24047800a0db41b8910f07ea0fb430a829120b20d4c30d86db032e204c06480b5018a0abc4f181d103e618dca5180a300020c6400a810b139a004c744839103ba011c13d82150af6193c21a40b5800a04ac04580d317f602d40788813023a4f4c60587710c2a1874602864f180d034e002833f000a039c06a80e10c3618540698c4c81cf001405a80d5102604740708473221e14342ba92d9118220943fc96810c36185462040d5800a204c08e80e108e602d4045910f0a1a035460d40e18116013c07080c9182d038607080c91885038600280b5093603c4409811d221e1434ab187f70ff2200441280c918a21b4c2ba82fd09de1674097899a813f0fd404f40d5a5b2185460a40d3800a204c08e8473016a443c28692d91eae311a064c61d000902d6002861d000a022c05a8c0d02562ff406483990c363082064c0051026047405a812b17fa3094239910f0177001428683f307ea41b205ac29100090286045964e813f001476686f72439026e050811c81174e04002406dac3218fc036822d0eba25fca4b8311011607d4225408fa9fe4f3a037cd4d1ad633fc62191091b2d019e03396f31539019e2bf806680d73f9c10c904680cf15cc54140558c2a0012027c61b0009013608d8103057e403c2a18f7280930b1c1bf4047862a078c65640459ae6082a004cf0b00ae2732002c0050c7e0022002d29f0009010600d838f0089008e36992e1273100160048005011e011a002c08f000a0024011831900aa0132002c00900460104035800900c2008c18c80050216019c0248151031a038489992e30ff219343278825030e) (ReplayFast.packedGroup 6 0xde01e81bb006e1de439191490e62019404c8202806f06ec01e803703d20c840f54037837600dc005856d041e2ad201bc0050c3a0c5401e8017006e0174345884f05aa002c18e812b15f100de00581e7046a2ad200bc01705da00140208017000600ec37b8005042e0de4024964f006e002c01d821701a2402402c813702ce056cba48f351d520b8416e8039286a1d0c18787311fb61cf427482328083005c10b800300820de4002853b005a0bb402fd00900b204dc95b8f3480b3402409e8f9480830014005861b156e000c01d938d18fa53440f994ef006a0e3a00bc00500060164016853b0c36017ca7d806306f2001430d803b29f64b340e3901504d607cc11a802d0a76018c81b81cb29a231f49c6856d156e12e406882930dea18540eb80170082063c053903116c23abc1f0803f206a106c1dd844901c216048e3405f800a0164068800300da08647e6861527063f6c135805f00660e94034405f800a185401d86f50a7640242b680872362134c0cf805f07ce0b8c21680f51e6a3ffc7b8813709e1021e002800b007614ec2b6802d0036029c2d393a107c2402c05780bf05c606dc37c806680db016400180050c2a00ec37a853b0ada00b41bc8063270601b426983f70d7612a40be90570c6d01b602883a50996044c02f4063a06e04f409b8fa1256e3cf202fc19f08510166001964f000a000c02c805100be0344149803b00c608647e686f70dea18541f3842d05be4e0c16d90091ffe3fdc7ea817905c610a479a80e9026e06242f340638006016402f80d100c63f3401e80650e621cf41bc96ed01e6485479e8eaf026a059c7d040638016000c028803b2a525bb416f80291b322c1a02cc00500be018c03480d1000600ec37b861d0c2a0c5402c90311f9a00fc03287310e7a40dc1bc813d1f4248540b38eae80b3001401d86f701a24dec216972d2706084404680b3015a030413482e300b201b47ae90852012411484d8189037a08dc32a8d5e80db0de409b8f610c9e0c640668af080d30014068803b04323f347fe86f70dea1854b96821105b600fc1fb90091fee03040ca82e307c23cd426e81370312048a031d64f0005017e0018005006f186c14b4003800a186c30a8087046a01b40628eff00be03440fb80370096000c03182171de64e0c90b4063a676019202fc00500da071c77d81c51de606e4019801d00c63c5c03480c51dfe021c11a861b00be085c0468059018e3c441e18415085e000ca478849235250d2031c00500d2031477f806d010e08d430d805f07f231f4031801d0372072c0e281c71de63bec10b808d00b2031c78892850785031e10b826d01a200fc032872f0f1a5ec2031c0050c3601b40628eff01a20fe40438235007609d40fb932d006e012c78880031fbe212439f873300ca018c10b81371de60b8c7694069800a01b430a80c700d23bca063d127000901a600280c51dfe03440368087046a00ec13a826d042e01a439787310e6e1e3439e87a70546031c77d81bf062e4682063c0050c3631f430a86f50dee46dc0e3800303ee4cb442483e51e1e4e8431591fe80d30014005827900d2019407b948f27e6583a062c00b000a01b40438257000618749ec8275291e031c062806301ee135c9e840c5800a01b430a937f1de6021c1258efb046a1cbc3c6924480db002c002861d010e45fc7768235007609d437a80d91dfe479403680df040a03ec7f982bd0006523c06280f72676018a06fceff0016001430e86152066021c31f8aab042a3bca036c0050016036430e808722fe037c036808c81bf002c002861d1dfe47940438235007609d437a820501f63fcc00180f72949036600280d91dda021c11a861501a200f4032872f0e621cdc3c687230f4e037c779938326223bea06fc0d104da47a49b340d984323bb2036c0050016187418a805f00b2021c30a831d160a3604191806d160d021e00580050c36187415c8eff03e63bb455a800b1682078c53d901c80ff002c147405f8016001402f80030a7615b426d83e71e26185430e83930c3600b403f824706ba021c1bc8a87150a0a7c6be8eff151603ec7f94087800a14ec2b684d509563c6c0168137010e03da02fc0050a7615b426d83e71e2613542558f1b005a12e401c80c700be3b7403f80e1026e021ea308ed280ff001429d8f1b09be3c7202fc0050a76031c01c8f1b097204f403187350f8e03942ca8f1c80bb002c13f405980b2017c00280f100b2039c28e808704aa421403f819b0b42209440785350016091c18b805c810f0014073803b00b2021c37b80d880bb01745eb40d9800a03c428e861d01b20c949858825101e017484c857517ad0366002800b048e2fd496c861517e5021e002800b01ce01c430e861b010e2b345fa8bf10c2a2fcc327879511222d340e78be6810f002c078851d0b2206847e193d106ae4182038c53500090176163830f028256d40a9405980760b84005805d01ce0164043807102a653ca038c00b01ce017402c8087064603c40d181a109f601c2043c00b0b221c0c07880d9207e021c0a940d9800a002c078851d0646036479481a1048e14d40758f5c80b30c8c02e80e701e20954043814f00b2002c0a785910d7e0484b089344810f15cc78e81311ebd0176078800b01ce01741918255010e041c06f8247181a4c2c8818825029e)))) (q (q (ReplayFast.packedGroup 6 0x75c0b74015801204b405e80cf020241641fa8001020603240059377044a08449c1939f00660614069821303ca1a5a007c103038e5074179804b1d29002682c80010206032418a80fd01fe03cc0a4816f000a0024a0b82830245002682c80cf02020004064831501e605bc00280ad0052002c2e680c1019a534400f81270392003c175938300d6005409780090ae2026a002c02f019208440c181c88003033c82c800507ea0004064800b0b9a00c403b801f025a034c0b3806d00a65422018c0cf000a0fd401d800106ba046404e906f006201cc02140319f6a032406780d708a21a0482883ed02ce41dc00492b8800b000406480cf02e604dca3081910076007c0af80770586420a000d0590206032400585cd00ae00140cf812502e651840c889ab005e00c400f802507c2177406a821112ea1d74000806d03ba15cca1c4005813a032406781010016173402d8133000a3eb47d38fb5008e02340ca829f2156069a023c1a5041e053c033857301350016005810702de001406783f50076040405a817b008e02ac09c83788157035c74b89b5089e165ca6f809b099e0c9c068405b8016041c0b78005019e04047db80b5027203c41bc831d00b603d2002c0cf07da0324080850d0c9a193c05a8005015617b40b3817f22720002055c0cf1dee0fd401d40578192033c08080ab017e1934327811f1db6593c02b80f3011a02f40b3934104221eca08fc0cf026e4adc0c8815f274902fe06480bf02e64adc78640bf9db63edc05f80568157002c82c80cf020202d432780ab023a03c40d080f50ee203ba05ac19b011602d40d080a70b9a033c286831d014203d407790ab034e0ffa055c3190336040c067850d0156042c163894705d652d40ce8805056502ae327831d01ea4b8c077409d87e6033a04bd4490741005603380151f0a41a41829042804717340da89f480230c74063400b809e051c00581bd0aea0512005c0cf0202002c5528d8b009202ac623809d2831002e06781010192047c0058097152a026c0118d868017047c0e6907707920f1c0678101019214341fa83f3007641bc01f801120f6002cb25864f08e621fc841839f105204cc233924b0f8a414483484bd0b3901ce067850d1eaa4164b568499094201ca005c00b1541004601f83c7082e00441cf41cd87da033a08fc0cf06ba31046c280871b2a2a7c88481011a9502fe05e80bf0cf901b603681f314de047c7ee405380a62b0c03481cb853a0c520e4d41d009e53420e3d41d009e31f20e2c11d0a3a304a003c31d000d070e2398c0a838348fc0ca4043989a0c7402141a5834a15d408f413d85ee0bc4163813c837f47bc18f80ee837b59dc024406faad2055a01ec31d0079002e005806e823f002cb22409180160242002c11f000906ee13c80048373002c14a407d801601f20dbc00b0455014e0058052836b002ca5c41b1801608a20d5c6170009069e005835e834b002c59741a380164e3a0cfc00b2e910676005975e81db03b40024197801635da0cac00b049d02e6002800b0171063e0058b40831b002c81f4189801659620c3c00b27a1060e0058ff28303002c9ec417f801647920bcc00b278d05ce00593e082d74fcc002416780163b520b2c00b22f9057e0058d4282bb002ca79415980165b720abc00b160d0556005957482a7002c9eb415180164caa0a6c00b2821052e00584f6828f002ca0f41458016503a0a1c00b262d05060059620827f002c580413d80165b9209dc00b18cd04de00591728267002c819412f80165082094c00b2a1900660058018824b002ca004123adce0012090d62b0009046e00596168223002cad6410fab9a0012084c53d0009041637a800482071b6c00241018a76001207dc00b199503de0058b0281eb002c12340ef8016068a075c00b17cd03a60058cc481cf002c66140e5801633fa070c00b19ed037e0058a5481bb002c52f40d98016298a068c00b14b9031e0058a66818b002c5f940b380162fd2057c00b159902a60058bf0814f002c5fc409980162982043c00b19f902060058d0480db002c15c406980162c12032c6f70009018e0058b4c80bf002c5c0405980162852024c00b1a05010e0058d088083002c67d403d80162b8a01cc00b18bd00de0058c62802f002c6304003800a005c001803b0dee187430d8615006e00e4a7d938305b60b8c16f80411fc6410482a803d00860c3412f801502c23df2020c00b23ca0a040ef821101f200ccb2783f7005a0f8201ed061026e3d1a01cc005001600ec30a861b0c3a1bd437b901b206e479415c803d03ae00e409e8fa102ce0ddc860403da06e03e41fb903107125214054903902963e8201cc005001600ec07883790c361bd40eb80dd1f9900de00b8003006e00e410a80050016186c30e804100761bdc078803d052e01247f193d100b1010600582b903e63f8a01ec005001600ec30a861b0dea1bdc016856d00be063c63e81d7014e4a7c2d383e104b24e5ca00824c807300140058037042a187400b8039007a0c7402088370f620c8416b8b850d52073c66382850c0e068a020c0050016185430e92d71a0900f600580050c361874b394039800a002c30a861b0d16213c3a6831d265643f467e91991a060cdc0404037800a185430d861d002e0c5401b8039279a002c3a690ec80732b6c56c966f25ad) (q (ReplayFast.packedGroup 6 0x1c5ce8ada802f2b6414f80a88027070c08e4005800203bc28e939b22061ff42398833009e023c0734001802a15b4002801909b616b41db84d500aa005c94f815902ee0004009825d2451006600b81030032132c00283a5076e044c8f18044803300140648055009e00542b6801709a64a7c08a91e30002261c009818121a607cc0b092328027261c55c8016800b015400a856d005a004c26984a9003200142d3812507c1006600a856d0026134c26d801702b6006400e802b0125006600a856d0026136c07180b909a6005c00c83da802f000c02780c900aa2adc00b81010046004c9d4802d0ada169c00d846d004a0534014819702763604a2983250afe03d2014cbe517ae2f7c2bf9452804b054409d8153036200a40a64023802e04042b685a8802f009402780c9002e008c08a811302062adc02a802d0276046c048815102a606c40a680a3005302dc03f4025809e032400b8103004604540898055023a046c04880210145008e02a80c9009e006c011811d004304ec0a88021032d008e0d7813b02a2054c010c14d02ae15cc74b4017820215b401684db00260ea482c8170800f001c32780c90281001e064864f002e001c06c40178c9a0084327801717c20c5c05940178c9e0c743268017004348fc31f801511e647ac4438345045a007c0108e8b243605e4763401f8c7e08b40dc40078e06001a00bc319006d004e00f80c903522adc1db83a5076a0e4c02a83e7005204941778013000605ca009c56d09aa1adc35f86bb00aa004c0c98191004a0bea009c56d09aa032401681a9024a24cc0ac8ec9033e2adc2558055025a26ac011801702be15b426a84ab005a04b44998189002607047818f4b20c604c432e4013833e04944d5815f0ada1354255802d025a24cc02a802f085600c4009923f00a5004e3278012806300d40c740138ada2334416880d1d7e004c0ba402f805a03d41ae864f063e00d45d5401780ee005c017857f0ae6193c6b1402f811a00bc6b38d751ade03d41c688e5119900be2b8808a804700b40d48933031215b426a80550336008c17480771da2150c00b802f0062211404540319ace35d42818d6e805f00b42bf85731ac63584595837d006a2e9200bc0171a4d008e4998067213a3b140119096805315b44f44025a70618da011c419014900061a1800080430b84000401f8002132c028810507e2044c00f8e910235007e2b689d70415005e2b98d20801f03c4453832100b1000eab483a12ad2000c00a81bb003e067c092816b13563afc00f80b901c6232c0dd81872ad2005c00a800f023a01bc01080230a3a0572011c1bb023a232c3df80230299008600f806f119606ec0c38017002a073c01080291f9d008600781bb023a232c28e81be801f55a40109569001e007c46581bb030e55a40018017002a00940ae9569037614740d740259e02085c77a4021863200f200fc0010006005476382e12acd000eab4814b0376005400f820f029e058c027829702da232c1bb906b025205a40e7952902fe22140108025020e232c00f804f052e083c0b6837720d604a400181cf037600bc011811c805f00bc0f18156805f013c0a8402591960532011c4730361007e000856d2ace0d2400f84a901f2008c95a8025041e00a602781f2804b005400b81bb11962adc0c4806f118e0e82011c02d002a24cc0be83f680430134109401f926600042b681032ace0b640a4862101b5005e00082df2acd00560328000801f04340ae400b863a03da004c00914f62ac2004c29903950016000806507ed0006000956706920e8400b800f00ea000402a80cf2ace0d3c1a88101003e030c002800b28920024b2f4005801e000402a80cf00e2559c1a7835107e6232c0968005062a032c00a401f801e000402a80cf00e2559c1a783511196007c0968005062a022400a401f802e003c06780550202002ca248009010a045a00bc00f0002559c1a78351037604944d5400f819e00041fa803b07e6013c465800f00f201eca44938d034606dc75e823d11d5003e00095670692232c007814d002b005c00a8001019e559c1a4804f020206ec0a8815d03620c5c076810a802f0004ab38349074100560008055009e033c0808071037603d4077801501ba037c0688f57013100560009567069206c4067800107ea00ec0dd88cb002a047423980b2802b033c08080ef00020154ab38349009e143418c810d0072131c00b400f8002033cab3834f06a20fd41f9843f0242030c31e9114801717e41a94001819e04240004009805e040c010972d0129000602a80cf00e2040c067800b0b9a04040008009001e53444fe9341058e025a007c00106a6002404e8103019e040400583f507da00ec0078f271f5a3e3c7d7803f06f60dd42269447289206ccb2f8ea1083a496439f874522ce1f243fa914f073a458427592de801f033c005810102060274000800907ea00ec1a980151e9e3ccc011837b289235fcb2781b32cbe46cc0078e9a802b033c00583f500760fb409a80f106f2078c7f5885b09d63fc2007c23b083a043c0d840098206067c000813d019e04041a98211270600bc01982c905ea05240c681850315000608180c9000200240cf9461032200bc012815f0bba0c54108941c8013000482c81030192002c2e68315001204b4058819902ce005411d941d001e) (ReplayFast.packedGroup 4 0x3c403081c48027002400e804f16b1002600980090142000400a801b0026005c0dd811d063e1b6200ac0c90012004c2e680150006027a00dc0c900260502004c0c90026050400b801b0192004c004831f02562d3c00f80550285007e97688e515e5006e00081550027000400980c90036305c0a6812b180e0e640138061023a15cc00f802100aa3122010c6d12d6a233200fc64d000e227c624401b8002006c009802700c2073c08e857300aa3a5c390401b8026009c030811d0ae63a5c00b80130192006c417884f071a01540e78c0480371c0c2e685d10bb216bc0ec807d004e08b402a80208027000c00f80c900aa006c6288c4d119a20bc427868b0c7e073c0d68012803f00040018c1b0732073c605401d863e005e02a801d015e031400b8063009e02a43ca8003014d005e001804f0192000405480ef002e0e640e780ea802f02a40598017014e015406288cd11ca4bb200bc01700aa031200bc0af002e007606480b2802f19fc001801b05360a7c031863f041e00740278016803b3a5c0d6811d0ae6053a00dcc51053e029a00cc0bb0032076400f8156803302ec18a801b000602340278ad900022b44057815702560064567839929760d5c4fc805515b5006e00d80030119006e11a8315009e018402a800b063a04fc27380688033))) (q (ReplayFast.packedGroup 3 0x1e0048013002a000c0f1874d0b6255ac4168835106e1ffc3d882d7063a1aa426283970736031c43c883b0da2001c38385f10036005c24d903c80370b1424f86aa802b0024009956b0012004c00180150a2614740f1874d061216c441a88370ffe1ec416b831d0d521a8c16284c5072e0e6c00b81110082020c07d401583c60054ab5401790f220ec00387070be217cc22c81ff04ee0f2a00ac835106e1ffc3d8936e80130024009c0c9003100260048013009e01546204013809e005c009811d00120c7c0308b588027013c0098009002e0324621800302ca311c003831f043e2d640e78c028027004c0008009009e) (q (ReplayFast.packedGroup 2 0x1c007804f000603240724003801e013c003800d0012002c001804901ba073c00080ef021a0184013800501c1003e18e80088017001c00480190356002a006c009063a013c00380090642017a003c00100120174001800d0012001c0868010801b0024003810d001e0024003801303c61b44168800d13b5) (ReplayFast.packedGroup 1 0x278009063a04ac0028007000219fc07780030012015400c80e90612043404c40078006032402a8080800b000c02a80868007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38027 : (runProg 6 (evenMask 217) (s38027,get4 s38027 0) p38027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h91 h100 h111 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38027 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7549 u111 111),(R u1 Z4 1)⟩,⟨Z924,(R (R Z4754 u76 76) u84 84),Z924,Z924⟩,⟨(R Z1897 u53 53),(R Z5366 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2647 116),Z6366,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3895 u76 76),(R (R Z7763 u28 28) u111 111),(R Z269 u14 14)⟩,⟨(R u71 Z1161 71),(R Z4868 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z5546,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2888,Z6887,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4258 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5120 u84 84),Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z5641,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7124,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4443,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5241,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2414,Z5831,Z2414,Z2414⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R Z7588 u28 28),(R u65 Z24 65)⟩,⟨(R Z1046 u53 53),(R Z4781 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5384 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2746 117),Z6434,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4015 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1201,(R Z4891 u76 76),Z1201,Z1201⟩,⟨(R u57 Z2095 57),Z5566,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z6936 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4288 u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5152 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2261,Z5724,Z2261,Z2261⟩,⟨Z3322,(R Z7171 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z777,Z4562,Z777,Z777⟩,⟨(R Z1736 u36 36),Z5275,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6046,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z7418,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7638,(R u1 Z40 1)⟩,⟨(R u30 Z1087 30),(R Z4815 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1973,(R Z5403 u90 90),Z1973,Z1973⟩,⟨(R u126 Z2809 126),Z6530,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5067 u84 84),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z5600,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6996 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,Z4372,Z599,Z599⟩,⟨Z1588,(R Z5180 u84 84),Z1588,Z1588⟩,⟨Z2295,Z5768,Z2295,Z2295⟩,⟨Z3376,(R Z7224 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),Z4610,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,Z5298,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6150,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7476 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3858,Z7723,(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1124 u94 94),(R Z4833 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),Z5516,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,(R Z6618 u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4192 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,Z5619,Z2196,Z2196⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7079 u111 111),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4411,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1637,(R Z5207 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z5796,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3434,Z7286,Z3434,Z3434⟩⟩,⟨⟨Z877,Z4667,Z877,Z877⟩,⟨Z1817,(R Z5337 u90 90),Z1817,Z1817⟩,⟨(R u116 Z2602 116),Z6246,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3671,Z7516,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7557,(R u1 Z12 1)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R Z4761 u76 76) u84 84),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u117 Z1905 117),(R Z5371 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,Z6382,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z288 78),Z3955,(R Z7824 u111 111),(R u78 Z288 78)⟩,⟨(R u71 Z1169 71),(R Z4874 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2068 100),Z5551,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6891 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z443,(R Z4263 u90 90),Z443,Z443⟩,⟨Z1487,(R Z5126 u84 84),Z1487,Z1487⟩,⟨(R Z2240 u111 111),Z5646,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7133 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4451,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5246,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z5841,Z2423,Z2423⟩,⟨Z3506,(R Z7389 u111 111),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨Z1054,(R (R Z4786 u76 76) u90 90),Z1054,Z1054⟩,⟨Z1952,(R Z5389 u90 90),Z1952,Z1952⟩,⟨(R u117 Z2758 117),(R Z6454 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4023 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R Z4897 u76 76),Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z5571,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6954,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4294 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1568,(R Z5157 u84 84),Z1568,Z1568⟩,⟨(R Z2268 u36 36),Z5742,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩,⟨⟨Z783,Z4571,Z783,Z783⟩,⟨Z1743,Z5280,Z1743,Z1743⟩,⟨(R (R Z2503 u111 111) u128 128),Z6066,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3551,Z7437,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7689 u28 28),(R u65 Z66 65)⟩,⟨(R Z1099 u54 54),(R Z4819 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,(R Z5409 u90 90),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z6546 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4146 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5072 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2166,Z5606,Z2166,Z2166⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨(R Z623 u14 14),Z4383,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1592 91),(R Z5192 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5773,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4619,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5304,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6174,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,Z7492,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),Z3862,(R (R Z7738 u28 28) u111 111),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1129,(R Z4850 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z5532,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2854 117),(R Z6642 u111 111),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z387,Z4211,Z387,Z387⟩,⟨(R u91 Z1381 91),(R Z5106 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2204,Z5624,Z2204,Z2204⟩,⟨Z3071,Z7086,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z691 78),Z4418,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1653 u94 94),Z5226,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5802,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩,⟨⟨Z887,Z4682,Z887,Z887⟩,⟨(R u100 Z1849 100),(R Z5342 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2629,(R Z6310 u28 28),Z2629,Z2629⟩,⟨Z3677,(R Z7523 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7565 u111 111),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R Z4768 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5375 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6402,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z292,(R (R Z3986 u76 76) u90 90),(R Z7831 u111 111),Z292⟩,⟨(R u71 Z1175 71),(R Z4881 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2074 100),Z5556,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2911 116),Z6895,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4274 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5141 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2245,Z5708,Z2245,Z2245⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7147,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4463,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨Z2454,Z5851,Z2454,Z2454⟩,⟨Z3521,Z7402,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7607,(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4791 u76 76) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z5394 u90 90),Z1959,Z1959⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6494 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4030 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R (R Z5057 u84 84) u90 90),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z5576,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),(R Z6972 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4304 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1579 u27 27),(R Z5163 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u100 Z2273 100),Z5753,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z798 78),Z4586,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u100 Z1750 100),Z5286,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),Z6098,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7448 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R (R Z7694 u28 28) u111 111),(R u65 Z70 65)⟩,⟨Z1108,(R Z4824 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5416 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2831,(R Z6566 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4166 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u30 Z1294 30),(R (R Z5078 u84 84) u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z7047,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4392,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1598 91),(R Z5198 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2330,Z5778,Z2330,Z2330⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),Z4638,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5327 u90 90),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6194 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7498 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7747 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4858 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,Z5536,Z2038,Z2038⟩,⟨(R u117 Z2863 117),Z6674,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4223,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1388 91),(R Z5110 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2215,Z5629,Z2215,Z2215⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4431,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5232,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2402,Z5810,Z2402,Z2402⟩,⟨Z3470,Z7315,Z3470,Z3470⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4702,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5346 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2634 u52 52),Z6330,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,(R (R Z7528 u28 28) u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z7581,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4774 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R Z5380 u90 90),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6418,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3995 u76 76),(R Z7843 u111 111),(R u7 Z305 7)⟩,⟨Z1193,(R Z4886 u76 76),Z1193,Z1193⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨Z2920,Z6900,Z2920,Z2920⟩⟩,⟨⟨Z493,(R Z4283 u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5148 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2252,Z5715,Z2252,Z2252⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),Z4530,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨Z2472,Z5868,Z2472,Z2472⟩,⟨Z3528,(R Z7408 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R Z7624 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u30 Z1078 30),(R (R Z4796 u76 76) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1966,(R Z5398 u90 90),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6510,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4043 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R Z5063 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2136,Z5585,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4310 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1583,(R Z5171 u84 84),Z1583,Z1583⟩,⟨Z2280,Z5759,Z2280,Z2280⟩,⟨Z3359,Z7216,Z3359,Z3359⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨(R u100 Z1754 100),Z5291,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2522 57),Z6126,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,Z7456,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,Z7713,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z4829 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z5512,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2842,Z6586,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R Z4178 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),(R (R Z5082 u84 84) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2187,Z5615,Z2187,Z2187⟩,⟨(R u121 Z3047 121),Z7068,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z651,Z4399,Z651,Z651⟩,⟨(R u30 Z1609 30),(R Z5202 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2345 u111 111) u125 125),Z5790,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3425,(R Z7275 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z864,Z4654,Z864,Z864⟩,⟨(R u100 Z1796 100),(R Z5332 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6214,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7503,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R Z7754 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4863 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u36 36),Z5542,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2868,Z6698,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z422 65),Z4235,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R Z5116 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2224,Z5636,Z2224,Z2224⟩,⟨(R Z3120 u128 128),(R Z7108 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z705,Z4438,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5237,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2409,Z5817,Z2409,Z2409⟩,⟨Z3488,(R Z7340 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R Z915 u90 90),Z4730,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5351 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2643 116),Z6350,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3708,(R Z7536 u111 111),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7551,(R u1 Z5 1)⟩,⟨(R (R Z938 u3 3) u27 27),(R (R Z4755 u76 76) u84 84),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1899,(R Z5367 u90 90),Z1899,Z1899⟩,⟨(R u116 Z2648 116),Z6370,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z270,(R Z3903 u84 84),(R (R Z7767 u28 28) u111 111),Z270⟩,⟨(R u71 Z1163 71),(R Z4869 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2062 100),Z5548,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6888,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4259 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1450 30),(R Z5121 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2237 u111 111),Z5642,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3211,(R Z7125 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4446,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5242,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7589 u28 28),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),(R Z4782 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5385 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2749 117),(R Z6438 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4018 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z4892 u76 76),Z1203,Z1203⟩,⟨(R u57 Z2099 57),Z5567,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),(R Z6949 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4290 u90 90),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1553,(R Z5154 u84 84),Z1553,Z1553⟩,⟨(R Z2264 u36 36),Z5725,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3323,Z7188,Z3323,Z3323⟩⟩,⟨⟨(R Z779 u14 14),Z4563,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u100 Z1739 100),Z5276,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2495,Z6050,Z2495,Z2495⟩,⟨Z3547,Z7419,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R Z7649 u28 28) u111 111),(R u1 Z41 1)⟩,⟨Z1088,(R Z4816 u76 76),Z1088,Z1088⟩,⟨Z1974,(R Z5405 u90 90),Z1974,Z1974⟩,⟨(R u126 Z2812 126),(R Z6534 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4134 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5068 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5602,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7028 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,Z4379,Z615,Z615⟩,⟨Z1589,(R Z5181 u84 84),Z1589,Z1589⟩,⟨Z2310,Z5769,Z2310,Z2310⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),Z4614,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,Z5300,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6154,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),Z3859,(R Z7724 u111 111),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨(R Z1126 u94 94),(R Z4835 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z5518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2851 u53 53),Z6626,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z369 71),Z4199,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1375 91),(R Z5102 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2197,Z5620,Z2197,Z2197⟩,⟨(R u121 Z3058 121),Z7082,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4414,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1638,Z5222,Z1638,Z1638⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5799,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3441,(R Z7287 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z879,Z4668,Z879,Z879⟩,⟨(R u100 Z1845 100),(R Z5338 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2611,Z6294,Z2611,Z2611⟩,⟨Z3672,Z7517,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7558 u111 111),(R u1 Z13 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z4762 u76 76) u84 84),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1908,(R Z5372 u90 90),Z1908,Z1908⟩,⟨Z2658,Z6386,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3967,Z7826,Z289⟩,⟨(R u71 Z1171 71),(R Z4875 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),Z5552,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6892,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z454,(R Z4264 u90 90),Z454,Z454⟩,⟨Z1490,(R Z5138 u84 84),Z1490,Z1490⟩,⟨(R Z2241 u111 111),Z5650,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7134 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4458,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5259,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2425,Z5842,Z2425,Z2425⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R Z4788 u76 76) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1953,(R Z5390 u90 90),Z1953,Z1953⟩,⟨(R u117 Z2761 117),Z6462,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4026 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R Z4901 u76 76),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z5572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6958,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4295 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1569,(R Z5158 u84 84),Z1569,Z1569⟩,⟨Z2269,Z5745,Z2269,Z2269⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z787 78),Z4582,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1744,Z5282,Z1744,Z1744⟩,⟨(R (R Z2504 u111 111) u128 128),Z6074,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3564,Z7440,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨Z1103,(R Z4820 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5410 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z6550 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4150 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5074 u84 84) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2171,Z5607,Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z7040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z625,Z4386,Z625,Z625⟩,⟨Z1594,(R Z5194 u90 90),Z1594,Z1594⟩,⟨(R (R Z2320 u46 46) u61 61),Z5774,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R Z7245 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z4627,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5306,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6178,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7494,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3863,(R Z7742 u28 28),Z194⟩,⟨(R u7 Z1132 7),(R Z4851 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u111 111),Z5533,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2855 117),Z6650,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4212,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R Z5107 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,Z5625,Z2207,Z2207⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7089,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4419,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5227,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5804,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z7295,Z3447,Z3447⟩⟩,⟨⟨Z888,Z4686,Z888,Z888⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5343 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2630,Z6314,Z2630,Z2630⟩,⟨Z3689,(R Z7524 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z971,(R Z4770 u76 76),Z971,Z971⟩,⟨Z1919,(R Z5376 u90 90),Z1919,Z1919⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6406,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z3987 u76 76) u90 90),Z7833,(R u78 Z293 78)⟩,⟨Z1182,(R Z4882 u76 76),Z1182,Z1182⟩,⟨(R u100 Z2075 100),Z5557,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2914,Z6896,Z2914,Z2914⟩⟩,⟨⟨(R u78 Z473 78),(R Z4275 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5142 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2246,Z5710,Z2246,Z2246⟩,⟨(R (R Z3259 u125 125) u128 128),Z7153,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4466,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨Z2459,Z5852,Z2459,Z2459⟩,⟨Z3524,Z7405,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7615 u111 111),(R u65 Z33 65)⟩,⟨Z1070,(R (R Z4792 u76 76) u90 90),Z1070,Z1070⟩,⟨Z1960,(R Z5395 u90 90),Z1960,Z1960⟩,⟨(R (R u117 Z2769 117) u125 125),Z6498,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4031 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5059 u84 84),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z5579,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,(R Z4306 u90 90),Z550,Z550⟩,⟨(R u91 Z1580 91),(R Z5165 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2274,Z5754,Z2274,Z2274⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z799 78),Z4590,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1751 100),Z5287,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2515 57),Z6102,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3606,(R Z7449 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨Z1109,(R Z4825 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1990 7),(R Z5417 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2832,Z6570,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4168 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1296,(R (R Z5079 u84 84) u90 90),Z1296,Z1296⟩,⟨Z2183,Z5611,Z2183,Z2183⟩,⟨(R u57 Z3030 57),Z7048,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4394,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1603,(R Z5199 u90 90),Z1603,Z1603⟩,⟨Z2339,Z5782,Z2339,Z2339⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4643,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u3 3),(R Z5329 u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6198,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3647,Z7500,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4859 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z5537,Z2044,Z2044⟩,⟨(R u117 Z2864 117),(R Z6678 u111 111),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),(R Z5112 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2217,Z5630,Z2217,Z2217⟩,⟨(R u116 Z3105 116),Z7102,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4432,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨Z2404,Z5814,Z2404,Z2404⟩,⟨Z3471,Z7316,Z3471,Z3471⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4703,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5347 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2635 u52 52),Z6334,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,(R Z7530 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,Z7583,(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4775 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,(R Z5381 u90 90),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6422,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3996 u76 76),Z7845,(R u7 Z306 7)⟩,⟨Z1195,(R Z4887 u76 76),Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z5563,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2923 116),(R Z6907 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z497,(R Z4284 u90 90),Z497,Z497⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5149 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2254,Z5716,Z2254,Z2254⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩,⟨⟨Z758,Z4535,Z758,Z758⟩,⟨Z1732,Z5271,Z1732,Z1732⟩,⟨(R (R Z2475 u46 46) u64 64),Z5872,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3530,Z7410,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R Z7627 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R (R Z4797 u76 76) u90 90),Z1079,Z1079⟩,⟨Z1969,(R Z5400 u90 90),Z1969,Z1969⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6514,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4046 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5064 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2140,Z5586,Z2140,Z2140⟩,⟨(R u121 Z2961 121),Z6987,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4311 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1584 91),(R Z5172 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u100 Z2282 100),Z5760,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),Z4599,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5292,Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z6130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7470,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,Z7714,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z4830 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5513,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2843,Z6602,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),(R (R Z5083 u84 84) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2188,Z5616,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7072 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4402,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1614,(R Z5203 u90 90),Z1614,Z1614⟩,⟨(R Z2346 u125 125),Z5793,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z7279,Z3427,Z3427⟩⟩,⟨⟨Z866,Z4655,Z866,Z866⟩,⟨(R u100 Z1797 100),(R Z5333 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2589 116),Z6218,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,Z7507,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R (R Z7756 u28 28) u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4865 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u36 36),Z5543,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2869,Z6884,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),Z4243,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),(R Z5117 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2225,Z5637,Z2225,Z2225⟩,⟨(R u126 Z3204 126),Z7113,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4439,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5238,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2411,Z5821,Z2411,Z2411⟩,⟨Z3489,(R Z7343 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4732,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5363 u90 90),Z1893,Z1893⟩,⟨(R u116 Z2644 116),Z6354,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3710,Z7538,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7554 u111 111),(R u1 Z6 1)⟩,⟨(R Z940 u3 3),(R (R Z4758 u76 76) u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 Z1900 117),(R Z5368 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2649 116),Z6374,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u78 Z284 78),Z3939,Z7787,(R u78 Z284 78)⟩,⟨(R u71 Z1165 71),(R Z4870 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z5549,Z2064,Z2064⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6889,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4260 u90 90),Z436,Z436⟩,⟨Z1461,(R Z5122 u84 84),Z1461,Z1461⟩,⟨(R Z2238 u111 111),Z5644,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3231,(R Z7130 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4447,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5244,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2420,Z5838,Z2420,Z2420⟩,⟨Z3503,(R (R Z7359 u28 28) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨Z1051,(R Z4783 u76 76),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5387 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2755 117),Z6446,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4020 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1205,(R Z4893 u76 76),Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z5569,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6950,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4291 u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1557,(R Z5155 u84 84),Z1557,Z1557⟩,⟨(R Z2266 u36 36),Z5736,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩,⟨⟨(R Z780 u14 14),Z4564,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1740 100),Z5278,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2498,Z6058,Z2498,Z2498⟩,⟨Z3548,(R Z7424 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,Z7678,(R u1 Z42 1)⟩,⟨(R u30 Z1090 30),(R Z4817 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1975,(R Z5406 u90 90),Z1975,Z1975⟩,⟨(R u126 Z2813 126),(R Z6538 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4136 u84 84),Z334,Z334⟩,⟨(R u57 Z1245 57),(R Z5070 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5603,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7035 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4380,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1590 91),(R Z5182 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5771,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6158 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7483 u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3860,(R Z7727 u111 111),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨(R Z1127 u94 94),(R Z4836 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z5519,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2852 117),Z6634,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4200,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1376 91),(R Z5104 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2198,Z5622,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7084,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4415,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1640,Z5224,Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z5800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7289,Z3443,Z3443⟩⟩,⟨⟨Z882,Z4670,Z882,Z882⟩,⟨(R u100 Z1846 100),(R Z5339 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2613,Z6298,Z2613,Z2613⟩,⟨Z3674,Z7518,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7560,(R u1 Z14 1)⟩,⟨(R u91 Z954 91),(R (R Z4766 u76 76) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1909 117),(R Z5373 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,(R Z6390 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z3978 u76 76) u84 84),(R Z7827 u111 111),(R u78 Z290 78)⟩,⟨(R u71 Z1172 71),(R Z4876 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z5553,Z2070,Z2070⟩,⟨Z2908,Z6893,Z2908,Z2908⟩⟩,⟨⟨Z456,(R Z4271 u90 90),Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5139 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2242,Z5651,Z2242,Z2242⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7136 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4459,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2426,Z5846,Z2426,Z2426⟩,⟨Z3517,Z7400,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R (R Z7594 u28 28) u111 111),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z4789 u76 76) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5391 u90 90),Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z6466,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4027 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R Z4902 u76 76),Z1217,Z1217⟩,⟨(R u121 Z2121 121),Z5574,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),(R Z6961 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4302 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1574 u27 27),(R Z5159 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u100 Z2270 100),Z5750,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3341,(R Z7199 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z788 78),Z4583,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1746,Z5284,Z1746,Z1746⟩,⟨(R Z2506 u128 128),Z6082,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3568,(R Z7445 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7692 u28 28),(R u65 Z68 65)⟩,⟨Z1105,(R Z4821 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5411 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z6554 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4154 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5075 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z5608,Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z7042,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4390,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1595,(R Z5195 u90 90),Z1595,Z1595⟩,⟨(R Z2321 u61 61),Z5776,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),Z4630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5310,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3642,Z7496,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4854 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5534,Z2030,Z2030⟩,⟨Z2859,Z6654,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z4215,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R Z5108 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2210,Z5626,Z2210,Z2210⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7090,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4427,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5228,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5805,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3449,(R Z7297 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z897,Z4687,Z897,Z897⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5344 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2632,Z6318,Z2632,Z2632⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3739,Z7573,(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z973 4),(R Z4771 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z5377 u90 90),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6410 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z296,(R (R Z3988 u76 76) u90 90),(R Z7837 u111 111),Z296⟩,⟨Z1183,(R Z4883 u76 76),Z1183,Z1183⟩,⟨Z2076,Z5559,Z2076,Z2076⟩,⟨(R u116 Z2916 116),Z6897,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4278 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1499 u125 125),(R Z5146 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2248,Z5712,Z2248,Z2248⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7155 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4467,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,Z5268,Z1718,Z1718⟩,⟨Z2461,Z5856,Z2461,Z2461⟩,⟨Z3525,Z7406,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7618,(R u65 Z34 65)⟩,⟨Z1076,(R (R Z4793 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1962,(R Z5396 u90 90),Z1962,Z1962⟩,⟨(R (R u117 Z2770 117) u125 125),Z6502,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4038 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5060 u84 84),Z1228,Z1228⟩,⟨(R u121 Z2128 121),Z5580,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6977,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4307 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1581,(R Z5166 u84 84),Z1581,Z1581⟩,⟨(R u100 Z2276 100),Z5755,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3355,Z7210,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z800 78),Z4594,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1752 100),Z5289,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2516 57),Z6114,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3608,(R (R Z7450 u28 28) u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3830,Z7700,(R Z87 u68 68)⟩,⟨Z1112,(R Z4827 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z5510,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,Z6574,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R (R Z5080 u84 84) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,Z5612,Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z7049,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4395,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1606,(R Z5200 u90 90),Z1606,Z1606⟩,⟨(R (R Z2342 u111 111) u125 125),Z5786,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3415,(R (R Z7254 u28 28) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),Z4646,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1792 100),(R Z5330 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6202,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3649,Z7501,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4861 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,Z5540,Z2045,Z2045⟩,⟨(R u117 Z2865 117),Z6686,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),(R Z5113 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2219,Z5631,Z2219,Z2219⟩,⟨(R u116 Z3106 116),Z7103,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4434,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z5815,Z2407,Z2407⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z913 u84 84),Z4707,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5349 u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2640 116),(R Z6338 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,Z7533,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7584,(R u65 Z22 65)⟩,⟨Z1023,(R Z4777 u76 76),Z1023,Z1023⟩,⟨Z1937,(R Z5382 u90 90),Z1937,Z1937⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6426,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3998 u76 76),(R Z7847 u111 111),(R u7 Z308 7)⟩,⟨Z1197,(R Z4888 u76 76),Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z5564,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u128 128),Z6920,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z500,(R Z4286 u90 90),Z500,Z500⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5150 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2255,Z5718,Z2255,Z2255⟩,⟨Z3319,(R Z7164 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z765,Z4554,Z765,Z765⟩,⟨(R Z1734 u36 36),Z5272,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6030,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3534,Z7412,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R Z7631 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R (R Z4798 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1971,(R Z5401 u90 90),Z1971,Z1971⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6518,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4122 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5065 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2145,Z5598,Z2145,Z2145⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4370,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1585 91),(R Z5176 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u100 Z2285 100),Z5761,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4602,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5296,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6138,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3612,(R Z7471 u111 111),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3835,(R Z7715 u111 111),(R u4 Z155 4)⟩,⟨Z1121,(R Z4831 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),Z6610,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4190 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R (R Z5085 u84 84) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z5617,Z2189,Z2189⟩,⟨(R u121 Z3055 121),Z7077,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4403,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u30 Z1620 30),(R Z5205 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2377 126),Z5794,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7283,Z3428,Z3428⟩⟩,⟨⟨Z868,Z4662,Z868,Z868⟩,⟨(R u100 Z1799 100),(R Z5334 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2590 116),(R Z6222 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,(R Z7512 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z247,Z3884,(R Z7759 u28 28),Z247⟩,⟨(R u7 Z1149 7),(R Z4866 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u36 36),Z5544,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2876,Z6885,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1427 91),(R Z5118 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2230,Z5638,Z2230,Z2230⟩,⟨(R u126 Z3205 126),(R Z7118 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4440,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),Z5239,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2412,Z5822,Z2412,Z2412⟩,⟨Z3495,Z7348,Z3495,Z3495⟩⟩,⟨⟨Z917,(R (R Z4751 u76 76) u84 84),Z917,Z917⟩,⟨(R Z1894 u53 53),(R Z5364 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2645 116),Z6358,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,Z7541,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7556,(R u1 Z7 1)⟩,⟨(R (R Z941 u3 3) u27 27),(R (R Z4759 u76 76) u84 84),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u117 Z1903 117),(R Z5370 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2652,Z6378,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z287 78),Z3947,Z7808,(R u78 Z287 78)⟩,⟨(R u71 Z1167 71),(R Z4873 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2067 100),Z5550,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6890,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4262 u90 90),Z440,Z440⟩,⟨Z1485,(R Z5124 u84 84),Z1485,Z1485⟩,⟨Z2239,Z5645,Z2239,Z2239⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4450,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2422,Z5840,Z2422,Z2422⟩,⟨Z3505,Z7388,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7591 u28 28),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z4785 u76 76) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R Z5388 u90 90),Z1951,Z1951⟩,⟨(R u117 Z2757 117),Z6450,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4022 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R Z4896 u76 76),Z1206,Z1206⟩,⟨(R u121 Z2115 121),Z5570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6952,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4292 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1562,(R Z5156 u84 84),Z1562,Z1562⟩,⟨(R Z2267 u36 36),Z5737,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3328,(R Z7192 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z782 u14 14),Z4566,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1741 100),Z5279,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6062 u28 28),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3550,(R Z7434 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R u30 Z1093 30),(R Z4818 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1976,(R Z5407 u90 90),Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z6542 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4138 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5071 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5605,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7038,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4382,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1591 91),(R Z5191 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5772,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z4618,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5302,Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z6166,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),Z3861,(R Z7736 u28 28),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨(R Z1128 u94 94),(R Z4837 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5520,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2853 117),Z6638,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z386 u68 68),Z4203,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1379 91),(R Z5105 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2200,Z5623,Z2200,Z2200⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7085 u28 28),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4416,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1649,Z5225,Z1649,Z1649⟩,⟨(R u126 Z2388 126),Z5801,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7291 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z885,Z4675,Z885,Z885⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5341 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2625,Z6306,Z2625,Z2625⟩,⟨Z3675,(R Z7522 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7561 u111 111),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R (R Z4767 u76 76) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1911 117),(R Z5374 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2694 116),Z6398,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z3979 u76 76) u84 84),Z7829,(R u78 Z291 78)⟩,⟨(R u71 Z1174 71),(R Z4878 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2073 100),Z5554,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z2910 116),Z6894,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4272 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5140 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2243,Z5652,Z2243,Z2243⟩,⟨Z3255,Z7146,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2427,Z5850,Z2427,Z2427⟩,⟨Z3519,(R Z7401 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z4790 u76 76) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z5392 u90 90),Z1957,Z1957⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6482 u111 111),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4028 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z4903 u76 76),Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z5575,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z6966,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z547,(R Z4303 u90 90),Z547,Z547⟩,⟨(R Z1578 u27 27),(R Z5162 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2271,Z5752,Z2271,Z2271⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨Z794,Z4584,Z794,Z794⟩,⟨(R u100 Z1749 100),Z5285,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z6086,Z2507,Z2507⟩,⟨Z3569,(R Z7446 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R Z7693 u28 28),(R u65 Z69 65)⟩,⟨Z1106,(R Z4823 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5415 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,(R (R Z6558 u28 28) u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4162 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5077 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5609,Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4391,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1597 91),(R Z5197 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2326,Z5777,Z2326,Z2326⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),Z4631,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5311,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2570,Z6190,Z2570,Z2570⟩,⟨Z3644,Z7497,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R (R Z7745 u28 28) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4857 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z5535,Z2032,Z2032⟩,⟨(R u117 Z2862 117),Z6670,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4218,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),(R Z5109 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2212,Z5627,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7096,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4430,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5229,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5806,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3469,Z7302,Z3469,Z3469⟩⟩,⟨⟨Z909,Z4699,Z909,Z909⟩,⟨(R u100 Z1855 100),(R Z5345 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2633,Z6322,Z2633,Z2633⟩,⟨Z3691,(R Z7527 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨(R u4 Z976 4),(R Z4773 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1925,(R Z5379 u90 90),Z1925,Z1925⟩,⟨(R u116 Z2703 116),Z6414,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3994 u76 76),(R Z7841 u111 111),(R u7 Z304 7)⟩,⟨Z1189,(R Z4884 u76 76),Z1189,Z1189⟩,⟨Z2080,Z5560,Z2080,Z2080⟩,⟨(R u116 Z2917 116),(R Z6898 u111 111),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4282 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5147 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2249,Z5714,Z2249,Z2249⟩,⟨(R (R Z3263 u111 111) u125 125),Z7158,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4523,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5269,Z1720,Z1720⟩,⟨Z2463,Z5861,Z2463,Z2463⟩,⟨Z3527,Z7407,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7623,Z35⟩,⟨Z1077,(R (R Z4794 u76 76) u90 90),Z1077,Z1077⟩,⟨Z1963,(R Z5397 u90 90),Z1963,Z1963⟩,⟨(R (R u117 Z2771 117) u125 125),Z6506,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5062 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2131,Z5584,Z2131,Z2131⟩,⟨(R u121 Z2956 121),(R Z6979 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4308 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1582,(R Z5170 u84 84),Z1582,Z1582⟩,⟨(R u100 Z2279 100),Z5758,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,Z7211,Z3357,Z3357⟩⟩,⟨⟨(R Z809 u76 76),Z4596,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1753 100),Z5290,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2521 57),Z6118,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,(R Z7452 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z4828 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5511,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,Z6582,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),(R Z4172 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5081 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2186,Z5614,Z2186,Z2186⟩,⟨(R u121 Z3045 121),(R Z7050 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,Z4396,Z644,Z644⟩,⟨(R u30 Z1608 30),(R Z5201 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2344 u111 111) u125 125),Z5788,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨(R u100 Z1794 100),(R Z5331 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6206,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z7502 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R (R Z7751 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4862 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2050,Z5541,Z2050,Z2050⟩,⟨(R u117 Z2866 117),(R Z6690 u111 111),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R Z5114 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,Z5632,Z2223,Z2223⟩,⟨(R u116 Z3117 116),(R Z7104 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4435,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1666 1),Z5236,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2408,Z5816,Z2408,Z2408⟩,⟨Z3475,Z7338,Z3475,Z3475⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4722,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5350 u90 90),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u116 Z2642 116),Z6346,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3707,Z7534,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7587,(R u65 Z23 65)⟩,⟨Z1044,(R Z4778 u76 76),Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5383 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6430,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4014 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R Z4889 u76 76),Z1200,Z1200⟩,⟨(R u57 Z2093 57),Z5565,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),Z6934,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4287 u90 90),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5151 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2258,Z5723,Z2258,Z2258⟩,⟨Z3321,(R Z7167 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨(R Z1735 u36 36),Z5274,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6034,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,(R Z7413 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R Z7633 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1084 30),(R Z4813 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1972,(R Z5402 u90 90),Z1972,Z1972⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6522 u111 111),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4126 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5066 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z5599,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z6995 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4371,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u91 Z1586 91),(R Z5178 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2291 u76 76),Z5767,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4603,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5297,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6142,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7475,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z7717,(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R Z4832 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z5515,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2849 u53 53),Z6614,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4191 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨(R u121 Z3056 121),Z7078,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4410,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5206 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z5795,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7284 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z875,Z4666,Z875,Z875⟩,⟨Z1805,(R Z5335 u90 90),Z1805,Z1805⟩,⟨(R u116 Z2599 116),Z6230,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3670,Z7513,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3885,(R (R Z7760 u28 28) u111 111),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z4867 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2057 100),Z5545,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5119 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2235,Z5640,Z2235,Z2235⟩,⟨(R u126 Z3207 126),Z7123,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4442,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5240,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z5827,Z2413,Z2413⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z921,(R (R (R Z4752 u76 76) u84 84) u90 90),Z921,Z921⟩,⟨(R Z1895 u53 53),(R Z5365 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2646 116),(R Z6362 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,Z7547,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38027 ok38027)
