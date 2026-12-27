import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 7895981168451274506268) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 105559559241786) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307900137643) (lf 1130500274902138922) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1138699) (lf 105562444922920) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 1026906484464451612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972254741) (lf 1116998268757999680) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 105557411708939) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 126450683084840) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1026940569324912730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7969759133148945661972) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 1035945568885194763) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483383) (lf 8486529189186280128556) (lf 483383) (lf 483383)) (node (lf 1062975421309026468) (lf 1130488178797658132) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522861) (lf 6494019617145101828134) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 8633895967397272535068) (lf 15369347237) (lf 15369347237)) (node (lf 1908953) (lf 1026938369496236090) (lf 1908953) (lf 1908953)) (node (lf 7315693613) (lf 138002266783818) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611119757) (lf 9329049640) (lf 11611119757) (lf 11611119757)) (node (lf 90673421238057828838834188) (lf 94565516541992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 963886876006727764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 126453166161978) (lf 14429642899) (lf 14429642899)) (node (lf 3691405335) (lf 7822239236948668891180) (lf 3691405335) (lf 3691405335)) (node (lf 1826911) (lf 1117021358502264928) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736230924) (lf 125353654517856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441808032) (lf 1035927976698921014) (lf 140750441808032) (lf 140750441808032)) (node (lf 135805726957799) (lf 1130514567211335702) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506497) (lf 828759099868315690) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 864776896805077020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663173) (lf 1035953265466703930) (lf 1663173) (lf 1663173)) (node (lf 7449960527) (lf 1130531063375659082) (lf 7449960527) (lf 7449960527))) (node (node (lf 95668115947654) (lf 1026915279751708679) (lf 95668115947654) (lf 95668115947654)) (node (lf 7449485359) (lf 126450682773544) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 9150611997831264501844) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 828753600296828940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805747849) (lf 981890280943468608) (lf 10805747849) (lf 10805747849)) (node (lf 1515703) (lf 94565516656684) (lf 1515703) (lf 1515703)) (node (lf 53332555800609) (lf 138003608412254) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277083) (lf 8781370839695903424538) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8634031089679745056822) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1130531060154433562) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 8781650074967428808752) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 981870490002604060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331913224) (lf 8486466129995403804700) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 954868681635692608) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921200) (lf 7969714090555602108424) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161191059) (lf 954863185889493046) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 1026937269984591912) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 8486529212276024311894) (lf 1794139) (lf 1794139)) (node (lf 140754267504860) (lf 7453376395475658784780) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 32437673631771) (lf 1116998268757737483) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575931) (lf 9150539918246993887276) (lf 4362575931) (lf 4362575931)) (node (lf 15504007331) (lf 1130534357481406472) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 8781650062872800903194) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 819740897712603164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369674949) (lf 1053942375477149750) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 1130512369127571492) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 1071978769453793374) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8486276978811053899804) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 105560632983610) (lf 13356277897) (lf 13356277897)) (node (lf 129207851638955) (lf 1130514568553513002) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 117653515862027) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1053928082228723740) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 9150611986836148224064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 5903624713299868942348) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 116557561364538) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 6510321755) (lf 9150621008329054142554) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1117010364392734806) (lf 1286173) (lf 1286173)) (node (lf 11732417493144888000542) (lf 8634112148975479734316) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 61029942616103) (lf 1130500273425743892) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 954848888547131420) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 1117010363385823290) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941733) (lf 138004682702958) (lf 1941733) (lf 1941733))) (node (node (lf 385041) (lf 819749693805658123) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 8486484175180238897236) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 7516667911) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 8486322023603420708908) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338127) (lf 9150621013826612281444) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 1071957876451164182) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 128651921014880) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644342851) (lf 7822284278442500816950) (lf 6644342851) (lf 6644342851)) (node (lf 135805324288167) (lf 1130534358420930582) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 1044936280029069354) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624713357) (lf 1053968763756265530) (lf 13624713357) (lf 13624713357)) (node (lf 16040935654) (lf 1044957167193227358) (lf 16040935654) (lf 16040935654))) (node (node (lf 2214731785) (lf 1053936880133685292) (lf 2214731785) (lf 2214731785)) (node (lf 385063) (lf 954868679756480552) (lf 385063) (lf 385063)) (node (lf 1549291054346977364) (lf 1053958868554301524) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056411) (lf 7453250294686092181516) (lf 2056411) (lf 2056411))) (node (node (lf 14564139157) (lf 105559559241739) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 8043645201829859950636) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401323098144) (lf 1130485978969063432) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473693) (lf 828755800259641370) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 126451354222603) (lf 6375596055) (lf 6375596055)) (node (lf 1459212463387459588) (lf 8412679167994082541622) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129454243941) (lf 1130496975696117792) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 1044942878038360132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 1053928081825431563) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 8412697168098940895260) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430150867) (lf 8412679173491640680512) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 100064618610742) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446953) (lf 981902372551442472) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909840411) (lf 8634112172065223917654) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 8781559983183671934988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738724379) (lf 1026937269984591883) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 8486466138791496826924) (lf 4362575901) (lf 4362575901)) (node (lf 59930430971973) (lf 1130488178260787212) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424553) (lf 999900283084193824) (lf 3424553) (lf 3424553))) (node (node (lf 106113677910173) (lf 963856087935942684) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 8634103147273783115830) (lf 15369543813) (lf 15369543813)) (node (lf 136355080093924) (lf 1130496976098770982) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440993) (lf 8781650087062056714310) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 55528088969251) (lf 819740897981153308) (lf 55528088969251) (lf 55528088969251)) (node (lf 15638143175) (lf 116554675683386) (lf 15638143175) (lf 15638143175)) (node (lf 9224435015574619766954) (lf 101166881873968) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1663115) (lf 9328918568) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 94561892663336) (lf 33538124898317) (lf 33538124898317)) (node (lf 972894631594852500) (lf 1053947873438023744) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 119855827861562) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 1053968763756265512) (lf 12416491669) (lf 12416491669)) (node (lf 6510321693) (lf 1035953265466703968) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 8781370837496880168982) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187618913386528) (lf 9150638997438796218412) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 65428391780391) (lf 1130534358286712852) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1026906483658801180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 1053962166686400570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856929895) (lf 1130534361507938372) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 864785690750451719) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 1035927976698888232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804116066455) (lf 1026937269984690260) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 7453178237092054122508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416376981) (lf 136348502523962) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 864785690750566444) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 1053968764158951526) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489084556) (lf 136347495694347) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 8412580088802280210486) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1130496975293464602) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 972878686393663536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 8412670146501176623132) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970471896088716) (lf 1117021358502264890) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040902830) (lf 1130534363923857512) (lf 16040902830) (lf 16040902830))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 14564384981) (lf 8486484176279750525014) (lf 14564384981) (lf 14564384981)) (node (lf 761917) (lf 8781415867995595816972) (lf 761917) (lf 761917))) (node (node (lf 14564139145) (lf 1035933474257109003) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 8633941012189639344172) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 1130494775062216712) (lf 6778806307) (lf 6778806307)) (node (lf 3211553) (lf 882806692369694746) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 981884780768084022) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243881) (lf 1130514567882424352) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424599) (lf 1044943977549987910) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 94560953106443) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 9150566931048665137180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046450943836164) (lf 1026920779927552054) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494649641645491191824) (lf 1117010363385823272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12765570287955624935450) (lf 1117010363386036310) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 5903633724897170210836) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559535) (lf 8486484153190006341676) (lf 4362559535) (lf 4362559535)) (node (lf 107598678058756990325784612) (lf 1130496974353940492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244331) (lf 6494001601647080685604) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1035927977370370102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930564976683) (lf 1130512369261789222) (lf 59930564976683) (lf 59930564976683)) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 8043600157037493141532) (lf 11611185315) (lf 11611185315)) (node (lf 1908933) (lf 116555749425210) (lf 1908933) (lf 1908933)) (node (lf 7315742821) (lf 1130522265537675312) (lf 7315742821) (lf 7315742821))) (node (node (lf 9887652990688889487364) (lf 126453166161960) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90671650296583557193433100) (lf 94564442800168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232775721031) (lf 963886874932985940) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 7453151215494289850380) (lf 974935) (lf 974935))) (node (node (lf 10256777044238822162438) (lf 9328918586) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11946721428) (lf 1117021358502264872) (lf 11946721428) (lf 11946721428)) (node (lf 14832853149) (lf 1053968763756265568) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 7231916392896497319958) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477269) (lf 1117012562409111563) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 963870381587251254) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118569510) (lf 1130494776001740822) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1116978477548388380) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772246211) (lf 126450683084858) (lf 15772246211) (lf 15772246211)) (node (lf 7584211047) (lf 1071965570817966150) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433739) (lf 963864884028997643) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 116553870164008) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 1117009263874277460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956299961) (lf 8781343810401557757964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14563942551) (lf 954868679756480523) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 94564442914860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062686) (lf 137997837049864) (lf 14967062686) (lf 14967062686)) (node (lf 3326231) (lf 8781623039076013375510) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 1053967664244621323) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 9150449851752004452406) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1130512368456482842) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 8560181059691454447664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 85771235573788) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 954868680561950784) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 7453160220494521352200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570256915) (lf 864791193073483830) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 1035945568885276758) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 8560081960708442816524) (lf 2056413) (lf 2056413))) (node (node (lf 972878684649324680) (lf 105560632983563) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3959840811) (lf 954857685445673004) (lf 3959840811) (lf 3959840811)) (node (lf 15369789635) (lf 1130512367248523272) (lf 15369789635) (lf 15369789635)) (node (lf 3227941) (lf 1044936278955327514) (lf 3227941) (lf 3227941))) (node (node (lf 999887088878043286) (lf 1117021359777448042) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377182403) (lf 981884781841825846) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 1130494776941264932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 999917876880851032) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 100064886702120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 85769423945756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1044936277747367944) (lf 2056419) (lf 2056419))) (node (node (lf 10537312403) (lf 100064887177270) (lf 10537312403) (lf 10537312403)) (node (lf 11879694508) (lf 1053962166686400552) (lf 11879694508) (lf 11879694508)) (node (lf 122610245001371) (lf 119854284406874) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 7969687075554907602964) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 1026938371845161046) (lf 120407194837147) (lf 120407194837147)) (node (lf 532535) (lf 1026915279752134700) (lf 532535) (lf 532535)) (node (lf 130307766132901) (lf 1130514566540247052) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 8560081973902582349860) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 6715389547731715719196) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 1116992771199991862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535475786) (lf 1044926380867649574) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539301))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8043555121041219354652) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1026926274868150330) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 138001058709546) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 116557292929064) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 8486529200181396406336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 1220741) (lf 105562444922938) (lf 1220741) (lf 1220741)) (node (lf 3959873587) (lf 128649974775848) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 9150612001129799385178) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 972878684514615316) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 1035945571368353878) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 483359) (lf 8634103141776224976940) (lf 483359) (lf 483359)) (node (lf 1062977070777794724) (lf 1130491477332590612) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3178801) (lf 828755801064947750) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 819740901605031964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777801) (lf 1035945568885194810) (lf 1777801) (lf 1777801)) (node (lf 15906726117) (lf 138003608961118) (lf 15906726117) (lf 15906726117))) (node (node (lf 774704907278172292) (lf 136348502523944) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238059478307602444) (lf 1116987273641295912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 9150548947436481200212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7453160222693544607756) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282224791) (lf 128649974464519) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 8043600165833586163756) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034775) (lf 136347495825504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 972878684648833046) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 126452897726560) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1053942375476838454) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 1130522263792844822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 8560081977201117233194) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 8412580074508629049372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810635) (lf 1053967664244621370) (lf 1810635) (lf 1810635)) (node (lf 7449927759) (lf 1130534361910591562) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 128649974464552) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 8634112170965712289876) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531562716496056) (lf 7453232280287582666764) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563942549) (lf 981890277923356683) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 1116987273641410604) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348696) (lf 138004682154094) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293467) (lf 6272640667264605274138) (lf 3293467) (lf 3293467))) (node (node (lf 253979) (lf 1117018061242564708) (lf 253979) (lf 253979)) (node (lf 55531042021443) (lf 954863184077553718) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266164902) (lf 1130534358689366042) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 8781695110963702595632) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 85771235885084) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 963856089681149980) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 828752500516749320) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 1035944469373550632) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189259) (lf 8634103164865969160278) (lf 52233044189259) (lf 52233044189259)) (node (lf 974959) (lf 8191246158425383026700) (lf 974959) (lf 974959))) (node (node (lf 50029859676187) (lf 1116998270033264704) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 8043744281021662281772) (lf 4094124077) (lf 4094124077)) (node (lf 15772442819) (lf 666609718516678668) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 85765799608348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369543813) (lf 100063075106870) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 1130514568150859812) (lf 15638257893) (lf 15638257893)) (node (lf 3539291) (lf 1071984267011932264) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 1116998268757737530) (lf 1777863) (lf 1777863)) (node (lf 9224444023324234498250) (lf 1130525563669954602) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1155211) (lf 117657073008680) (lf 1155211) (lf 1155211)) (node (lf 33538124898341) (lf 9150638988642703196188) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 8634112159970596012096) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 6051198665889813790732) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 117656804573242) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1053967664244621352) (lf 12282388643) (lf 12282388643)) (node (lf 6241869909) (lf 1053962167089184858) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 7231844335302459260950) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1117010363385823243) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1035922479812231212) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 1130512368053829652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 8781442903887011250214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 963856087936090140) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 119853210615866) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130514570298343492) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 819749699509993516) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 981884780365135912) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 8634058127770183745620) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 6493947545257412608012) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 7516667915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 8633895976193365557292) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1053967664647323748) (lf 6510338079) (lf 6510338079)) (node (lf 3227925) (lf 7969876227838769135638) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682637) (lf 9060614240) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 7896071254737473241142) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 1130491477735243802) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 1071957877793341482) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7896161312436369653788) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613965) (lf 126451354222650) (lf 1613965) (lf 1613965)) (node (lf 131407344877742) (lf 1130531064717836382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473609) (lf 94565516541963) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 963875879145439272) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297302) (lf 9150639019429028773972) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 958525) (lf 7969759128750899150860) (lf 958525) (lf 958525))) (node (node (lf 12416458889) (lf 1026926274868150283) (lf 12416458889) (lf 12416458889)) (node (lf 1581241) (lf 864785692898099244) (lf 1581241) (lf 1581241)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 7453250302382673575962) (lf 3490077) (lf 3490077))) (node (node (lf 778271) (lf 126453166243942) (lf 778271) (lf 778271)) (node (lf 1459221259480481796) (lf 8486466144289054965814) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500755045) (lf 1130500274231050272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 1071964475802632260) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 85769423388683) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 8486484144393913319452) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 8486466149786613104704) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 8781397851398063046664) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 100062001020939) (lf 14161240211) (lf 14161240211)) (node (lf 62125695639569) (lf 117654187327528) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033349713947) (lf 1035945569556414550) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 8781623033578455236620) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 1035944469373550603) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 963864885774172204) (lf 4094009373) (lf 4094009373)) (node (lf 57731139018789) (lf 1130491476795719692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457321) (lf 1044936279357980704) (lf 3457321) (lf 3457321))) (node (node (lf 12953329823) (lf 981870486713860124) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1026920778115612726) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1130500274633703462) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 8781695125257353756746) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 7084369465202851627036) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 1026937269984591930) (lf 14564253833) (lf 14564253833)) (node (lf 9224444022773874507946) (lf 138001058758704) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1155085) (lf 125351036780555) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 864785690750451752) (lf 33538393350181) (lf 33538393350181)) (node (lf 990909030104334484) (lf 9150639008433912496192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832446984211) (lf 119852807700491) (lf 47832446984211) (lf 47832446984211)) (node (lf 12349489316) (lf 126451354222632) (lf 12349489316) (lf 12349489316)) (node (lf 6241820701) (lf 1053967664244621408) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 1053962168901124186) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288670369) (lf 1116987273641852972) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195197) (lf 972878685722574886) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1035913683047759900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 119854284357690) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 1130514570432561222) (lf 7584211051) (lf 7584211051))) (node (node (lf 647215) (lf 864785690750451723) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 100063074762792) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571270) (lf 1035944469373648980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583272) (lf 7969687071156861091852) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563860629) (lf 136347495383051) (lf 14563860629) (lf 14563860629)) (node (lf 828762948696850582) (lf 954857684640153644) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245099679) (lf 9150639029324633423974) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 8560181045397803286550) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 136348770959456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 8486367065097252634678) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 1130500273828397082) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 999900284157935664) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 8486457122796149047324) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 136347495825466) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877742) (lf 5460866824533992112136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812111379) (lf 100064618299446) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1035933474257109032) (lf 16040468655) (lf 16040468655)) (node (lf 16711885015) (lf 981902374027870294) (lf 16711885015) (lf 16711885015)) (node (lf 1711431637323710524) (lf 828759097855049740) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 828750302433935496) (lf 1053947873035026439) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094124083) (lf 864785693971841068) (lf 4094124083) (lf 4094124083)) (node (lf 7181492323) (lf 1130496974085505032) (lf 7181492323) (lf 7181492323)) (node (lf 3244321) (lf 909828290133966874) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 128650377510923) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8412697182392592056374) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 1130522264463933472) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490135) (lf 1071965575314260038) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1026906483659112476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 8486484164185122619456) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651))) (node (node (lf 1243039678052057092) (lf 1035927979182309430) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 91882494649641645491159056) (lf 119853210615848) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12765561280206010400794) (lf 1026940568519573594) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 6493929535256949604372) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 1117009265149542484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559519) (lf 8634058105779951190060) (lf 4362559519) (lf 4362559519)) (node (lf 107598678076771388835266596) (lf 1130500272888872972) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 828753601907441700) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1053928081825529884) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 9150620988537844842550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 819740900531290140) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613961) (lf 1117009263874179130) (lf 1613961) (lf 1613961)) (node (lf 7315742765) (lf 1130525564072607792) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 128649974317067) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 1026915279751708712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775720983) (lf 8412679184486756958292) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 7969660049559096819724) (lf 974903) (lf 974903))) (node (node (lf 10256777044239291965446) (lf 125351036928011) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12349374612) (lf 136347495825448) (lf 12349374612) (lf 12349374612)) (node (lf 1810645) (lf 126451354222688) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521677) (lf 1117012563684425818) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115221553312) (lf 981884780365168694) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407277777123) (lf 1130496975025029142) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7822284264148849655836) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772377291) (lf 128649974775866) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 1130534361642156102) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 119852807700520) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061472918) (lf 8486529211176512684116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 8781370831999322030092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376969) (lf 954868683447631936) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685179542) (lf 1026915279751823404) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14967029918) (lf 137999447662624) (lf 14967029918) (lf 14967029918)) (node (lf 3162395) (lf 8781695096670051434518) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 1053967666459263076) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 954863183003811894) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1130514567479771162) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 8781541988576371720240) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 864776899422322716) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 8043744272225569259548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 8412670166292385923136) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171752) (lf 828747002958528520) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 864791188308672523) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082866342) (lf 963886874261880872) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1777877) (lf 1053959967663194198) (lf 1777877) (lf 1777877)) (node (lf 2105581) (lf 909828289194442764) (lf 2105581) (lf 2105581))) (node (node (lf 972878685320429704) (lf 105562445316160) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3959840795) (lf 8412670155297269645356) (lf 3959840795) (lf 3959840795)) (node (lf 15369789603) (lf 1130514566271811592) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 1071957876719599642) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 136347495825419) (lf 1318945) (lf 1318945)) (node (lf 1745093) (lf 9150566945342316298294) (lf 1745093) (lf 1745093)) (node (lf 66528037642281) (lf 1130496975964553252) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 1044953873154637912) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188972292462395396) (lf 3892641803) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8633859947400709554314) (lf 1116978477548699676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043744303020015894674) (lf 1026926274868412480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 1071957875511640072) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670547) (lf 1116992772206690358) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995961004) (lf 119854284357672) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410684874907) (lf 1117012562409160794) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 8781343814799604269076) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 1026938369496236043) (lf 120407060603027) (lf 120407060603027)) (node (lf 532527) (lf 1053936877919010860) (lf 532527) (lf 532527)) (node (lf 1062977070778040516) (lf 1130525561656688652) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440941) (lf 972878685588357156) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 774704901707366428) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 954868679756480570) (lf 14430036163) (lf 14430036163)) (node (lf 13355938164705535475754) (lf 1130531060959739942) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 774704904257503260) (lf 12013854883) (lf 12013854883)) (node (lf 1630405) (lf 1035933474257109050) (lf 1630405) (lf 1630405)) (node (lf 131407411962027) (lf 1130511270018580522) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 116553870016523) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1035913683719208988) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 8634103152771341254720) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126035161941164210) (lf 5534689831825006821388) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295408773) (lf 116557292929082) (lf 14295408773) (lf 14295408773)) (node (lf 1499315) (lf 7516979240) (lf 1499315) (lf 1499315)) (node (lf 9224371956382669815962) (lf 8634112174264247173210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8559982887014198624278) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 117656804786262) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 450607) (lf 1026915280557473836) (lf 450607) (lf 450607)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 9150404801462079504412) (lf 15369281669) (lf 15369281669)) (node (lf 1908873) (lf 1053959967663112250) (lf 1908873) (lf 1908873)) (node (lf 1941739) (lf 138004280049768) (lf 1941739) (lf 1941739))) (node (node (lf 139275) (lf 136347495235595) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 100059450884136) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 981901273442500692) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 8781325796003048243212) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429708439) (lf 128649974464523) (lf 14429708439) (lf 14429708439)) (node (lf 11437512780695877238806) (lf 819749696624312364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338139) (lf 8634112179761805312100) (lf 6510338139) (lf 6510338139)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 126450683084811) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 100063074795574) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1130525562327777302) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 972878685991010346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8486367050803601473564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941707) (lf 125351842578490) (lf 1941707) (lf 1941707)) (node (lf 110620845065368920025317422) (lf 1130525566756962392) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 385067) (lf 7516667944) (lf 385067) (lf 385067)) (node (lf 66526963769431) (lf 1035944470044786772) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058409375531192) (lf 8191102043237306908684) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416360585) (lf 981890281211904064) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 1130480481410842632) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 828753601236353050) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1053968763756265483) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 9150539923744552026166) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 1130493677161185312) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 1035913683047514123) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 9150548916650155622428) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933395) (lf 8043744292016778559552) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 6272640657369000624136) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 963870385144250422) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 116555749425192) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398212635) (lf 1026938370301657174) (lf 51133398212635) (lf 51133398212635)) (node (lf 974943) (lf 8781541968785162420236) (lf 974943) (lf 974943))) (node (node (lf 32437539397651) (lf 963886877550231636) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 963864884700430380) (lf 4094124061) (lf 4094124061)) (node (lf 15772442787) (lf 1130484879725854732) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 891813892027105312) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207516225552) (lf 864776894657396764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369674949) (lf 1116992771199860790) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 1130525563267301412) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 8191264204709729747014) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 774704905331245084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1908935) (lf 963886874261880890) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234498218) (lf 1130531061228175402) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1269899) (lf 9060483112) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1116978477548830748) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217476) (lf 1035933474928508992) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 117653516009483) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 125351842578472) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 9150639022727563657306) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 7969714098252183502870) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 119856096346202) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575921) (lf 9150620983040286703660) (lf 4362575921) (lf 4362575921)) (node (lf 61029808365607) (lf 1130514567077117972) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 981870486714007580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1026940568519524410) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 1130525565414785092) (lf 1941677) (lf 1941677))) (node (node (lf 385035) (lf 94561892663307) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 100062001020968) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068487) (lf 981901274516242516) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117028512710705334) (lf 828747003226963980) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805764245) (lf 9329049658) (lf 10805764245) (lf 10805764245)) (node (lf 135802102669479) (lf 819749697698054188) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 9150639028225121796196) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 8560172038198548529174) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 7516979211) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 8043645207327418089526) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 1130493676758532122) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260741) (lf 8560199070791429079082) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 8043735265026314502172) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810573) (lf 1117019159478976570) (lf 1810573) (lf 1810573)) (node (lf 131407344877742) (lf 1071978764957499486) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288604689) (lf 94567329038380) (lf 3288604689) (lf 3288604689)) (node (lf 909359) (lf 981890277923356712) (lf 909359) (lf 909359)) (node (lf 14564384981) (lf 1117009263874408532) (lf 14564384981) (lf 14564384981)) (node (lf 893021) (lf 8191120057635816423436) (lf 893021) (lf 893021))) (node (node (lf 14563942537) (lf 1026926277485690944) (lf 14563942537) (lf 14563942537)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1130491476527284232) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 8191120065332397817882) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 10805829787) (lf 10805829787)) (node (lf 1459221260487139332) (lf 963870383332311094) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 57731273498665) (lf 1130511269347491872) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 972886383511928902) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 1116978477548142603) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 8634058096983858167836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 963875880890449984) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 100064887046198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 1026938369496236072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765570287955625001034) (lf 9150621006130030886998) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249009856) (lf 8560289126291302236172) (lf 17249009856) (lf 17249009856))) (node (node (lf 50031738707987) (lf 116557561593940) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658630518499585654812) (lf 981879283209945132) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 107598678076773038304280644) (lf 1130493675819008012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 1071957877122252832) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 85768349745180) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883331) (lf 9150611981338590085174) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 101166210785318) (lf 61030211084363) (lf 61030211084363)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 7822239228152575868956) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15637995657) (lf 1035944469373550650) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1130512369932877872) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 125353654517800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 954857684640038952) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573102740) (lf 1116998268758130752) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 119856096297018) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12349489300) (lf 1117019159478976552) (lf 12349489300) (lf 12349489300)) (node (lf 14832853205) (lf 125351842578528) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8560054944608236683286) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069837) (lf 119854284357643) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197695665) (lf 864791188308705334) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798918) (lf 1130491477466808342) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1053928081825677340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1117012562409111610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 1130525565549002822) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 1116992771199516712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 1053958868151566420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 8191048000041778364428) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805764233) (lf 136348770959418) (lf 10805764233) (lf 10805764233)) (node (lf 1107986675685277862) (lf 963864884029112364) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14967062742) (lf 1117019159479058534) (lf 14967062742) (lf 14967062742)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489035404) (lf 1035953265466703883) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 8633941017687197483062) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 138001058578458) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 1044936280431722544) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 819740903416971292) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 8634031075386093895708) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 7896161332227578953792) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946281) (lf 7453115184498247565320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812127763) (lf 100059450884107) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 1053947873035026472) (lf 11745452199) (lf 11745452199)) (node (lf 1777879) (lf 9150566962934502342742) (lf 1777879) (lf 1777879)) (node (lf 2105595) (lf 7453277316283856453644) (lf 2105595) (lf 2105595))) (node (node (lf 972865490509791368) (lf 1053947873035026443) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4094124075) (lf 9150449846254446313516) (lf 4094124075) (lf 4094124075)) (node (lf 15504023779) (lf 1130500272620437512) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 972878684917268506) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 128652189499498) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 8486484158687564480566) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 1130525562998865952) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178841) (lf 999910180299456586) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740061023700435124228) (lf 100064618266664) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 1035913683048071196) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 8634058116775067467840) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 972878683709308936) (lf 2023635) (lf 2023635))) (node (node (lf 1220755) (lf 1053942377691824182) (lf 1220755) (lf 1220755)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 1035947767908532314) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227907) (lf 8781325800401094754324) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 981902375571374166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532539) (lf 981879284283686956) (lf 532539) (lf 532539)) (node (lf 107598678076773038304034852) (lf 138001058463756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 8560054952304818077732) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 85769423487004) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 1053942375879884854) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 1130522264866586662) (lf 61030076604459) (lf 61030076604459)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 8412535038512355262492) (lf 15369281699) (lf 15369281699)) (node (lf 14564237449) (lf 981902372551442490) (lf 14564237449) (lf 14564237449)) (node (lf 7584194661) (lf 1130531061630828592) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537246853) (lf 128652189450280) (lf 10537246853) (lf 10537246853)) (node (lf 90673421184014633310388236) (lf 1035922479140667432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106488855) (lf 8486466160781729382484) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8191020978444014092300) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 125353654517818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 819749694074175532) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 1117019159478976608) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280076) (lf 125353386082400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441873584) (lf 100062001053750) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108608643271) (lf 1130500273559961622) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408193) (lf 8781559997477323096102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 7896071240443822080028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 7516979258) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 1130522267282505802) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 94567060471852) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 6442926120) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 8634103163766457532500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 8560027917512914272268) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563860617) (lf 963875882433953856) (lf 14563860617) (lf 14563860617)) (node (lf 1107986125593821334) (lf 1035922479140782124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610177982622) (lf 138000118751274) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195163) (lf 828750302701420570) (lf 3195163) (lf 3195163))) (node (node (lf 270367) (lf 125351842578443) (lf 270367) (lf 270367)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 999883787524096026) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 8191327243009885143088) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 963856088607408156) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449862223) (lf 8486457142587358347328) (lf 7449862223) (lf 7449862223)) (node (lf 13577312605488510992432) (lf 7305604282303086018568) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 981901273039798312) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 117655261151318) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 972878683977744396) (lf 2105565) (lf 2105565))) (node (node (lf 972878685320413320) (lf 1116998268757737479) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3959775259) (lf 8634031084182186917932) (lf 3959775259) (lf 3959775259)) (node (lf 15772475619) (lf 1130525561388253192) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 8191246166121964421146) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749213) (lf 136348770959472) (lf 35736342749213) (lf 35736342749213)) (node (lf 1876165) (lf 1026920777310273590) (lf 1876165) (lf 1876165)) (node (lf 13282160193960349040680) (lf 1130500274499485732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440987) (lf 1071975470918910040) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188972292932182022) (lf 9328607272) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1053937981860438154) (lf 8486529180390187106332) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 1035933474257371200) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 7453376393276635529224) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 1116992771199516683) (lf 14295408787) (lf 14295408787)) (node (lf 12886352046) (lf 1117012562409111592) (lf 12886352046) (lf 12886352046)) (node (lf 9224371956933029675210) (lf 8486529214475047567450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 6272640663966070390804) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 1026938372113596502) (lf 120407194820755) (lf 120407194820755)) (node (lf 532511) (lf 94565516967980) (lf 532511) (lf 532511)) (node (lf 1062977070778040484) (lf 1130534357749841932) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457325) (lf 999900283352629284) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 7084324429206577840156) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 963875879145439290) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164705535279146) (lf 1071947978631921702) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 15637995717) (lf 1053947873035026490) (lf 15637995717) (lf 15637995717)) (node (lf 131407411765419) (lf 1130512369530224682) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 117656804573224) (lf 352267) (lf 352267)) (node (lf 33538393350187) (lf 9150620974244193681436) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726246480931749908) (lf 1026926275673751616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 5682263784414951669772) (lf 991349) (lf 991349))) (node (node (lf 1745045) (lf 116553870163979) (lf 1745045) (lf 1745045)) (node (lf 1466531) (lf 136347495694376) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 1035947768579670106) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 6493974572352735019030) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 117657073221718) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 450591) (lf 9150611975841031946284) (lf 450591) (lf 450591)) (node (lf 61029942616135) (lf 1130496974890811412) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260721) (lf 7453277330577507614758) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 864776894657544220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143113) (lf 117655261069370) (lf 15638143113) (lf 15638143113)) (node (lf 15906726061) (lf 130854232694894) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 136348770959400) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 864791188308672552) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 8412697198885266473044) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 128652189450298) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 1035953266137808996) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 1044936278686892054) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 126453166162016) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 1130531059885998102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 999900283755282474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 864776897878818844) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663117) (lf 1117018059967332410) (lf 1663117) (lf 1663117)) (node (lf 131407411994799) (lf 1130534362850115672) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 136347495383080) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 9150621005030519259220) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 828755799320117260) (lf 2056427) (lf 2056427))) (node (node (lf 14563844233) (lf 105562176749632) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184567) (lf 7896071249239915102252) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348640) (lf 1130484879457419272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391773) (lf 8191102050933888303130) (lf 3391773) (lf 3391773))) (node (node (lf 253975) (lf 1053968765970890854) (lf 253975) (lf 253975)) (node (lf 1459221260487139394) (lf 8043744286519220420662) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 1130494776672829472) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 999906881764573252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 1053928081825431559) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 981870487116922908) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 963875879816708160) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 1117009263874179112) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905995) (lf 9150611998930776129622) (lf 52232909905995) (lf 52232909905995)) (node (lf 909407) (lf 8191264172823892541452) (lf 909407) (lf 909407))) (node (node (lf 50029725442067) (lf 116557293027412) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575917) (lf 8412679162496524402732) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 972878685319921696) (lf 3408169) (lf 3408169))) (node (node (lf 10805829789) (lf 954848888546983964) (lf 10805829789) (lf 10805829789)) (node (lf 14295801989) (lf 8486529194683838267446) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 1130534359360454692) (lf 16712016101) (lf 16712016101)) (node (lf 3408225) (lf 8781560015069509140550) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 981901273039798330) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 1130534359763107882) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1400971) (lf 6442778635) (lf 1400971) (lf 1400971)) (node (lf 59926403964965) (lf 819749693805658152) (lf 59926403964965) (lf 59926403964965)) (node (lf 990910679573217428) (lf 9150620994035402981440) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 6272559594774731063308) (lf 991351) (lf 991351))) (node (node (lf 14295408773) (lf 117657073008698) (lf 14295408773) (lf 14295408773)) (node (lf 12013838485) (lf 1117018059967332392) (lf 12013838485) (lf 12013838485)) (node (lf 6510321749) (lf 1117012562409291866) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8560009908611962896406) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 1035947770123173978) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362477601) (lf 1053936878321745964) (lf 4362477601) (lf 4362477601)) (node (lf 56631493189671) (lf 1130525562193559572) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 85768349892636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1035947767908483130) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1071964471306338372) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 94567328596012) (lf 647179) (lf 647179)) (node (lf 792728653582860428) (lf 1026920777309929512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 9150566961834990714964) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 136347495383047) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 9150404810258172526636) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087631) (lf 1117018059967430756) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 8781532967083465801750) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084564) (lf 136348502524000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 864791190456238134) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1130494776270176282) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 909828291610361904) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 954848889352650780) (lf 57727649128487) (lf 57727649128487)) (node (lf 1941645) (lf 128650377510970) (lf 1941645) (lf 1941645)) (node (lf 16040935598) (lf 1130534363252768862) (lf 16040935598) (lf 16040935598))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 105559559241768) (lf 11879702699) (lf 11879702699)) (node (lf 136903762043093) (lf 8412697199984778100822) (lf 136903762043093) (lf 136903762043093)) (node (lf 892989) (lf 8560054939110678544396) (lf 892989) (lf 892989))) (node (node (lf 14564139169) (lf 1035933476472012864) (lf 14564139169) (lf 14564139169)) (node (lf 2039993) (lf 8486367059599694495788) (lf 2039993) (lf 2039993)) (node (lf 7181475939) (lf 1130493675550572552) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 828759098794573850) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 1117019159478976523) (lf 10805829783) (lf 10805829783)) (node (lf 1614019) (lf 9150548930943806783542) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 1130512368859136032) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359063) (lf 999907981276201030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 981870488190664732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 981890278326222912) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 828759097586614280) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 1026920777309929483) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 117655261069352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765570287955625000986) (lf 9150639020528540401750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 8781650055176219508748) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362559543) (lf 8412697176895033917484) (lf 4362559543) (lf 4362559543)) (node (lf 107598678076773038304280612) (lf 1130494775330652172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 6272640672762163413028) (lf 3195179) (lf 3195179))) (node (node (lf 105563922088092) (lf 1026906483658653724) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687948871) (lf 8634112154473037873206) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084331) (lf 138001058676774) (lf 61030211084331) (lf 61030211084331)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 7896026204447548293148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1777861) (lf 1053958868151468090) (lf 1777861) (lf 1777861)) (node (lf 7584194667) (lf 1130514568956166192) (lf 7584194667) (lf 7584194667))) (node (node (lf 9887580933094851559428) (lf 126450682626059) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926672416805) (lf 981879282806915112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 7305577262904345001996) (lf 974951) (lf 974951))) (node (node (lf 10256777031044682629126) (lf 9060483130) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101167016476820) (lf 128650377510952) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810651) (lf 1117018059967332448) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1117012563415990362) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 954863182198292534) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 1130493676490096662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 1044936279760633894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 85769423634460) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504387) (lf 125351037239354) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929839) (lf 1130531063107223622) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 963864887317676076) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 105557411708968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 116555749523540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988130267224) (lf 8559982881516640485388) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416458903) (lf 954868683179196480) (lf 12416458903) (lf 12416458903)) (node (lf 1107986675685277846) (lf 981879282807029804) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610177982622) (lf 1117021358502314090) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293463) (lf 8560262110191096102934) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 864791191529979958) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1130511268944838682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 1071957878195994672) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 85765799510027) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 954848890426392604) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 8043735284817523802176) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946225) (lf 828744803935240200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422773267) (lf 100064886734902) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 105560632983592) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 1026938369496318038) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 8191147079233580695564) (lf 2056429) (lf 2056429))) (node (node (lf 972878685320429716) (lf 105562176880704) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094124059) (lf 7896161321232462676012) (lf 4094124059) (lf 4094124059)) (node (lf 15772459235) (lf 138001058430984) (lf 15772459235) (lf 15772459235)) (node (lf 3178789) (lf 999900282681540634) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 1117021358502264843) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 8634058111277509328950) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 1130534359092019232) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277145) (lf 1044946176573243466) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188959098322862084) (lf 100059182333963) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 1053928081825988636) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 981890279399964736) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 100063074762763) (lf 14295408787) (lf 14295408787)) (node (lf 105564995961004) (lf 1035947767908483112) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 1053962166686449754) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 117656804655190) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362526767) (lf 9150566939844758159404) (lf 4362526767) (lf 4362526767)) (node (lf 128108474425509) (lf 1130512367516958732) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375405) (lf 828759099465662500) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 1116978477548240924) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 9150639002936354357302) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 1130525563401519142) (lf 58830516477995) (lf 58830516477995)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8486322014807327686684) (lf 11611185285) (lf 11611185285)) (node (lf 15637979273) (lf 117654187327546) (lf 15637979273) (lf 15637979273)) (node (lf 7584194605) (lf 1130534360165761072) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988677) (lf 7516520459) (lf 11610988677) (lf 11610988677)) (node (lf 90673421238059478307651596) (lf 1053936877918584872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 8634040113371674230868) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 126450682773515) (lf 12282159251) (lf 12282159251)) (node (lf 3691405351) (lf 7084369473998944649260) (lf 3691405351) (lf 3691405351)) (node (lf 1810589) (lf 128650377511008) (lf 1810589) (lf 1810589)) (node (lf 3244303) (lf 8560081966206000955414) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 125351037239307) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441873568) (lf 1026920777309962294) (lf 140750441873568) (lf 140750441873568)) (node (lf 128108608643239) (lf 1130512368188047382) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 8191327237512327004198) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 8043645193033766928412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 136347495694394) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076833871) (lf 1130525565817438282) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 94564442800139) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 125351036928040) (lf 401455) (lf 401455)) (node (lf 1777753) (lf 1026937270790029396) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186360) (lf 6272640659568023879692) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14564139159) (lf 963875879145439243) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 1053936877918699564) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018337) (lf 138000521404464) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 7969714100451206758426) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 125353654616164) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8486457137089800208438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 1130525562596212762) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 8560289146082511536176) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929608) (lf 8412679153700431380508) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728595) (lf 8634031095177303195712) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 828750301493461000) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 116554675683368) (lf 35737416622121) (lf 35737416622121)) (node (lf 2040025) (lf 1117010363385905238) (lf 2040025) (lf 2040025)) (node (lf 1941725) (lf 1044936278015803404) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 1116998269764829248) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 954857686519414828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504007363) (lf 1130531058946473992) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8191264180520473935898) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613957) (lf 1035927976699232310) (lf 1613957) (lf 1613957)) (node (lf 13282196222757368004648) (lf 138001058660388) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473755) (lf 1044957171689521246) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122437) (lf 105557411561483) (lf 1122437) (lf 1122437)) (node (lf 1053936882281627786) (lf 8634103132980131954716) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51133264076869) (lf 105560633245760) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 1286293) (lf 1116992772475125814) (lf 1286293) (lf 1286293)) (node (lf 12886352044) (lf 125351037239336) (lf 12886352044) (lf 12886352044)) (node (lf 9224371956933029675162) (lf 8634103167064992415834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1035945571099918422) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3959873583) (lf 1116987273641721900) (lf 3959873583) (lf 3959873583)) (node (lf 1044961022799544484) (lf 1130485979774369812) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506477) (lf 1044936279626416164) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 7822194192156302082076) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 981890277923356730) (lf 15503909063) (lf 15503909063)) (node (lf 13355929156955920744490) (lf 1130534359494672422) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p37278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ba8c5c6d5028205141cf5189826204b41cf518787fe12f28bbc6c7124e41148b5834b0d921b546da9177073d1c0e38187cca30b0b448415183a09a15128c0c68f0d6545fe29f849b0a4212dc66d517d86960c4a8bdc84d0fb720fc3ed5179a1ca1dc28bbc1cd03da060a416c82f105945d639180b4a2e703bc18a47d38fa61fb442947c7907e1f1a8b8c0ff062945be1a5839ea2d314bc89751678d921b1c6188c511876310c62485250b96392a822c38b0d8e45a48b3476d8eda4114176516b8d8e45aa8b6c6c7167e0dd45a8516b980e45a61c086c706ea2ed28b3c379174545961398771104e1d7c8b1d0ff22c31614324515f811a1b1c13f827d006a02fc840515d81ba061a8adc1cd034945662e59010a12b074c84a5157811a1b2406e81a703091ca639488390e0d45566d885f51b7540968128d4aa2a71b24810515185760af46f4513188b21154898514f84a63762845c0b7211545361888d468c971b1c325514b9ba206ec6d05149822a03540688d808c87019c3908761016a190c11a513b906e1db26b6d13b1ada35c28a3d129007e01d28a2c6c90d8e38248238e06a28707dc2c98234a283209c3af513f8196031c6a2513d848e09346a7513b852a0a246ed51398ea644de4138708a24b019c1269124a26b17d46f951338d921b1c22b845b226337cc8238df0a25f019405a90e1023944b63648497093e14f46fb512b8b12164c71b51298d921b1c82384471aed449e06680cb1a99438e3638c8b0c72438a6b6c2851ad944960208074a24737cc2c98e32a24320e43895091a1220bba88fc6c90d8e36bc6dd8593208e36e280bc66f0da6405c41050a78ade19bc85387eea23b016c051511b810e019c0fb90ff04de44663ae911790721dba86fd0df0ebd445603390fea22706e40c680b5012e444638d88370e21443e045805101454376363863318911bfe22b845b1c651bf63dc80b50dfe1c92378c75b0ec61bc437e87050f6e437237bc6f7221b1c7c05a510b816a1c6c38f86f10dee1c143d990dda1ba01e2884c0b507e61c7c883c8270f6544163b187e50f6d440e03380691be144060f88280a1ff07dc11750fd9c2a43ee1d5849f07f143de36490f6a1f306946e550f7895e14f287ac6c90d8e115c22d90f39c2e411c70a5095811a4252878d0471c6943be3998114a1db36e48238dbaa1d701d4002811485e30bc405a50e981220302873d0e101691be637c80b4a1cb209c39950e38d8e324431e8c8c95ab1b1c56a863315ad438639990df904e1c7a37cc6f90e410bc639182f10f131bf43c450dd80120fca86dc5f51b41436604280871b61435e04581a92115435641b872ea1a7019402180c921a301d4847c0b5211e1c123a0c8110e81433e0fa80870896111c7188e43009e0e9c00d50cd87160782865d0bd0e9d43263b086f98df21cd408a50aba1561d6a84dc6c92126422484d50c7838204520d2c1a52169431641b875aa18720e439e50c1856e42fe0fe8280a17b20dc3d750bb816a1cf485cc8390e3942de0f080b5211e1d3a85ac6c9011a060a846d08d031a022c6be50b38de21c1403a50b18e6a20443b050af822a01d4856c72f215720dc38250a990721ca2853c84b10414296048843ea1471bf43b150a1909a427e41f8808a13b1d8c05a86fd0e4542563649094a13740847275099811a425284bc1f7045942560718186a1270bb4848c0b50f06423e41b871aa11b06240c5818d1b2235f4845c0590145422636486c708b21154843ce3b208e390a842cde7210707ec11e481d86861afa380c70110394206364907f811a061a83ec3db0a36123283dc205040e1a12381c703106541e60938338a0ef0c1418a50618da6151c830883ca0eb1a94839c3430d8141c635286eb068e1b02831d0630a8941be09384b8a0db07fc01d506b8a8a1a2c23087e90f921212834c1fd00b6089a3c5c84b0f15419e1a78314a0cb150c831c7c720c320fc3f3505f88d2134482ec51d0202123a82dc34b020e0c5235ac6870d69416628b86e0a0af1a8c26b90558dd6414e1a686c08f9320bc3e447d990961f62828c7d9109620a23e7c84b0f9d212633c901a902f1ba432d88491096205a827c543209b20b441787e8a09715ec36f848ca09312bc25580eca08f02441da843ea08b20dc3c150438f6a169e40887348b3b16742d38684a08318743448575207f1b4c3f9882f108107fe0ff82010d0940f63518534a077038423d503983a214da81bc6eb0d8940d635086c2a0670ec41d9830f0d0940c62709021204940be31686e0a05b0bf4815c0bf03dd40a61c982fca04f03d410c803aa0470b4c32844bb8ce212dc81144b5897619d425a50259ab613a46ae50238d8e3092810c1d10a71407e23984750d060c4c80ec225043a00ea80dc51f0dc1406636987d9202f212c41d501585ae09f2809c20304f1404634386b30ade403e41587f1907e1fc23bec29b0da61df440f8842a01b1a0c33a81d3066d402e2db8ff2a01314242775007905240164258848a00719fc33a85c10b760b6411e5001a00232dc2618cdca00313142638ca09fff1a1c34a86b49ffb0da41b58b52948f291c1b38a0c9ff711b4237803a9fef3fdc7fcc61b162d3fde1108aa09feb18d431b80b49fe7080c16a82449fe314242918fef88ce13b27f6c2e70c3e0a6a358c6870d61) (ReplayFast.packedGroup 6 0xa0c04a8d7a86ef075405f86c90d8e48a471f90471c6a116c3278e4e8227465486481cd03aa06dc05f80bb016e018c36486c7063a0ddc6fb8dd5239e03247058087058a420c6f2804303ea392c86980750e0a20dc3d786ef245238fc823843f1c6a00e41d182450036161408983f4a45302fc363845308ae38d472792278b6e194a725c37703aa0c748648df7210637948e78e0b02be46ac05f80bb016e1b243638257047a392c01c91e9087e393c908c5f51c7d0dde86481cd036e02fc05b80630d921b1c908915b1b8e44c4911921b1bd2457c1408283006a00e40fe8185087e37640c48df301120ddc41c8713012a35bc1538deb071e0afc129909286ef1c743a880b506ee078290dd0c92262456c0af91ab036e02fc03186c7010e0b1405a871f104e1ecc90d8df30bea48963278dfea44700fc0208d6f22ae3612910c063243f011403b521ba19244c48ca80b700c61b243639047087e37c490cc3a3093e0fc2898c6c90d8e44c2908c0bf0d8e4844909c45d0c9e4222908d219008648443d988270e3e1ebc41b8705239e07340db806324363724064807504ae484c706808923d202d490ec2cd1c1d486e90887b3104e1c7c0af91ab039a06dc05f80630d8e021c16280b50192484c8fbc5f523ed486690887b3104e1c7c18e81cd036e018c84192151b8a021c16280c90169485e1c782f2a42b473c8418ddaa4234844909d1cf063a07340db80bf017602dc03186c90d8e08f401a8039030a10fc0c48dd11c12032404382c5016a1c6c41b874f06f20782908d1cf063a46540af91ab039a06dc05f80bb00c6022490885f51b920b348418ddb21a6095c1218e0d0b0a16ac87d8e06a10702fc05d9082a4230c748ca80bf0176018c9089213242a161487d90850b6e420c6f05085863a02fc05d9084a42b02fc05d86c7048a194c0fd8de6a42702248e79195039a06dc05f86c7242a194c04491cf00c6161487d85b71b9e484c70352159bae383c909c2c521a5484605f80bb00c608f412181fb0b0a43ec71b8e3b1bce16ac12b8e509c6f16dc8f48de104ae38da907c585047d47ee1c582fca3d302fc36385a50ca5440605f80b70d8e425c11691011b3543268ca81cd00e643248f491f58192449c6e551e9a19247d484a867d0ce208a419e815f235607340ea81b7017e018c8fd824d0492386c6e58ddd23d2204439a8755240a482c8f751fba3ea06dc16490aea3f302fc05b86c7212e08b48808dc8a15f018c87587e50ec608b400a8007215d43268fa81d5036e02fc05b80630d8e47ec16490c923f243ac3f28763212e08b48808e0aa1d7018c386873721d543268fd82c923ea07340db80bf00c603240618d6b22ae0a9c6c18dc901a2432484b51f9a3f60b248fa81b7017e018c36391f910221c843b0822d046600442c280b50ca6483622e9088a3f347d4906920523f1437e86f8232a3f3073405f86c723f148368fd91f5212a19f43388229067a1b24555520b8d9248261ba8b9aa40f37448238dcea40b1d5439a81b7016e018c36481150236033c29181850312078a8fdc0bf05fa073412491fd03aa02fc363838b23f648146f2864f0dce379a902c1d5239a382c8e680bf0d8e193c901c6e71c1d48064088796a3ff37248e68dc4a3fb02fc06480c31b8a35ac15582f8a3f747d40af91ab039a07540db80bf00c61b1c8f488110e6a1d548f78dd523f31b9c8fbc64f1bad47be0db80b700c61b2408a81e1019e47ba8fac323232947ce1c08900a32b02fc8ca51f18c9e36a28f7c189030947b61918d9ca19b06dc05f86d7056a371486682f6a3d30b0c0fb80870d8e1c843b080b5046a161431f865323d147ae06480c31b5635a41c982ab05fd47a68448e4ea3cf03540e0808706ba0c8c0b791c121ca1cfa85fd045180d42e600d80b521721bca3bac7e50ee937763638ddd1c02023c85f51e58d8e07dc8f2838906ba1b9c8ec8dc2a3cb1b1c3ca8799104e1f943af8723046a02d42c2845d2112478e1698652a3bf477c6e151cd83fa47328f0c43f1bc5477e1ae8e0ea3bb10fc70b47ab904e1eaa3dcc79b0f71476e15c82a7058a37a2153c08b0d8e0a9c13e51338d8e44cc6ff91d985a6193a8ebc7e50e85444688880b4a3ab1c7405a515b8192030c6e3915b1add474e06980d11b5e42546cc51498d92452408a808d019e06128e8c35d1c01473e0479196a39b1b1c04782a504fd472e89c81e0a3930d740b751c794860dd451851c58192030c6e58dc5233635aa8e1d1370e29470606a8114a37f0d7413651bd8a12119c29184eea37701bc8c251b9a12a19f4338833d236f0b4417e51b5810e09b28d9d18104b61dac41851818d0e46028d8c2d105ed46be1b382e3072146b61678280a32f1b1c8cb51ab830646741a090950cfa19c419b478d907e1e328d4c063019206ec0f0811521ca1d4a8d3c6c90a6945fe33886c70cf645fa8d2c33f066d468e3f28718a34336b48cfc2ab05ed46760c183411b69466e04582ab223946661078318a32f080c16a82808df71dd400d87e50df5465684a86c703aa193c8c9cda50dce36a28c8c2d10479463e35991778da620ac41f883c8ed7207c3b5418383060e048bb516f8ce219ec25e81390965060e822916b0d921b1c5eb88f522de07b40f5818317c214948108dbea31b008402881b5030945be822916b0daa)) (q (ReplayFast.packedGroup 6 0x48c437386c72136477c8f2c28304f9465608980bf0d8e4814373864f1b85377e05f864e9bbb0c8c1648113036e018c12682491bba36ac9028db51b6636b41c991cd23d6236c8f28db09bbb09241268323059206dc05f80630d8e02146ee8dcb23fa47fc0fb835d07121e543cb882710221d7c3218235232a375a6eec249049a0c8c0e88ddd2436388c1c98e1a9bbb02fc918835d1bba377c1c991db0a4a2eba6efce03239a377a918c6c923eb47d45cd50e38596018c06580b50e361c7c41b88270f061d7c179822f0c621614871522f817e48b6363864e904720fc411866ea457018c0db91f90ec61f9439b91c0a3ef0e2c6c282310222044c33e867106460cf48fb920506ee486c91251a3810a0b2405f80b700c61b1c1ae81691c160a0413e82a703e20a0c6bd822d018600fc04a91a30ec548961ba8aa4a43702fc12682fd1c350dde0428323059206dc05f806303a2470439a88110ec21dcc8fc824d0492372c8ff82f703ee0dda909c28304d9482e4138733238148166df81d11b5547de191920b06ea47d62928b9c97330de45cc51ef86f2482a6c2c0bf0d8e361491251db8d92474e5d6838117fd36161188dc703a20dfe3738df684cb018c124804300e908c66c281b706fe032416490af04924684088867d0ce20cf41328113017e1b2433c86c7046246ac6d98dad239a36c43278dc322aa17d4823911f0b8a2f5e3198bf0846306dc06482c9215e09240ed80bf00c61b2436a86c7010a03548e091a90e6a1ccc408882704621c843ca83a1016a0e24327835d02d243345eb863517b136161bf81db0222044c0ec8265019206dc05f80631b5e03548e091d323521ccc6b781890316209c6c287952116476c6f482c523cf0d741c4437f83b6044408981d904ca032405f8063064636bc04291d31ade0dfc0c4818b1b0a422c14191db1bd20b141ae91e723363764384c04303ea09b43b888270e1201da8f3cd851bde1b5c18882b0a3b70a0c03182a7055237ac6ec82bf04a6010c17680750f0f44dc3c2437fa3a635bc0898daf04ca03240db80bf016e018c36381e122a21d541bf835d102237a43c3828104fa0a9c0fe82831bd6376412982eca3a7044c6d7808504ca03240db80bf016e018c363818d03c245443aa835d102237a438b827d050600fc04a515181aa02140b790ef8d921cfc4138733022e432624b853484cb0de41c580c9022606dc05f806304ca08c46d7808523821cbc39a883710221c443828721219202d48a88dd9008601d41298deb05ee476c14190ef1add454606480b700c6474c03a803d007e35bc8cd80a31bd60aa48a851d3822636bc042838b019202fc16f8deb23360bdc6b78283226700fc87750c9871e44cc6f54231822606dc05f91a104620bf46d94231836e468411880c900c602148e0872f0e6a20dc40887050e421d848ad8d73219200fc1248074a343032412682bd215d46562c28652a2b702fc17e50ef831a0252866ce0f239a379a1bbc283237d08c606481b7017e018c1bb808523821cbc39a883710221c1439087610462093412482fd219306dc05f86c71bba07dc16180b5046a43d42c28e4b8ca6387a132c38b03b6044c36c81b104ca0ddc04286d903b6044c0d88063036e0ddc8e0872f106e1c1439a88110ec208c4124824d0e66209c39f80d5031202fc0b78e4b1bba098c8e84e4b817e0a9c8cf91e71bb508c606481b7017e018c36390af00ea0af416182cb000e010c6ee8231054e16143298e0e86ef032408981b7017e0ddc85782bd058636cc1538db086ef044c05f824d049246846d942658db2076c08981b10312032408881b700c636bc04280d523821cd43998811104e1c8439f816f02e209942238df284cb02140db867d0ce20cf48228371085a02d2089c1b7017e02dc364867d0ce21b1c84a81d5039a43248ca811304ca0cf48ad8df71b8e488c90d8de922be0a0414180350072061421f81891be602241bb838f241637ac90282a7102235bc38b809486ef488c8ad81e123521d548e988111b0a1c5c8ab80951add099605f86c7239e0ddc725921304c9392e0438083011235c43d7c4471c1109968e78113232a07340db806304ca37240648e4b016a1c7c3d78827000a43ba725d1cf017e1b1c166864f1c1d1ebe8ca81cd239e37240648377022606dc05f80b700c61b2438d871f106e209c388874f0e6604548f780cf07160e3c0c28e0103120bdc8fb8283012909967258113232a06dc0318265000a1eba132ce4b022646540db80b700c61b241328185019e1ebe08a873510221c843d74e4b81864332132c1cd00e609948fa8265058a06241bb8113232a07340db8063016a1c6c38f91f7106e209c725874f0e660a2408d922b1b9509960c48377036e018c13290cd0f5e47de0899195039a06dc031871b0e3e20dc413874f0e66045408d80d123ee48ae29381e2a3ef35ac8ab8d82a19b057c8d581cd017e1b1c0648d6b088e47dc6e842658312473c0af91ab039a06dc03186d90daa024c06181b51c960a0c132828d016a1c6c41b874f23624334188839e9c97030c0db8063012a1c4c41c871d0f5f0b1405a4377a39e044c8ca81cd03aa06dc05f80b700c61b246ea8e0b0192021c1628377016a1c6c38f8837104e1c443a7873323de04541c5838f019e00140688e1b030a363c17b818922ae) (q (ReplayFast.packedGroup 6 0x1b9c70d416d817e1b1c327816ca113096456ac063221505b656a8215239e0afc0b6811321b206dc03186d50d8e422487680b522021c7c6d58dc90742209c1ae8c070f6617d48a350ed88ae43b2880c1d102da08548e782bf15aa422408990d9036e018c05a871b0e4220dc40887830f2e1b9c9028e0b06ba0e2418e908322023792844c113042a473c86c81b700c6375c70791df03a2393c84480b50e361c8441b88110f061e5c1c490852203094c14282ec95ab08548e782bf02da044c86c81b7016e018c36486c715aa370c6eb91df039e07446d48e4f01aa422405a871d0e3e20e4413873d0f6605d42748e43208e10fc90c8e3a95ab018c089821502da473c15f90d9036e2b5488085f521da02d438f88270f66451e87680b700c61b2436386e70c7a46540e88dd1208e10fc8a38dcea32b02dc03186c90d8e38fc823843f1c6a451e1d183f2a1db1b2436391a308ba43b2899c3d70b012b5686c919d15aa44066e490f183a242763738e0a95ab06dc36486c706ba1b9c56a909d0ede20e438e80b5234643b622d81d11fe9438e8238e3ea13b1b1c13882e315852b5622b80b50e3a20e43b787bd04e60064219416d871e085436380bf0c9e1b540ed83a102da2b548e782bf02261b5c84e8dc31c1e361415881fb042a473c08991df1b8606dc05f80bb00c608f4714831d06560e246d4920b0f2942760898215239e43640db80bf017602dc03186c90d8e18ec8498253213a08f490a916b007207ec2fa91e0a13b044c10a91cf21b206dc031863b016a1c8440887970e3620dc3a786c90d8e0c741c48633233a31d40b481e095ab0b941738ab705ca0b9c36380bf0c9e044c10a91cf15aa477a0b6c6d503b6085436380bf0c9e0e848e781130d9242741c78c77181232441338e0f1b621b9c0b681690702382c0eb91a91b35427610a91cf0d8e02fc32782bf0daa076c1d08113036e018c1c790d90d8e0bc46048c910c82477a37fc6ff1c76114c721509b8e3602d26c2c38f06ba2cc210ac0bf0d8e193c10a4757a1b236c40fb863e8e471b24363845508b243b21bbce1d0b46385210ac21504630b341648dfe842b1c8c11881cf06ee044c0db80bf016e018c3638d851bfe370c6eb8e4f2112021405a871b106e1d5c84d8e0f050209f40f881fd0506379c12480430429426e0898dc3010a06dc0319089016a1c7441c876f0e7a0d740fb826d050642340b78173000a13a472191131bbb111c6be4d858e460ddc08986c90d8e1b9c6fb8dbf1b0a382c1ae8ddd08ae116c7fad0f11c7d37766c28e0b03ee044c6df8085036e02dc03186c90d8e02d438e871f1072209c3b787b304e617d471f9047087e38d41d1859307e536160898dbf010a06dc05f80b700c61b243638281007207f421f8de51c7e0924021845721a11c6636486c70e312a962fa8c308e4708c40e78377022602fc36486c70192032c0618dab1baa375c6e58d6b054e111c6e487199ba20d742fa84e9186118fe84e822e846308c405f86c723e208c41bb86e71b490dde11881130cfa19c436381d7067a364c6cc8377049a09246ce8d97239a366c1ae922f1b5218fc115863d174518fe11881d71b320ddc1268d9d245e044c6c982491b2e47346cd835d0e32021416481d11b2a03240db80630c7e36a436486790ce21b1c1398c490ede171441c90470e3a368422b80b48c7f075c1188d9906ee09346ce922f1b52044c6c982491b2e47346cd835d0c7e18cc625463f8d9219e433886c71b5217142fa90471b410dde11881d71b3207446ca867d0ce20cf405f86c706ee41148f791f10e32044c6c98085059203240db80630c7e1d8c3f287230e1a02d4216845b228e368231fc2c906f208b21bbc23103ae366438c81131b26021416481d11b2a032433e8671067a06dc05f80630d921b1c1bb822f0b0a18fc3298d9d1b52164c6cf90471b42115c05a871b0e3a20dc41c87110ede2a946cd835d0bea09ca31fc7190226364c04281b70daa0b741d0916b245e36a431f90e28e3302fc05b86c703e207dc1408d9a86ef018c11881d70226364c6cc81d11b2a03241bb8085059219f4338833d036e02fc36a86c70ec61d6c3f288370e461e0c38c91ed07420bcc8b58ff523e11c660eb823103a2365406481131b2602146cc82c9036e018c3b187e50e4602d43af88270ee21c6405f86c7154a366c0fb835d04e619048f84aa58226075c6c9808503a2365406480bf016e1b1c13e82a7050644cc6b34377810a0b240db80bf016e1b2436391010ec61d7c3f288270e461e5405a838906ba366c1408039087e368422b91f0846306dc05f80630cfa19c408882311b0a47dc1648323067a37748ca8aa523d6030c84d81d106ee47e46b5875f054e209c6e4879523cd426e19181112136035419182c9017e02dc03186c724620d748fe8233045a16140f886530502480a8fec1b70d921d8c3f28737023a149c2968bd0a3d706dc19182c91bba42ba8d1c6c90d8e115c22d9206a137044c0ec8e231c360e4c8ed91a317292a961188d8523ee0c8c088867d0ce20cf46ee919500c60b74065922f21360ddc5528e4e86ef465436a81d107420dda552c085059247ac705835d154947ae0db80bf016e1b24363828104fa00e4141843f2126115c71f509b80c60b241918ddd019648bc8ca8085022606dc05f80b72456) (ReplayFast.packedGroup 6 0x1bec1394167842a044c05f86c90d8e38140b38db9208e420c8ff41679c0a044c10a91cf21b206dc05f806302ce05b40e781d12192485405a871d10721cf43b787bd0e12420c36386c90e12411c90791f11aef47a46d447099b3e47a4703416d82ce38140898215239e43640db80bf00c61b24363915103ae4324917816d0e12411c6bb8d8b0e7a20e438e90ed0169362e1ae81729aef02fc10a8e052192044c8e790d9036e018c7068d8b016905b6917915103ae059c7028113042a473c86c81b700c61b2436381891bb605b46bb904721de03541ae8c3102ea190439f8dd7104e063437a87331afa470486790849aef373c37f818d225105b60c48ddb245e02fc10a8e0522a243240eb816702da044c8e790d9036e018c36486c7016a1c7441c873d0ede1ef48468d77208e47c68d191e981aa0d740ba51c9801201da8d1cda1085e10d26bbc35d1aed376e91780bf042a38148a890c903ae473c7068ddaa2a308548a880bf1c0a43228a8d22f042a05b4702921502ce044c8e790d9036e018c05a871d10721dbc39e90d9036e45440b9835d241d45460db920f211a1b24363835d1aee30c4823910b8dce4842846cdd7211a0d741418175002a09b2392c7250169059e7028113042a473c86c81b7017e018c36486c702ce07448649193242a02d438e88390e7a1dbc3de922f1b1e411c6f18de121e31b9c71f50db9b4a13a46d04de39c9e13a48434d8f9c761b9c71a41679c0a08540db80bf0d921b1c6c781d702ce43246f190db0e12411c84190ed86ba43b4877cda908ae3682876c06322a11c260eb8e05022608548e790d9036e018c6cf870901aa43ba86dd1cf1c0e420c70650c9858a473c703908323d5378e0b38d8f03ae38140898215239e43640db80bf00c61b2436380b50e3a20e439e876f0e12411c8418d8b1bc605bc00a80d504e6436c6d44de39b1e059c1ae8d8b8e3e209c399871b106e1d3c10a91cf23e23722384cd9f1c0e03548e441679b1648bc0b390ed1bad059e10a91cf1c0a38340598169031205b408990d900c6062c0c6816708ae44a46c68d792336422c6f182830e11059e0c680b302ce05a4843908d1afa10b414182ab04e2379c86787711c6f209c37a4e0da28a115c7074d8b9b1e075c10a91cf1c6e47ac6c781d71c6e05a40c48e0502da044c10a91cf21b206dc03186c90d8e02d438e871f1072209c39e876f0f7a1ccc6ed8d77208e362c6eb8dd11bc310bc8854d8b82ce05a40c481d702da044c10a91cf21b206dc364818b031a362c86490f09b1735fc6b3919b23d135de0c48dcf031606346c58d772336422c8d18de09bb7044c10a91cf21b206dc03180b50e3e209c399871b106e1d3c702816d017e02ec7038dc91b36383c8fb919b2382376c18e90d304ae090c2d58e0c9c6f0624702816d022608548e790d9036e02fc36386532106373c6cf8e07031a0b146bb919b1c6e434c6f04d8f842a381490a91cf2326044c86c81b700c61b24363835d058a02d46c7871d10721cf43b7922f02de005413992131c6a393c8239210a42738149095215817e1b24363922d241a38d491490e29b1f062410a91cf1c0a464c162835d022643640db80630d921b1c05a871d10721dbc91792131c6a393c6ea90470316063471f8d8f1af617d4845828304e1484e27486e7210f1b243639086a32745142748e0aa13b436484e817501aa464a84ed1df06ba4272907d09d1c1d482e8c28311066d47a66cd8d671b2e422c8d1c1f5242543c603181169c0b044c10a91cf21b2468c0db8063245e47ac05a871f104e1ccc38d88370e9e47a48ff920b1c1e38248788dc923ee38148f8909c9c0b0eac38e88390f7a1bcc38d88370f4e1c148d1816d022608548e790d900c606248cd8ddb0086112c7028431079601e40b382110035482e91791e923fe044c10a91cf21b2468c0db806323d602d438e88390ede0d74907826d0506482a907d22f23d247fc1ae8113042a473c86c91a3036e018c8f580b50e4220443cb816d017e02ec0f891cf23d608f418e91fb0711482e0b69207817e0be28ffc215239e044c8fed1ab22aa370a21ac5f5086947e61ad8357202d47c60898215239e36c40db806323e147de10a91cf1b92044c6d881b700c635c40c686e71c1647c60eb8d9b238245441b781e0a3d70b1490e51e9a34648bc0898215239e43640db80bf017602dc03186c90d8e10fc8f58e0f059a47a28f5d1a3022608548e790d9036e02fc05d8063058a47a605a871f104e1ecc1d1803900c6478690783f2a3bb487c6db51a9863a08f28d1d22f07d608548e78113036e018c22d84590dfe370c7078e4f088e07440eb8d7d06ba375c6d4818d22a1465624b914781aa045a725c43f1c1105b60b680bf0d8e392c87a864f1c3d392e10a91cf02da380416281131b6643640db80bf00c61b2436380b50e3a20e439e876f0f7a392c70a90471c2e10bc8418e1f221717d421950838d8e489a217c2c506ba005c00c8175085e09ca725c113042a473c86c816d1c020b140db8063016a1c7c41387b3016e1b2436390831c3a392c1f983a307564772725c0bf0d8e16142c38e4aa1071c7c4138733022605b46d98215239e38041ae81b700c61b5c8f48e1f2216372c3738e1b03ae367406a811522a20c740c4818b031a36246b990830562422a885c1d12203)))) (q (q (ReplayFast.packedGroup 6 0x5d2921c063248302d438d88370e0a01e4003863ea47f37dc3738dfea47b37a41538d6ea47720e43de8430a1c302d48708116a47302d438d871f106e209c38287b300ee00241f842158d8e085291bc6c90d8e429291ac639246516462c89233a1ba312a918c323245717d45d1522780de0b44060521f8d9240846e5521d8d9240846e482a71ad5486e70782a71af9378639e876f0f7a3782841c2d9210548661c78c06a42b1924909c0630b0a18fc126825106ed0a5e0e18085052d37860e180851bc1484616c922c9013202441f920b909a1ba28ffc2cf0181465608980630d9237c487b8d99232a14f28fbc6c90a7147c61d58063016a1c7c41387b302261b248f84ddb859e376a8ecc2cd010a070c03180b50e3e209c3d981130d9238246f491f71c0e43dc8ec8d9aa3ef044c03186c9075647c62c991e9a38a0fe20b5cddd02d5476629e80d50646472624b912ea38b125c29e50cd8e3620dc3828e0f011e465c6ff82652199467e16c864ea19f0934722c323215d38b615f82c91bd5379616b8e449bbb1b2408985388b1b1b1c8ec429781aa0c8c897416b82d6377414b858d1b17362c04281c31bc9362e0618d8a9bcb393c16386c70d92411c71a845b00c602d438d88370e22379470d84471c5a35ea6f2c6c70d92411c7278e3508b60b1c03180b50e3620dc382871f104e1ecc6f2811305a235da6f2ce4f1c6a116c0318df70b2647241f9458d82d6377472786c70d920a5c8238e3508b602440428e0b232e37dc16585931bca070c2c64de59bba382c14b80cb219e0b3c70d458d8122465c6fb86c70d92411c71a858d15aa093470d458d82260b3c6bb429782d637747278e3f052e032406580c31baa386c6bd82a71c1617d41ae8de50b19464e2c38c489bcb0b448148e228b1b1b1c727838d0b1a164631c8c4e8b1b19e433886c7189210342de438d9bee393c33c86710d8e38d42e2831f8b263122153c2cf054d0a5e6ee8e3f02d637747278457010a018c0e182cd016a1c7441c873d0ede1ef414b91cf1bc2382a14bc16b1bba393c22b80850386018c16680b50e3a20e43b78df7052e382c2fa835d03ee09ca14bcddd1bee05ac7278457010a070c03182cd016a139427591931c36093414b8457016a1c7441c87bd0c6618e421980190c7d0a5e04782cd016a1c7c413875f0e3620dc3c18d410d8e0bcc848838d050609fc0f881fd0c7e08b46f285910b1a0c7c14b9016a327023c38d88370e22377404286c7059e0a9c13e8d7b05064222716c28921113776716816b2326024436486c7087e0e8c15c9047241a07140428063233e02d406186e71bb9467e373871f104e1ecc90680631c7614b41f84d7781221b243638d76a32738b436386c90122044c6bbcd77087d45962b38226a1db018c6ff8e1f1c6209340228078a19f024408986c70186376c38c5089807e0262716c16b09d214be3738e4282d7021403186c90d8e05ac2979089012212ec21f8e0b075e38b402284471af6030c91682b905a60b6470d8df7051207dc126826d00f244dc3b850898a5e05ac04280630d8e38fc91682b905a60b6416b8e1b1bee382c06581f7049a070c844842d22c9422603186c7210b458431f46f78196114c844452fa45a0b5c16c82d3057202e427481c5010a1b243639085208e111c21f83a3219e454403186c70c92161437b8df10a5e385237bc06308b21bdc87651518196030c6b950ed80c61ecc1f950cf89d2071404280630e3238048a28de9018600fc22c824d21a1421616b82d905a60ae40318e091c2e37cc065852f849a07dc36386490b0a14bc31f4e4b849a18fa722c6c7011e376e140802b1bb5378e1448d849bb7023c06046fb800a01da0b5c16b0df535de01680c082d713a436486c706ba05ac0158027005a02f41408e4a8df71b1c1ae81671c1505ae363835d02d6059c8c944bb811e1b1c16b828100721b2421f416b86ba13a40b4816b010a044c031845902da382438c8091018600fc06080970572444210ac2b90c9d05b6363816785ae193a089c6c7017e044c0b380c302da35a4223864f23fd05b60b380c3017e1b2436386fb03a205b489484bb245a376c10a8e3f1c9e0d7455242158dce12ec3648de3042a30742938c2a842b06dc0898215239e436425d86fb039e376c05f922d1aee1cfc41387331b5203540318e0d892e045a6f1c35d1bb702fc10a922d0df607443d7d1cf241d12ee0b380c302da44a437d81d1017e48b46f190f102da1bec0e880bf042a48b46f191cf23260d740e7867d0ce21b1c33d84e90bea38d42058e45097607ac6038c3b208a131419b834918a105b637d81d1039e059c0618215239e1b2433886c70cf60fac25e922f02da483c1ae8c31183a38142fa8ddb0f5d3816727849f1b5105b691786fb03a2059c06180cb1bb61ebc274816d1c35376e6ee86e71b17111c6bd47afa1e2390a0b6c215239e059c06186fb03a21c641ae81cf0f5e035491780a90226436405f83ab09d2393c6bd85f502da37948cd81e9233d1ebe86d84471acd1c667058d7109d21eba384c49f18391bee0b380c9018635ac2238dd10df60e9c2258dcc8df7059c06480c31ad6111c6e88215239e37249178dd70bea032c6e580a90226436405d86d90cfa19c438c835d1baa075c6ca80d502da47146e2920b035d05b6031804303ea) (ReplayFast.packedGroup 6 0x363c6ff4ff5838e36a46d08e1d8bea366a6c7c323022935f66eb81a51af92a9670785931bd1263e06b89119b861ebe3738dbe84db0b141648de8832b02340c38029018105ce85e870482d7071c0e58da5212a36fa06bc0d7019603240b9826d022605ac3d781950d920d7448a92268f5f0654131816b01ae05cc06486c90d8e0d7461887af07d6411c48886e70bea2a948108dd092231b243d7816b032a0d740b98dff157605cc128840d1ca11ebe364816b032a0d740b986790ce217146178abb02e61b240b586c7186218f46ff80d70192375c33e8671045638a45cd876f826e0cf20cac0d7019605cc064819504db487c880419581ae030c0b980c9243a1ebc06b80c3247a032490e81732436044c0b5826d1b1e01c40ca426d8d9219e433883eb0b2617144c7819482e7035c065816b02261b242c6817322a2022c1ae891101820b646f5826d1c2a2aec06b80cb04a2103470e426d8b1a035c065811302e60d741f580d7019603246e5921f02d61b24709916f026e432460e416d9c2e115470d40d782da035c0b586c90daa1b1c136876f241a0dfc1ae8c310c82393c81083a11bae37761c78bfe8edf48446ee876f04da035c0b581130d9219f433886d506ba3fd481083a10f7a2ffc19e838f21ee373a7facff50d9205ac136835d0ede37dc1268aba9feb05b43b79131049a09b41ae816b0d922aea6eec76f04da05b422c845301ae05ac1ae8ddd04c61b2436b8e3f088e0acc6bd8d8b85122cda3b7d21101ae05b40b581130d9219f433886d50ede385487984551c36408487b83a1067a1ef68f791da8edf05b406b84591bba386a136c16d01ae05ac136920d06fe163c22d84571bba1bea39ec38f23b51bee36486c71fe9163e36486d51c1e393c0479197204237fc1d08dd7049a0e3c566437fa1ea387a136c16d022637941bf914508aa09b21bfc45904db377470541739bca38020b6c6fb02d602140898063038605b48e782bf016a1c7441c873d0ede1ef41bf858f1b160afc0e180850d921b1c1ae8c31122a05d40b9801501a603540c4826d05060a241429129210e468c37385f5154a43dc7194d8b8b1e0dfc0e1808500c61bec0b691cf057e02d438f88270f661c7441c87bd0ede1cf40b581130d921b1c1ae8c31122a05d40b98017002a034c0c4826d05060a2414290870dce18f48f48d8aa10f36446be8de700ba028a2c7c16d239e380c0b691cf06fe070c04280630df6035c15f80b50e3a20e439e816b02be044c36486d50b1e47bc8ed83a1204204dc84e458fa39e0214364831d0656483c6cd853d01aa47221bfd21102db070c37d808500c605b411880b50e361c7441b88390e0a1cf43b7858f06fe05ac11881c3010a1b24363835d186205d400a826d051244a484391351bfd421e0e1808502d60d740ba800500c6093403a437f8b1e070c042806302da08c405a871f104e1ccc8438dff232a0dfa843c58f03860214031816d046202d438d88370f061bec0b5824d21be438c84386c90d8e18f431c8c3106ea0bca843c6fb049a021403180b50e3620dc3829087240601e286fc58f02da05ac70791450856476486f50e3811e02d438d88370f061b1c217863f063a07c48f7827f05060bb2846c27f050642422c7c16d0b1e37fc6ee837e8b1f05b40e182310ce219e41f585c502d61b24363908d0b26451c2c7508d82d6035c0428063016a1c7441c87bd0e3620dc38290ed0882423472142158d8e48520b6c1c302da0b1437d816b010a018c36480b50e3a20e439e876f042a0d7448a817502e600540c4826d05060a241428d6f223a376210ac71f104e1d7c03186c7049a458a0b6c6fb02da08540e190e28df7035c37d8ddd22011bee06b81c302da1bec700523f86ba0c8c5cd50f38d921b1c8795203810a018c05a871d10721ef40b580090861451e3198d04a203440470f46fb810a018c06b82c5016a1c7441c873d0e3620dc382826302d6474437d50e3810a1b1c6f4824d22c2490a864ce1b093e36722c7c6c90d8e342c31e8d0681af044c06b91cf05a2163c864922d241a05ac6ee8aa4a1930b441f58d770b1a1bfa2c7c1c30b1e035c16891cf00de05ac042811300c648b486480b50e3e209c39990e324061b248a350df8dce2a922c7c0d7239e0214031858d23d602d486f808500c6035c8e782d10b1a47ac05a806f02d6044c36491470b1d48ee05a923b0e39438e16891cf00de05ac08986c9154a14f4871914786ba245406050e3892e018c70384af228e366a552c6c90d8e38d47058e4f208e0d745528e3ea1bf1c7441c87bd01ae473c6ee8d8b82d602147278e0b1b1638fc86bc3ab0869433624f8116a11b0eac218458f8dce4332217d0df01690366161909681af044c36480d70a721b24363858d241a393c22d845721c6363a06bcddd0b1a48fc0e1808500c6163411880b502d61b2436380d707d6411c06c842f06ba442c618442f80e2044c0cac6e723fe382a06cc1c3010a018c05a871d10721ef43b7873d02d64334217908681af08c40b586c90cf219c436385c51b1e035c2c98d050c66341a06bc71d10721dbc39e81c302d6021436486c71c9e350c866835d03ee30c40b9817504da30bc372908d01a6036406b828306d6186c2c790171b22065486b8d7c885f10bc21852478f62491641c87bca3ff023c8ff46fb8df6)) (q (ReplayFast.packedGroup 6 0x393c0aac53d204212940aa416b81ae46ac8e780630e3620dc382837f0bea05ac6c3437f8e3620dc38280631b2205ae0208076807b035c08986c91b1206540b68377046200f46bb909502d6391c879416b82da08c40ca8377007a035c8d5816b04c60eb41bf845508ae10b42c743ada2be0a0c04486c9011a044c0c380cf216a06246bb909500c602d438d871f106e209c38887050e66421c1d6842f244602546b780750552453a217c08900c602d438f88270ebe1c6c41b87830e220a0c06b91ab049a0bbc318863f0466001c0f983230132365c1548d66875b018c6ce8d8f1bd505ae364808d0226061c06e80cf216a062484a90ed1c6235f201ec0d70226370c86f8db31b7636e46d7808908ae00f40e3816b21ee364a01ec24d0196023c06b91ab00c61b1c05a871b0e3e20dc41387050ebe00f46c98323085e08b431881f1211900f612680cb01ae00f406d91251b0100f6038808f01ae018c13280751b5a00f402281fd00760eb46db437782da065406b91ab06ee473c86f90951aee3fd486f86c9011a044c0c380dd23d60fac37f80630f5e35fc7048d8d010e010405a8de58e3620dc38280769aff1b240468113030e033c84a91eb01ae46ac0318089122202d438f88270e66383429e498f871e07823d7d0df0d9202340898187019e42541f586ff01ae46ac03187af011202d438f88270e6624444c785f51c0a045a4c7c063219a382a488ce1d1b511ebe0318e091b4238fc043849f21c11cbe70b8e010bea387a1bbce410d92044c29c816d046206541bb808d212a35dc3648113030e033c1f586ff00c6263c05a871f104e1ccc6bf816d032a08c41bb9095131e1b240468113030e033c6bb83eb0dfe1cbc3d7915f050624424c7c67b0ce20fac25e86790b8a02247218da11c7e448c24f8980922309341f586710cf2171403190e3212642442c990dd06de10ba3d7ce1723da36748648089225d1cbe1bb8d7707d61bfc031898f241e35f470b808703ee448c725437787d61bfc06b86c91b8636ec6d789110112035c6d980cb23e21eba0b6c0d702261cbc0b6806f05b2420c6dc8215811a03020b6c72f032a035c3648215212a05b40e381bd02d640846ca416d832a1cbc10a808d212a044c6bb86c9030e00a487a82d7019e38b4031816d0a7a125c1bb8de91b3237cc04381170e6a20443908de501690dde36386490d92044c0b6853d092e06543978215011a42546bb8187005243d416b80cf1c5a018c2c28377049a421487f808703ee1d8c90987e50e6e37946d083230239379633e8671067a065406b91ab0d921b5421687bd20420e821bbc19523da36741bb8251215d05b60ca872f042a023484a81131aee1b240c3802921ea0b5c01b8e2d00c605b46f58de91be2488c6fb80871c2a44c42d180b51bf61c6c12c90b282db06543978215011a42540898d770d92061c01490f505ae033c01b8e2d02da093484290f91c2a37947228da0a1f339146cf4e158ce219ec201840b096d37960fb808700c6161490990ff08aa1d8c6d287e5064643aa0b6c1951c2e38548f68d9d02da02248978de5092e100a87ac1130181433e8678d9ea10b39146cd4de59c0205b40fb9212842b38b406b81130d9236cc6dd8db91b5e032c12682150a7a12bc6c981c71c89085606b81131bca36c40fb80891b66032c0b58dbf0e460852271c4e709c6405a397c1130d921cbc04681870052421484bc2d90181421639790951c8206546bb8e2d245a0b5c4c78e171c8f37cc8678da09c83035c08986c91b1314e40b54d778226032406590f922a1263e1d58453011238b4364808d0226061c067909500c602d438d871d0e3e20dc41c88270e0a1bcc399875f131e35dc6bfcd99225a045a6bbc6c9011a044c0c380dd019e425403181f7003601046c48d7f049a0c8c84b498f8d920234089818701ba38046c391251bd11cbe0ca80d70d921b1c6d98dbb057e022439782d90ca616142d28dc10dee24460de816b204236aa397c19501ae36cc08986c90a72035c6d7824d245a0b5c6d881f708a6022415f80cb00c61b1c0b590848df70b1415f8e00832b163408986fb239e0b440ca8d768df7035c08986c90d8e244437d8091208e1c9e21f8db9006e061a37dc9110b1a08c406b91ab0226018c364898f011a425485a8187032a062406780dd059e1bec29e84971c62391c2fa8df31c6636846c681f7094a0c8c0208e3d02321cbc39a883710221c9c3b080f1046a12042c48e2b080e3902723d0951c12366c0e390ec9c631b24089853d00c636a46c88e0f1bfe38ec0e38323008212948438e470e5e1cd441b88110e4e1d8407890970902094471884071ca11bee16780d702d635f437d90ed8d9202340898187019e425406b91ab00c6022422b85f51bd2366c19181150e6a204439080b50192030c6e481a51ae135f606b816b0d9202340898187019e42540318e0f1c9e421c043920d0e6a20443908d7d0169263e06b81131b72437c03891fe92231b2408985390b1a035c08986c90d8e263c048843f006e4204488498f8b1a0fac11880d72356044c37f898f032a0b3c90780872216438e364808d0226061c067909501ae05ac6d48e051bfe0c8c8978d7d8192030c6be41958d92065286fc0d723f94276043912e9aef035c8d581131b8635dc8aa46fb8dce1bea843c0631b52) (q (ReplayFast.packedGroup 6 0x19c43af87270386021406680671c5a115c05a871f104e1ecc36a83a104da0e3c20784e509d6350422b80670cf219c436385c51c6a0eac2c983f9180a322c34c835b06ae0e323afc67d0ce2393c2748726887f1b541d0803d0d92355413685391c350c7e04786d70d8e430413e426d8cfa19c43964195807a1b1c6b08d531a9a17d41ae921882db09b46ad41678d8e059c3638ddf02da0652136c14b1c41065601e8d5b0cf219c4363840f084a0c7a0b6c11302da10fc0ca826d0d92408427487198296388a372c6d502960e720cac6c92042044c01e8195204a04dc0b5458f807a1b248128d8b1a8910fe36490211c1613a40b5803d0296354a0b6c1130d921b541d0816d1bd237ac6e3835d071e2ffc27485391bed05b6364853902d90dde39080b482db019c36a8113074238b40e180850d8e0ddc21f871906ba1d6c37284e91baa0e3c0668c07085a02d439088110f2e479c0b6858e8dcb1b541d0867d0ce21b923adc67d0ce2386c396c4e90dcb05ac37287bc8e33024c36a83a10cfa19c47008dc90e321c9e39e816b0dcb04ec19e443f8db21b5c15981b1087e0d74372872709d237546f18d7a8e4f1b245ff8b37071e0a246b546e58d92372c6b98e1b031a13a4516443f8d9238046b88dc91c1606341c784e9147d0dde01e86c91aa635546a6902506ba377218fc5c10c9109b60a5816b8cfa19c436a8335073a1ef2089c6c702d602dc05f81b7022636ec6d7808900ce0b242c691fd1b864734153827d08ae36b46b48283009209b406286e72409044e18f803d0226103c6ad42318c662e92089c58d04620c7c0b5837703a2044c8e682a7081e021401e8d511ac235346a78d4500ce115c02480c52225044e33e867102260cf42c6831f081e10fa1d6c5f5217d0dde2c6831f081e164218fc67102d6163433c85c50cfa1b1c393816b0b1a08c433886790b8a1bfc8818085036e02fc05b86d90cfa1b1c089833d0dca0744396831f04c64734153827d050206c414181f1075a1d6c6f88d991b8e48f46ec83ab01aa063402480c500360ddc04a475b807a0c8c6a48d9f1b2a365c6b384250b2603146d3824b0c7d0eb601e875b075a37c46a88587084a37ea1d6c75b075a1094895475b8d922e845ea8169143d0eb601e8d591a8a35342c9818d143d0c7e33886790b8a1b1c21f83ad084a0c7c6f88de91bf60d742fa91928e5b19c433c85c5007a1b643648d611bfe36a471d8425064639442c58ba117aa477c0b482a70362287a372c67d0ce2044c19e816b0b1a16440ec84250dca163c0f587bc822719c40b5858d0cfa1b540e781d70b2204ec19a839f02261ef2393cdf31c86448c393833d1b420c8c5eb8bee8e4f075c878431f86460c7c1ae8d9a875b1b1c1d6871186ba48aa21fc03d1aa60d7421f46e58ce219e42e286c90dca37fc6f88df71bf613a42c38bd48dcb19ec33884bd0d921b945ea8bc72256381471d46e58d8e13a427584e51c9e35048958bef174217cc2f686e386b60d5c371901682d705ac363808f1bb5164601e8d61085f1b9c6ae43779c6e1c52136d111013105ae0b5858d038647f20b5c16b0b1a47f421783770cfa19c419e826d0d921b1c1ae85911be63684721806703ee03541918ba30dce18f471f82350a7a1d8c24b87e50e6e04722c8c67d0ce20cf41ae840f087d163e27490db064637da1bbc6710b1a19e42e2842f23fa19f40b5833d06ba0ddc6f98da11c86448c1918ba086ef10bc2c691fd02d647dc1bb44e394220de4513431f8d8e0c8c6cf8da912220c7a21fc03d0d8e35446a492311ac10dde1bb8194885f16348fe867d0ce205ac19e803d1aa638246f48d9b0646103c1d6ce0f1a7a1b2433c86710d8e381c2e28aa517422f545f7835b06ae13ac27286e3071b17cc2f6901686ab1b941aa835909c5065633e8671067a00f43648d511a92409491f416b82d616348fe838d081e06521c6c1950ce219e42e2835d071a37cc7198e430b2648ca1c6c6c90a720dde1ae83770bea1b9c1c643778ce219e42e28e3b1c9e13a4212837686ff17d42c843778d920d743738c2f1bfe162c7284195807a1b2433c86710d8e35446ad8d6106ba17d4618902521ee171418f8d5882db04ec711416b8b1a383c36486e70a72382a0aace21022713a471140d790221cb203cc063016a018c38f88270e6646a408a403d832a035c08986c9007a01e48e786fb2422362436386c9208e024406b81130e4e1b1c3648091022605ac0aa80d70226018c3648db31b2643646e180cb08b602d438f88270f6648dc1d183f1092e127c29e8dbe82d7035c03190951b6643646e180cb08b602d438d88370e0a48dc1d791dc80f339040ca8e2d0d8e1b2401e90470856035c03c90f31b7237c40659095219d01e60ca803d0d8e1b24048811300f205560c38037087d01e671680790856035c0318dc31b6636bc88f845b0196093492186f1002208ba03cc6c701ae044c03184bb246e00dc1d790811b6e36cc6d78db1008a032c12680790e0a20dc3ad9162807b035c8d5816d007a473c86f90951fea05b401e91cf21be1b240468113030e03740ca8d77212a47ac1bb806300e605ac7198d8d1c120104043837f016a48340aa8e3e86ff018c6f2416b82da00f48e790df0d920234089818701ba06546bb909523d6018c039808902d602d437f845508ae) (ReplayFast.packedGroup 6 0x57c0c1842d011238b484a8113007a35446aa91271a92353419181c7071e02d4553871f227a209c399914d02ab034408a405780ae01bc0289095011a1b2433e867102aa07340c3803523220cdc1c991b882ab015c8e7806f00a242540af867d0ce21b5436b8167073e0cdc8d88183230a0ad40aa826da2ae108c0ab416780ae0b44037805102be19e433883410306090c0aa840f0b1a10942dd415580ae473c0aa405780a202343648057039a061c01a81670d8e46b20b3c05100ae425433e8671067a073485a81a302be060c33e8167062908c601e8d5682cf052c0aac03d1ab6354c2fa858d1ac1015e02890950cfa19c419e8057011a1b6436486c702aa0a9c1678281006a06140da918b05f9055602890950cfa19c419e805700d605ac04686790daa19ec0b3839f02aa083420d840f0846055c1df80dd007505ae029816a82ab023436482fd02aa02fc8ae416780ae19f40a28167063105ae04686d90d9246320b3c057028a0d2c0aac6d905fa0bfc05f82ab036a42d2089c06500ce366202bc15f0306023401e86c71ab616346b085f51aa60b3c14080352102075421740518226473c0288dbb23fa420c6dc84530756015c11891cf21b236ac0de90831b7201a46d882c51b66033405a871f104e1ecc1c786d507420b64037815503f647820aacdb305b2473c6d886d71b5a0ac41428a930c9609542d28dc080af014408991cf0b1a47f2028c05100ae059c0a581350cfa19c419b87bd22a605520b3c05100ae059c372405780ae0d740b380510226473c01e86c90dae3554136816b071a2aec5ff82e3166e355c15881fb052d0e3601e903082d7044c36a839d052e008c0b5426d807a1b246b0902104d905ae8e7816b011601bc36b82d9052e07ec15880a303d2030214bc03d2106356416c806f0d9219c433d823d0656454c6a490251aba12f4384416b807a355436486d7056640842c7416780a2044c33e86710b1a015c14b813502960cdc714816702d638820b3c11300a216348e78057052e059c36b837f056a022c0f5922686ff0b4417c429786ba0b44037803d0d8e356c6b0826d0bea074449380c082cf052c0b34195839e03020b3c06f0cfa19c48c28135066d015e0898051007a473c6a9814b1c05014636a80570742044c8e786c700a2385c6e88e09071e0d7460392111c8618cc60440518daa015c1d0811302ce103c08980570daa0e840b38195052e01441bf808b02ce01448e786d90d9219e433886d70cf6106c1df8425084616ec2bd838d075a0ac488781af0a6a04bc25c43ad80de19f433d81fb06b6090401d9027023e03b21c6c6710daa1af41ae843f22ce1cbc2fa838f1bad0dfe8e786d705660d7433c86710d8e106c21285bb0af60d6c1bf86d70566387c6eb8d6d1b090d6e0fd8226852f473c707840f239e1b9c70586c90ce219ec29a853903ae108c25c4195a422044a028c6d90dae01420b3d1cf007a1b1c6aa919f0329015e2c68113007a059c02b8d5a82cf163408991cf21b20a5c02bc2d102cd0146028805708a10bc61ff84b8852f070c8e791eb007a1b1c6b08d531a9a115c2fa835d1246378441c871d0f6202d40628d45052e356401e91cf1aa60d742fa82d10d8e313c91a85ab1abe1b1c62786790dae2b0c17c85d7055615f4621429788ae0eac3638923189e18e41f9416785fa1b541cf82d100de19e43388345084a103c2dd82428227044c0b382319b6a00f40a58d4a8227059c6d780671b7602240898e2d1b66467436a86c7074236ac0de838f019a0bc414b91fd1b86023c22b80b50e3620dc3c182312126485c141863104fe07c431f42979b5e467433e8671052e114c2168db90e7a0cf491790f6852f03340de8231052d0c7e047901485e3044c0b38daf1c5a36cc6d580cd1b7602240de80671b7e1c8c05a871b106e1e0c01e8d4b0462485c14b8dc3084a19646e0429780ce1b1c327864905ae16143ab4231807a352c12784251b81059e36482312042059a0b6c375174905ae363835d0759059e1188167007a05b20b3c1670462044c01e816b0e3235720b5c67d0ce213a40b5876f0f7909b601e842e82cf1b54089839d0462059c0a585908463059c0898e2d0386021433e86710daa1b1c1d0838d016e02fc1188df31c2e390c6e88067071e03342978e3f03ae0cf46d0916b06462e541ae86410c6638248f282f084630e3405f80b70daa044c1d081670cfa19c4363826d03ae0cf414b827d063e0aa41188dc71a76372c6eb8d951b8a0c8c123922506b508c6141867d0ce20cf43de8e2d03860214118838f019a45ac21684e50be6366403284ea8be745ac03384eb8c660bc2272cdff1bce019c1239092846319f4338833d1bd634fc70f91ed06b641141ba823086b71ef427284eb06b645aa14bc67d0ce20cf436a83a11c5a1b1c37182971b8e37246eb8d9506461c4214bc7bd09ca13ac0e18085071e03348b5842d1222019405a872110221e5c39385f50be617b469e8de906460a5c5ca869923f11c9e0e18dff1c1e0c8c8f346e38d8e1cbc8e890be84db1b5408983a1007a09b43ad8d54887f1b243638bff180e13a42fa8e4e871b059c1c6852f23ee38fa1c6c113087e47dc136435b8be617b43718b9484db1b5408983a102ce16441c6835b04da37da1c6c6d5074219f4338872d1ba90d6e36a83a10cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x19c31f46438596190a37bc0890ded1bc603486f08f4706ec869479b8206409a3ccc087237d1e5e15f9216886b022421a47938112435a3c8c06922851e0e22a90fa82ab06ec0aa478180e203023bcc1bb23411dbe04190888edb0b0c88d407580c601d203dc06300f501de031807680fb018c03e45718d1215c22b9c6890ae505be042816e845b019c116409981060262137c08704dd05c6042817082eb02140ba43f580d20fd21f9c06907e5025604180948867022421943f180d20fc21fcc06907f10fde03483f6846b019c11a422f80ce08ba119c06704650476032811c822f019408b411980ca046208dc0650235045603281148863022421840978106025a244c68b0911121e3458486890b1a2c2424273810e09ca359c6870d651ade34386b689071a2c2414271810e09c23b4cffd148d1d8e1b38fec8aeb1a242ba456d8d1215b22b7c6890add1d7e41787fe8eb720bc3e84759905e1da23abc82f0fe51b8e41f86e28eab20fc3bc4747907e1d1a00dc82700351d3641387588e57209c395474b906e426a308c8370c211cf641b87ba8e771e943d147358f4a1e42399c7a50f011cbe3d2874c8e5b1fb43f547278fda1f82391c7ed0f991c863f6874a8e3f207c406471d903e200238dc81f0fe9192e425864a8e33212c403471390961fea388c79b10291c263cd88048dff1f9440946fb8fca200a37ac8110fad1bce408875486db20e41b646139072184a377c8390f511b4e42386d28dcb211436946e3907a1b4a36cc83b0da51b5e42186d28cf72104369466f904a19ba325c8210cdd0db63c9836c80371bd400d46138de6006a308c6ef0035100e06480630805183e1ae81c3058a0e2206cc06701b1183606a8065218d0eb60dc83ac8c1701bc8c845f780de402a11ec06f047917ce363860c848b01bc122424180de090211fc06f047d090e03782428503023c1404279811e09e213dc08f04f509f6047827c8be3023c809427f811e09fa27fc6c909fd164636386108a031b2428045038d92140a27ec6c909f904ae036812a8147022c051458f8d8e183a2c6c6c70c2514be363860a830302340c0417f811a05fa0c2c08d03091416364850489d710ac02844e580de3fca01ec03d1ab510fe01e8d58885f1db41374403a39601d21d6c08501a6062c0b743a18ac600ea1c6c6ed0dc10d5631682b085570afc066838f05d90a9e0e180670646470214bc52d22d109b60388402834b14e429d84710a05061e31382b283071f943cc416ba3ae1d8a0b3cb9b06ea2eb2089cb6d0a4e2d8a05ac79b0f85015e41b873a80a3044c710805100ae05ac05a81cd034a059a0b5c11304620144089909504da059e36c86d708361142089c05700a200f4089814b1ab602d604481cd216a068c0c481a5212a00f43648d551a9244fc6a28d47057e01940e3804702ce025438988390e3a02d422a90211ab9059e01e82830512457c6a941138daa015c1d08051212a00f4338867b0226356c70b8dd11b420514066838f02a238f40b381d51c7e12dc24d853f18cd059e71e90951b42363406880651ba2452c85a818903c21d4c4138733022e125c24d91a71c7d044e02b8113239e1bec36a83a100a2059c0a2815102d601940e38183017e075415381871b06374c6ea80d109360aaa0c3c671212a19ec25b81c7239e059c14b80cd071e061a153c4552451061e0328089011a1b240c38185031242da14bce191c36126c29f8c6706ea307a0c3c065011201bc01a80cf047a08fc18e8585022a1cd440887210f6a02d4066840f21fa386a0c1c05100ae1b541d091cf0df6059c0b581c700ca02343648187019e0a5c0c182a70557045c39a88110f6a106c2078dcd1b9e0e9c1f842a79ba6125c24d91a71ba90a5e03780c105b2103c37f418380a242d40c480570daa0e848e786fb02ce05ac0e380650112060c066838f216d060e028808d00ae473c84a86710cf638640c1872f22fe386c8d3840f0971060e037909682d7022402b91cf0df61b541d08051212a36546ce838f02d60a5c22990ef2106367a0b5d1cf0d8e01a44a98d9f210624420b3c089212a00f46aa91271a92353403281c7071e059c6a380d102d607546ae8455016a1c6c38f8837104e1d3c39981e5022a045c18e85230f7905ae01e90951a92019404486c9216a06240f087530eaa209c40887330e42045c05a849708aa14f46ae4167807a354c6aa8d390d921b5c8ab80dd1a8a0acc840828922da2d240ea8b310be217dc1aa8d5c8227014484a867d0ce20cf436a8057074200f436c867b0226356c6f98e171ba236840a28323071e36340a8848f1c7a2ea4240841b1c55044e0288057212a044c71680890cfa19c419e86d507421ef40af8183085a059c0a28151052e1b6433c86d70d8e106c212840f0b820c640b580bf03aa194c22882a70142457c397920f0bea37fc6eb8e5106460e3c1278aa6854f014402b9095022638b4044867d0ce20cf436a83a10f7a057c0c1842d052e071c153910f0e6a0aa4408872f241e1c842fa80b5019a375a0b5c167028a19f421283190dae19e40b5841b0af6023436c86c9216a061c0da80350142089a153c1c7212a044c04686c9030a45240678323022e37d424d8df6852f42546ca8d9d037a03341c780b50e3620dc3a781e503c2368c29f81891b4a075485a41678f7a) (ReplayFast.packedGroup 6 0x27242fe861d138a355c4da4d59912e273c2f38d589b4b36544628865112e273c0428083033e03bc6e9867720cd36860ed86eb1ba1260626b89811b2f149c2a1478f912e273c26e878f0a36365c6accddd13691e3e6ca89910dca1e3c6ac4d95918a36944324d599322021404386631b2926464628da0923f19c437048c5934a23144c88897139e021404480870a12361c3ef871f12a2247c4da85e7139217f44e28d578aae0f742bd491f918a26442848089010a361c3ef871f12a2147c48f49518c2a356248fcddd1bb225ac3458089010a23144c885091b0e1f7c38f87d9112e273c36c8d57138a1b1c37086eb12a20d8448f4dd99bb214740868dda9b2f225c4e78d9707c2179c6f0c48d0cfe15ea6eec61d1391376e1ed84949bb323144c889a5097e021404485090a4a361c6ebc7db1b213756235907c918b03fc4624dcb88d61232267c4cf1ac1231644b89cf118a2694287896b09ba3582462c5190d92225c4e788c50dc21bac6e548c58c5226d434488c49ba7225c4e78d5320aa25426e8c34d073d202e3ab880a9b9f1b5c38086609b9b1a042c04d678e461b92462c6150c5a3564462871f1ace1b5a6c9c6a320a536262928d6d8a1215126b0c51508d6123a44bcd6d105646046b08897136935b66b089b5213e35b44e28d818c32355a6b6c7db010a02246b68507134a145c6c44d6d9ac226d44e485d50c3a427c3ed87f11b021a3c4d28d6d12d63734249848f078212fc2b686b10a9620c46ac87010cb618bc220852e9adb35844da85d50c3a1f6c6c0868f0d0e0214044850f098e352c37186b11322359c419843b118a1cb46b688650a86152429081991b2613f26e6c0850112117c23584691322260427ac52d09e935866b089a48bfb185c2fe4dcb92a20dd448f4d978112021c30a86231b2e27226c2c221063135860448d6110561f6c0428d811b0a25ac6a589910a1e131c419872d0a2e372c6b388c51b4235b60508d6c9b97358441587db1b0236144b5850f0d0e1b8c6e588c50c3e27226e5c0891ac220ac3ed80851b0236144b58d4b1322145c28788330e5a1f1c3c68747010e372c43280a11ade247c336835e9b97354c4a882211b930d2c18d4db38a2e1a3c2ab843b09fa36cc2974dc7844215f26c2c085011237246c28d87132214546e34dc98a0e14244c8846b1b8f0f942494dc585b2194a6e0c6ab066d35863478d61134a360434786b5098e13144b5898107c236fe23484909b6f0f8424a4db58bb646026d9c62f0a421ba26d6c6d70e3e17fa6d5c469091d369e1828316912f176444b4d819b02369c4b5850f1349369e0868da710c936a61f285809b4f36046d2c5111349368e3558127066d36864328d9f86ca247a6ced09f1b37206432d4d97938a17f631985fc9b0336044d24d838aae14ba6c0c10712d6131c0778d7d01de041c4b584c71b26360c4c88089010e150c2908d8110561e343e3909f090a19a43368d970d9e17fc4e28d998a2e10ec27e4d97810a021c6cac35f123d36060838d8112d5364e6c1899108be11c424289810f8e149c6c8c7e70a85363e82686b49b1b0f848254d8b8ab600ea6c4c9911b0f14942784d85810a022422f846b09e626426c1c0850112352c23187dd0f9212126c0c4c71aff1a3c35a4d7d8fce1fa43e38d7b905a121433386b49aef156c2ac803a9aa714446a94d738e321b626b7c4c7090a03bc6b6c1b503b615226b5c46b09f935a604480870c2e17f26a5c50b1a95359e1b1891e9ac312fc35a4d5f821a0c6214fc2e7053d35768bb86b09ab707f413d4d598c4a18a44e289b51aaf02240438d4c9aab20b44054d53810a020c1b481df033935468de87dd1a9f20b435a4d4d8a9e17fa6a5c46309e5352603387b7220e428c8868011045d1ffe28b85028cdf165c38e866e812b07843ff80949a8f0eac6a2c3f302e601d23c1c065093e1e0c821811c9a83065c04a4d3f857e0e3c1c44d3d808a032c12c80749a7715742974d39857e0e3c8ba81830711310e02283f317af05cc03b4bc783a6038c0bf4aa58c5a1142523c55d0c9d254e074817e924740dc0f74403871e06f42014911838e0c8c08a484b81ba07340d1817e8feb089c18383148f53188c3fa45b3858607dc1ae83230f510e862b283a08b5b16b42d986849093022c0d943b787720edc3424847a15608ba421c323054e42c411641ab8356210c422c3990dc1210e05082fe90830e54370483fa2f209ca3d4c7a904e520f623184ec84cb07cc13290ab045920ee1828312907318942c848378aae15ea417c2d305ed209e16982f8884f109c0ab419580da0652412c7f300ed208628d86e0903f0d7416280572276205400a8272902b0d740e1816e9027194432788118aba1642406c4cd08d241f2403c3a507e1201631382b48e231c443b2480381b604aa400c1e3012e1ffe89087508ff70af42c486590c891fd62ab85908fe71c1c89080968fdb045c85882348fd7127c08e47e5890203c23f0c4970b0a09b23d4c7a90ee11f5e1d283f28fa3187437147cd8c4a1b822b9d03f0ae51f0e1ee8629109215ea3ded13700f910be043828503ea10ba3ddc3b307621a123d9c075215a18323d7c6e50e5a150a3d4d14101b10cee1ae827286670ccc33b833a8f4b44141f947738ee648041c4407980de01e214bc1cb052d10be15d842e8c7f)) (q (ReplayFast.packedGroup 6 0x1b7c7658f3f1ca23acc1c08efa9d6702dc017812b012202340b48eb29df71a1c048808f115621e47f686d70da61c6c39a835f04ce409c3d485910aba23c447985cb0426355a765c86310b117b638f85fa8263217c36f808f10b2390476e83650a0e1a1c05c8091011a204c2c790170a2e3b2c81381310bda3d2c2f786e50e4e1b9c27845ed8bda17d437286d30e4e1cd41af866d0dce13ba098c08d1e823bec0988f5a9e8302340458eb9032e3d0409b8f5aa04f0e0447a5017816e00bc09588591c82217c76e8091011a05a480b8f3f1d673b2c8138eb308e2129c28250278a2a0e047815025856602e417e501790be02e436f808f01160bf41594d4788a6351a809c221056935ce6b985faa017204c2c74e5186963942466c6810631232646689d50c3e2322466c6170c36233279fc6dd23113c062ec85d511413be677c861d0c32275277cc9bb0c2e26fa42fce4110b2217c76ec38110a9217e42c885f026604fc76e81391e7d3b7601780b702563fd4765885890bf216442f80b7005e04ac7fa8ecb8702239a759c08b011e0d7476581911e01218e1c0901290bf02dc017812b201636ac720885901160234759813710be0e047818e3a90bf218c42f84c71db93ace05b802f0256402c6d58e4110b20e0442a8f0302d2022c0468eb31df13cfe0b48ef78116023479e8ead032e3bda759cf3f032e3aca7f6c091011e186c3108fed11e9402e8058859202b0e04476501386ea2372805c02f016e03bc0958ff51c822164083838110aa2384473851102d2118c26384850f8a1f647fec52509dd3fd6048808d1fe711c4281476f807e01dc8e1876e9fdb1ea44784f0391c2131c4764edd811e02347aa835d1f493906045808d1dba04b47204edd81160234727c0ff035936fe381848490b336fc42c80ff1b7e2164045808d1c83147c0d94e3d8d461b026dfce411c7a393c6df8139073d394618083149b7f39046df8e4f817202dc048808f011a1b6c36a86dd125a069440989190a02163c48a89270a4a18cc7f04e4b81720be2723c7010dad35763438d5c9b7f02dc017812b1c8238f47218935011602341cf812d123236fc71d4e438d46135c37586c09c83235c1a58379120536fe263890907b636fa71fc525122938f6481837911ad38ee7818f5503223b7271bc2d5040608fa71ad2211c6742b408a4e3185a238a2716c20904161a12715c087057645d2714c1fb047d2196852851710c9388616481cb2219387e081831a9c3b0e4c17f4e1b859e385a70cc28322c9385e1528e1583fa09e2707c61d1aad38362ea85751c17403c3594e0380da380a704c65d1c0f1c044184bd797ae0fc2702d17b09dd380e03884b49c0313a42184dff8b6e09126fdc5f5086537de3a08717012d05be0e080d502dd37d639686e48fcb01343f24df3a08e37c631285f29bd7110474c4de989021322394c4810e5201da6f3c0d101aa3a1a394c72901e13796074907e9bc701948704ddd80be00ea6ecc55f1ba71aa43424dd1857607d4142826e9b4b116c2c383f29b3f074c071812a9b2b06ec873811a9ab31c9c42987df0e3e18cc2fc86650dd1273e28f80a103690c8633b832120cd26d631c85d10cb9225e3688a170a4e1f143e7d0050dd10c8644b80ef0d4a1a8c350868d0cee0d3c4a881070626083c19087cf06c20d941b18a3b142628f44fe830308c208844f28a430b9a26d23e7c7cf09c60da460047cf8fee138c1b48bfd0da211842608a170f8a1f3c29384a3069e0da41b58b9516620c8c26f821904823e4a3fbca2906d22fea1a9c6d1098241aa190c677069e0c4c083889701de1a8c368868d0dd60d4c1b583650642273c3fb8b350982149c491ca170f8e0e7c3f381db0a891fde34686a3112e0d3c083867706261bac1a9836b06ca0c844e7820f12a21a943508219044209041ce82dd0dd603bc367839f03d6050c49185c70fee355c5cf8c2109823e4c1158abe9aaf15342b747f78da21b3c3fb87f10e46206450b8c270c72197250bc461098212124e7c20f0d9e303459982210a4e2ae460985cd0a9a15bc3f790050dd218e460c432186a60d940838c110d1a1a9444b834f0cee0c4c1a9836506d62ce45ce86a10d46307c230821904820884107834f139e04b455e8c37045617344da83211e25273e375839e86a71bac1a78353073d27262cb89c58e261fba1a9c1070cee25441a7889701de1a8c36881db03d6050c49185c706a628ac5148a2f08c21304293906309090d4e33b810712a21a941a9838114290d4e33b834f0626254435286a30d1a0d4c1c08a1686a711841b1820f070227e41108a1d06a626d636786cb134b153485348978d4a1a8433b889706ca25441c08a1e932315144c0c72d10a5225e3508897020e305244bc67720ce225c3518c2308c21a945d086d101de12143e387e713020de460286eb1ba21b440ed8545187126063518c230a4e30e24b5c4450dc125461a79170912f30e433b8897189a131c2628c151846417c519836920b6301244bc4bf0d46308c2608c15020e225a462c6eb0dc1225e33b8675062a123c1a6851d180a0da4519486588e213fa407c0dd02fd1e3e46288651b3e1e3c44b880e8f1f1e3c4c8889792a236543968897139e12fc4c089a492a326943908da48f1f36543c7896b0d1625444c886e492a3254404480871ab2) (q (ReplayFast.packedGroup 6 0x1bc6378822e841b19fc341820c9feb07cc7f6c2cb045d3e863d587be8b1b15742c64f878b5638a27c0d07b04791f0621986450dfe1f027b8c4e902e93d2e0e080d502390ef61de86849e070b0c11a4ef7834e203a721c6d70e3e17e271dc06f047e00c40604df58d561a126dec4d920f9359e2a7856c9ab30d0483b49d58c2e14944ea86690cce202640485f893ab149430b8d5911e125b621d845091db15544764915861203f418c48f18a121494276488b8c62154c2fc48798c5a0284159485f87a60f8c01d48118c420d9c10982e305451c4e048808f10210a461a581b10522217c4458713122a23cc4b688f110f2022c0478dbd1c1d21e61a581b10522217c4458713122a25b4478861d11e621e437587f110320d2c4c3c39d05ba19724b6d013036124561c082908e271bac048808f11f222844e5830304561a7c80989bf0d121c4c2a68627131a163c360862f09a61364337898708c225b2389c9bf1396022c0478ef90e261fbc6de8d568e27272c4ea85530d3e22841158713121f18f42cb488b8362222c80985e89117217c05c8031047a0d2c48788f91142222c4e5490f90be06c41a580910116023c48789151ace1ea43138591112a0acc15a858f0a96187416e820f0c5e197447a856e9acf226405c889d0c9a18c47f149159e96217c0d8834b0172024404789151f523f5c359882b0fe2359c32689c70bea3f8a6b3c0910116023c3d486270b2226dc15a854b0c3a083c2b7491590be02e4018823d03620d2c048808f1116359c32687a9122a18744784d67817200c411e888b10f23f8a48ac8790122022c04787a90c4e23c415982b505ba083c32e8e0f11eb1d5c40d48798122023c317863110f223d2487c85f017200c411e834b13a223fc453888b84563e5a43cc6270b1d217e1a585c710be21e4282888b112222ae4e885d1114d222e45089cb0ba6277243cc85f0b8e0d2c44588a11396174c43c89dc9117217c44588918bb6173c44c488b90be02e41a5890f114e2264351898d1116194c31c88ab1121243e2e3834b0ba2274443cc4df206d217e148890f0d42245442f85db070221e248ac38111f1243e2e381b10696141448789dd1142176480989be921f06c448785d50bb6404c44a490f8696171c28281b1114e24262eb901313851f2e35085058dd61afa148c1b1125a245446b834b0a0a03bc083890910fa404c48e82910bae24d43758e431232243c50b87cb0e36359c1078e0f12421a842f286be9acf022c0478d668523404c48e808b011e0a446dec20f1acf18b415a42918baa187434a82910a964042282c1b106960c5418d86770d02083c110887d036224b448e88d706960a4449a86eb09be1b02148c5d70c3a024404786952022153c493862d0b2106c60d88505126a24b41a588d70d2a411448a8687115e405c41586e3125a22bc05c808b011e21f417c82e51da60a447d04915922a2462423c84700e9245628785091212216448a45058362235c1a586eb10aa141435f85e5124222bc05c8091011e24b443e82f91ace0b941158f870f523e04493864d0bea3e2a6b3c91d125a22bc05c801f006221f417c822705ca084c1158f70915702dc24b85270a763f82282c0b90d461a84282898d207a243c49088ab124e194c31e8fe0931b02e4048808f0ce61a847fa48ed8bc615ea473c57d11cb1a0418948e1842615d20d8c381036122ae293852d1319215605c8723806208f2282c0b70122023433a853b0a0906c60d8834b0122023447f88ab06c63fb44768d6711ce2164470868b0a1e1b94391905711ca215450b852101de1414341831490ab3fb41b1850f0d161b94391808b011a13042308df503b6121407781ad10aa062c77b4d67811602346de8855204e359a6facdf50a89359e6de885511da14244558fed06c6022c04688e10d16390c472851f036603bc6b38a169b7b05a472188ed0a1213844558fed06c602dc046853711ca46f429187271b7a1b920d8c1b12029364e3408227062506c68258e3b07020d8c343808b011a3fb442a90311e06238428786e50e4607b40d881ad0a3203bc6c94e3ba0960d8c34385111c760e047f688e10db221643ec88e702d246f440688e4a0c7076c0ab4ff58ca2163271dc51120960d8c343834b098e418c71d86950d6a20ac37186211fe938ee26385110d0e022c0468fed0dc635ec41580ef0d6a38ec34984d511c9418e048808f0f52131c28883630d0e418c841906b0122023c3d488f504ce3ea42ed88f8a1070d8c34385c721063fb4842c6e310561ada841c091011e1ea41b1868720d73ffc41588c90dc5418e28884c706c61a1c83186e310563ffc43c50638122023c3d4861b1139412e1c088aa896f135425b50138116023c3159012a08b3b2c43e503181160234813c51d021a06ca80bc091011e186c31089270f5224727fac38111e13d2e34a869111e5353e6a7867a9e8302dc048808d1fea14ec2804edd8d0e3b7279fc54f0add3bee04880509dbb45dc765c5db0d6535ee2878687098e1b9433d87231af53ace23184849b27121423188e690b30244046851508d6140a2cdc59b0d0904c642c88630262216401780b702563acc6c984d710bd3ace375885e9b27216405b802f025604c46c94e518dae3906380865a9b27364c42fc38111fd04c609888591c82217c76e83650a0e) (ReplayFast.packedGroup 6 0x29c2918c50913d548be51f8509148148b62968cd6a457460c35a5229a01e1ac2911c6a70d09484630c9210a43f1454235805f00ba124a90eccb116b2453456f5217a42e14242868a4ea42f32942888a4ca407413c35b4e0b8c32382c6b350a1a406428490b521b8c421b8a533c51314cd47be8f786b0a433142c2878cf694cf142c2878a668f3f1d5c3cf52178c7a1a5c374521584264042909c4c717b9484630d8b4ca41f149c37451598a1e286a6c5c54d0d2245621f4c5830afa0fa46c5439183be0e42906c4710d56049c25b44b38d4e0ffc25943bd87760ef2902c4c3098e335a901c5530c7a17e2885d00f0d6d12268858488a127149c8498a16a3fb345c2608ce6a3f31a9c2dd4ccf88c6118466751f78986297266dc4c319b547c62a78619207f40fc2b74e438a9e186472151ef90561f6c7f851ed8d4e17128f5c52d09d926064c08542a09b151482686b0a3d3149c66751e79356149c4c250df8d26437a8f2c2cf0501478601b90a4a39b02fc8e651df898e35bc35b51dd88e600ea8edc2dd0721353630c8d4ca3b3151424281db01de273a0f3c1e7018135be28f882b10661f1c3968d6ea3af1a9c25951bf8aa61a4441191bea3a30b5c8e651cfa032352a8e6c281007242928e5c5cf237243ee87d884ea39311d401d51c387ba23b28e0c1d301c606028dfc82b0d6545ee292919d22f646e634b86390dd146c66dc865d048e165a8d6c4bf20e1468e8d18cc8a3571a8c26984b2a3531a842dd51a7992218e464551a38c72330a8d0c6330c7a346a8cfc6330c7a331264bc5250a4e325a8cec46311e1414623188f10d1e41428cbc4750d0946562968cd8a0a3414435948039006056a8c9cc3d1b7230e28c8d04d0a9146361ba8c26a3170dd462351898bca16f28c2c3dd0b01088e1f482230b0145fe371882b230136560328d94a2f30d1419951778c3a1b4a8b7c80b0add45b630b8d2ea2d70b3c17e441d82ae10740a951699aaa17f26d6c6891b59459e10182d5050107be0e681eea2cb185c30c8d14a2a7185c30c8cbe9b5b18642a78daca2931a3c6a750ff9a6e187469650df898a353a01ec02d00791f0622b87c09b6718946d949c98b9227224b3c45912cd437634b90dc9c43019c7104f718192078a44bc699112d1e0e0e4878290870b2442140498092437a309c0670c25275631989d4838b07147b8496d8a2e25b2879c1d10a7535060238d4089eb119c27a4d878a12361a3ccc2c50f311e5e0668796886b115c21a479388a61e4a3c8c2c70f21429e10291489c1f07548534dff83aa43fa6e1c04721e536ee16990289117185c4454db98b92383a6d8c2d91bfd285e2878a169b5f07440f7415580ca055225dc0850d8e1b240448dbb208e36e40438db1239e36bc25d8dc30cf219c48a951638d92061401b86c7214a01426c1c6231b05457607f8d588be30b542f851578b261bc28aac2d70181454e2c985c50f1d45460fd823ca29f135425a514d8b9a084c3108d56a2970b441214bd7a472000c0098bd6a2930c9c120514783f609028a2c6810b81450e2ab86230af944fe3418338a27b0e941fa48039006057289ac2850555351616b86070c991bc66a286f09e0707dc78147f78fee0d841b28a3aa2630d841b28a3ca25b17542e78c4096bb2d7430f8cc8a2571aa42aa85baa25323d432e512783e60b24116512583fa089a891c1d5101d447e2b0803a8f9f1a3c3e7511d8c0e219288dc0eb09f641fa88ac56b0795444e3128563087214ba198c5bf0b760cc4353812a93931534707863913914446168823e92ef021406a81c12171259e04280690932071437e880692cb25dc4b384c512c925de26384c312ed3fb62c98feca21f147c0da50a98a36124a079c1170e6242a407944838a16118c241510b8f8e1f9c2a451038c3a196a803c6e9200e1ad2880c4e10a6d43fe27c8180812b031404a5043a0860fe287ece0312ed43ee4169180a1f33f847ea85f51f4d43de0368158a1eb072424f8116a1e7065c8784613810e07dc30950f1818a025a877c6ab067943b6395873ea1cf19fc24950e380e201bc35385c0a1c3147c24944bd8d4e12f286fc295013100f6420803ca1bb18e42ca47038e061ada86dc6930d6943660ef85488ef302f43bc50d783ee18fa869c2c32229099612482648ef340bc17c44eb86461de201ec0bd05f900b6035802d246e13ac01e4eb38a163aca3e7c6b10f9e20a2867c7b5220e169c886800f022d43362a786190add43262aa857ca18f19fc33984b8a18349143ae45c3859239122dfc5c30ce616fa85fc68f0dd142d621d852ea167125c29d50a789f214e284dc089075648ea84ac3ab0861424e3e387e70a1e15126a2c019000e3512848c04500ee0f2c377870691c31884470508d8d4a0d1c282508988c2120a843c6a50686405a841c2e90721310e1d28c42a0d702ec038806d0a7641ac29c4fcf8dde0f227d9c34f09be420c0368071096a01bc7ec8fcf1e4a3e5424e8fb30d421a944bf88e30456221a7d9cfd900e23f3c0368f25093a12d405e86c10dd6261449e82fd110e0ba47d95083817601c4036853b0a721a8c835c471097141960358e76a097170452385c2a08b01bc0368332a07b118483284829eef09341248f76a04f18ac1108dcd9b9a0c4a80bc06f00da0c1419c50158aaa170269fc1bd1a7d)))) (q (q (ReplayFast.packedGroup 6 0x4d242ae88e90d52171235dc67f00e201b425f90c720fa259232fc9ab128e0ba405e82fd1346174435d89af0d223b2c41887010cbd3e261f08dca8cbf18e432f46bb85d217447c4807100da3ecc29086391f763edc790849f0d7643f27c4c07100de3f0c7dc85931f114d261bc8946a68718742ed934305d23822990c49712ca25bc26089aea5cb16dc97c49c98d2e272296bc51926414ab605092e4a42f186496b51d18c324ab2533ca67242d088e31682229b53181c8e84d678c32359a063c6291b510126063804892db18944b64d41818a3502970c51925c14cbe315932e9b9714546e546f980ca1be269cc1bd1a71433e03290ce8f4b164c3d28feca68f06ec98c53458ec21c2c03a8007045d486e344921aa687176435b53418d121b8a17ac2b7056a0bd4140533f8be617c42e2533d81160244228533ba5fa4c0a6cfc6750cee03b21ecc55907b215ea0d6c1ad1b3e054a99cc6ab09714cde3408673066d4cd68618706a66716d434253318d521702997c55b043615f2946c6ab25191ebe29387aea6170894985532d860a376214dc26705353fc62848ff0a6570f642368492a32f1a9c8cb532996860dd45aa532786f20dd458e5325968a143c5a553238a1e1522990c0f902f606ca970c17b25c137d62388df4a63f0b3c16985f29f7b07f413f4e839d063e7c1268fbca63b0d2c652531b95be08ac659531981a2045a989c5f504dd4a6694c9312a6130d9c9845299a6064a6298bce751f6209347c95315866a04fc19e50858d0e4212989c3051be94c4623a80eca61f3f643738fdca61b048c0ec530ba03a4bfc98552ef8d524bf43424c99a5de3262985c0f906294bee1ba8ba2a44b30fc2938c289eef1c642fd4aa7a5f648945534e6f9cde398c7bb8f72a6130b8c14c530798c60dd460d53058456174c8d953038d56465a980c0f900754bfe1838309007545263439148a5fb0c2c97e52f783ae056a737d2f71cdd4bf6186803aa5f70de41c08ab6a5f30b6411f50078d1e401a64ccc0b07022ee264bcc9719314bde12982471ccd4bd673c92f39f6a09347cb51f5a3ea1ba2978c52121f547d61bc837523e941e63559078994b03fc18d4b9986ea2e6264ccc990a5a3292737cf851eee39ba5ebc06917ad1ab63568684a5df0de41ba8ba6a5db2ea4975c38117f54ba628c817982f2140a06fc0df01c21a12969c68f25a54b9e2f086a10b814b7e96f8f8504a239ba972c51f15494b8e28c84fca5c311e427f52df849e096473350fba1f642fa23fc68f0d12382c23f917ea5bb176455052db88c6142c27752d99b3e06ba2ffc263085617fa96bc54f0bf14b562ec8ad69b371fc46cd44ef89de1b62251c69909461ba2969c6990d362f3a702c6990a5a119c70286e8a5a3154c2fd52cf86f231c2966c4c51935437e34390dea5971a9c342911f8abe447a964c56100754b1e2968b64a58b1a5490a47d387aa124a251c7d3094548562a786192429442e885856ea587143c56e4b57898a131c5ab52bb8c324aea6a8c4c51aa14b062eb8afca42b176490a52bf8c5e16fa95ec4730abe488a8f8c6330bae0a1a79fc7d924d10a2e6df86b6850f188434482870dc61b648f888190e32197414292ac850f0a1c40c87f1213e3cfc14592aca01f084c80786b6a5771ac4807d00f1e7d4ac63f887c71e7e4ac424252b98686179481a52b78212027488752b58eae36e2959c7bf08614ac60779198a013199c804516f85d24ac2149c4d30d850a1e2a7865d050e0a4c8b792aca563175c32e4b839706185c30d861917094abe292852719a53f0631982e71f814ab62a785faa557143c2848caca553143c2848ca6a54f23d433045ed8dae153c2f652a58aa61a7c31892a38456165a950c3db020111ee01c847aa53f0edc136529d8d1247c27c0c2d91f014a6e07f83189aa31a4c6a8529988e640723efc7010fbd4a5e17382e51591498e30f85cf0c72498a94ac47307f60efa949c2e705ca2b326ebc5091bad45c61a59170a5230b9432e528f85ca1982946c4730d094a2e319923ea5130d0c83b44ef8fb213ba943c4df250b0d4481b52838a4e46e2940c2e9152d49fe42f857aa4fb317c1bc8bc0a4f70ba432e527985ce197293ac2e724e949de0fd85c0a4eb0b9456752738c661a6c374520b8dc6482a938c5210a8547e62aa91f8a4df0b6411e526d83ea006c3b891b4a4ab07f492a526b8aaa15fa8fcc3ff23f1375e6eb88f0a09f413c35a526988c64022877c12721dd499e319865a9ba715546e94ffd88c63ff25aecb5d0c2e186c5af52658c3e3572931c2e5247d4986172829aa4bf143c2858cfaa4bb143c2858c6ea4b7142465752598aa618c42fd4d4f8d0e353a424c08d1091495e8528450a4ab0b3c13d52538c6642fa7f8c5231bae3fc2928d2511a16186c5ba52518c2e187c5b95237a46e186c30b8b92a49f0b9457e524d8c36185c596524b8a4e13144c090be8203147408084db0929492630b861b16f948fe7049180a47b18e42e7865aa38718a48e147cf8a4e13143e7523b82be13ca8f5c46723d548e626f9034a127130484952379a6e187c5c851918a1e14246554b8fa3221aca5c1cb8f0c3e18745c14b8f9a5618845c7405980b2028a91ac5110a1229b28f4c52523d1158635485610d09337e296852519bd48ce9198cfb0a1a29ea919c5090a22) (q (ReplayFast.packedGroup 6 0x4512479c4df069e1b1244cce8b0ad63a5242ac4df069e171c36286db0dba106c99e443f90aa10fc4db89cb0bae226221fc43f0b8e23cc2e685c9114e42344ad8375125923ce4e1891d211a0dd44a6443f90aa10fc58a858b1b26248447989c69243024404789209b2702e43284b158172194405c8031048a0244734808f1b2639ac2c389c7124318942c748f3826202e40188245011e17ac3298b151b26162c47983811241364e73285f51cd52c5605c8031048a024472c8e69162a0c8c47941e3831a078a42ace5d0b8e364c35080b910aa412a6c9c6a101720244045801f011e00c42e3908d06861afc36d881305fa46a41598d929cbb270c45389938bae27724c1c6db056510fe4c1843f011a39740478e6d06ba24d221fc08d1cba023c73680911cfa10fc05c80b70b8e1a841a786bf0db61b743898813034a3a049c085011325260e4c193cd0b9a172445053cd937e174444a4e7f834a269e28b8538932717d44c94983816e171c4e884df069e1b0c35189a70a76260c2938e7e87d318a41f44ddb89b2376a9e5c63313454f2633b8312a78f18a42bd50e78a360f9487380c6a78b4f14517850f14514f16288851318214f0e01b847727831ffc9bb84fc928f31642888a3a90b7251c288885aa45348a46b353bf94b2143c53d4a518a22143c52853bda77a30ac2888a2ca77b14342848a2ea45f48bc288850d18dd495e6de83db08da495a9ddc08f01221ea291ac55b0436031a67bd23514ee143467b53b98c2e353a9dbc36b0a221b8a9dac0d10392045a81cc4f92071383630e8e0ca76742f43ea53b182e646f29d7c17300f54eb62258428a757071c98c496592ca26228bcc04d22f10cf6354833ca7530ffc8f653a78c4e4a8e2ae85f28d3f1a7c95153a585ba22f227bc3bb09ee42929d1c7ff2247448c27e429b86c60a6a9d0c62f0cb54e7e1838312a73b18ac11090c8a6fb146c1f2848ca6774cec01d52a7a54e15d23c3d37d04a61e1a837c6ab20dd4e6e29290bea7331a5476553978c52160a9cac5c90c721a5c40b5155811e45529c9c2c904654e4621b83bea71b30141c08bb2a2af116c8ab500985ae0a02374c525200a1f6480486e8a31b146c24a4f9d8d16144c3714f9ba31a31b258acb151f36161c7ce4b158b1616247f347a5874a07dc22d87a49627172c9c68b0f1636172458a499d933a19822e5d38f0b962c342e78b088b97172c2ea8b12a71f174c2ec85db1a4d4e369c68d2f0ba234a29c6c5cd0bae34d2391c72301814df6021937ca717010c03b53898696056a9c3c0d5022d4e162ec89f4a70738b413c53819cfe13a473e49af837626ba3c3c78705d94dfe2cf8684a6fb094c03a537b8756114c1f95379807e01da9bbc1d502fd4dd604380851d5110be7488e8b085e3a3a2d9ce851d0e3a342d98e8ea6e70aec17941f383e608ba9b8c20305aa08f29b7cd111976131c694536d876a09b29b5c35b1feb0c1419f805d06291c262c48ff50eca1c242ee53699a920fcc9b3c013003218fa9b2c45d0a8543f631190fca6c710ec3ff53618c7614a4374535f85b2090a6b6c5231ad90a4e3518292a6bb4bfc01d80f506290a2e23084c305154d461829350a6b7041c85453598d8e189446253578c66366c86653558c72355c3f889879032261a9a9cc3707022f728dfc3050669416611483349ad31c74428497b8b9e460225cc47509711dce19f90768b2f08844bd45958a1a139e1b286e286b30cfc41d41f98c661a3c3438553230243ec91f89a3105620c40e582e905c20bac84f871d1ad2222c2fd85950b2e115403483ab04561c940fc80b5237e139c21841f986b207e43b991b4917b153c38d871f117a15ba6cec6c920b117e66ce85f8a6a30d046d145ed8d1217b235dc4c30d7635fa979c07325be4bca9a7c4e91e894d362c985891fa108560e68214a697069c0c0534980c64342853c04101a6062c0648171266a01da196d0a704da4a7c01c832d04814d0e0e4849b26314cc622c8806a5cf0ed48238df30aba09b2915c08f05aa03028dec45307560fc28d8c0d3037205c27b8c53f037e3dc2394c0410e511fae0e487eaa2f30e9424083c8a1fb155c2f95087819601d27dcc70b00ed291e0378527148e3e527dbc33912be3ecc351852712793e7e1ba88d29f1310ac2974f3580de01b47cf83231e693c96037806d22f139060b491bc9c0f136c6b04dc788c212826dfc62f200d291e03683231e4926be06481e1227201da4bac3390a4e14944ba49ab8a1e131c915499d9c0e1aca48bc07100de3e3c24f8f94911b136c7c4464b8602192a19cc339111923a66df86b0917b4744107826305611aee415865f8f8e422219cce41122e197c05e807100de0ce44d786a1148e170219cc3391b8e23a219cce41135622f44ce89170cbe18bc038806f00da421c18286a9266226bc19c833f128e1aec9a14e41922e197c2d08e4111d20d0480b4e41922e17944d78dc7917a267434a89ab0cbe18bc30e85d71d9626a67208830917b245c2f18917135226bc2aa865f0c5e26ac05e864f1346188c6e388bc93531554038806f25cd245e32f80bd0ca11d7e2a6861d109a213c42887f10ebe1c048d8465f8cbe01bc0368917070245e447449a38bb60b9430f923e8cbf26ac4a382e90cbe01bc03885bf0bc6267430e85e5135e171c91f86331352) (ReplayFast.packedGroup 6 0x1f474e870503aa435472e442f80f23a8472980c9036e02fc748838f04b209ec18e90eb03061e2469f82ab050617c4328864f1d1e16dc2f5835d1d2e10bc743820703aa3a7213dce5304b20e3c15f80c922a23a2c021878705060a1474782030bee139413d8e970b0a181c6a38e9880f3394c06480791d0e385e0ea89c68f4702fc2db8e28840f03240db80bf093e11645eb82bf058a07667488e171d1d01e616681b71ca602140ec8e970b0e116c56a807904ae07ec74541d983b604440af81d9010a0b343178e531aca42ac01c820703f6080c2558e8b04da095c2dc87a320f6115c8218e98a157035405f8e5321ae42aa895c65905e5435e0db80bf1ca6454418e8e352173101474a407981aa02140db80bf00f142ae745804304ae1ecc825c31d0479410e6f884f69fdb369c7294fbb9f764dc27e0c2bb244e3a427ddc2d11d263e2e1a282fc9eff105474f4f77a086046a7b7c32301b21d943dc849d22791c2674588990e113d7e16c8ea1017e1b9c29d8e9c8fdb0e3c0f24015838e019419187ed221a44bc8a0801504691fb600780110fd93d3615c82d11d1a07dc1918f43846a42c47a541f3849207ca00bc0170032045c858822e9b27364c74c4f018f6a1edc2d390a3022e00541174efd80d6030277dc18902fd388689b8e211d193afe0de82bf0e95057604382c5221904fe09f815d065f04dc749413f827e3a4a194c13d026a0576093812300da0c740558d651386394c0ae832b065e0ca47468ebf1d2e4a7c2c28405081a3a5474f922104a21c1486293929d7f02ac059845308b63a64750809101820b5c1698e8f1d2207dc126822d1d0342ac03e4ddd84923a4c1958e8c8f771eec6ee4e7f93863a1273ec1391d3539b61428e8e840b07ec10283189cd73a3c7458e91055e0a1412a8a9a9cd3201c20d8e949ccb0e4c7494e6386563a4a72ec60d1d0d396604390d686fb0df40668e890f0b052c749437d884a3a7c32c82cb08b6164c7228e3f0f0a4da41be82f29c8b093c1268e9f1c8710947294e3f8b26116c883914107e600647f64da782a23a4a6c9c4411d29322627c9046929b1624423894c9827072c0e18e9d09f23a1a423c0030022211a5d0c1d107fe14ea58ace451d09279e0e18e868e231c4411749cb819204dc74449c78dce3a724e1c13b1d2516862c983a508b60fe22cdc5a10b3526fe2638b20936f462c64449b398b60dd4609499393262ec41c08c0293270de41ba8b9e93074e341bc8375174112b69938b1f07022cc2255c4ab095a41ea4bbcbaf07023002258c4b10d09258e1d28da492b706ec24e811a929b0b2c1289242925b131c57f49279bc6433c490c01707e124264848f7f1f2e092473c4909921209441258e6292133dcc12b8e6692074b7c97a48f386ea235e1bc8b9c9123143c28889e688d3066c408403388d2488a00fc01f0066470c44848af87ba4f1a455c3dd272d224600f88911142174c4e548a78682369a409c461098612122f6c6290a360f9499e4033806622542ed89be80673c0400fc033003e146c202840b020e1252019c01f016e024404685ed0d8e39fc0198813110219cc2ae826d096e049c09848818122023c41c48138122023c33f88388bdb204c00f85ed0a2e3d022f6c9d90172193c4b9899b1366149405b85390a1e24d4440816910de229c30a862d0c52277446889c30c66099c1b185ec914f147c202933c91030244047808d1e9a3d842fa8f5e9027007c01985c7102609b4431c34f0525204e26f8812903b218c46b48138d42171c1a786c28f971a2c90547778c4e1c4a391c6891c8516364b18375126910fe316901a84d70244047858c84d319dc34085ba834b0a6c1338f770eed009e30e861713864eec4ec401f834a171c134826b004e007c35280b90116023c1a182fd13061afa00fc43f004e1a9413580b90122007c04780310b8e0bdc182834306261afc40e82270db608fc409912a887f09ac21f4027869e009c05b80b90e4609ac3e5481d8b8e4bca3e5c5c701720bf4979843f91020dd443e426b8b8e42341a587cb052109a649a88a704d224244ee4269806202e4135823f034a229c128881d13b210fc134801f06b2470c1ad426b834a229c128881d13b210fc13488a70b8e22ac4ee86a90bae40544e1426980c602e405b80270122022c047808d0e4604c41a58f911d823d147c78f831e26030c01f8453075609ac1348976887f258c490915d126a229c40e89d9034a095c12880b9006210fc11f91c31cb920769dd8993138510fe43781a5087e2074045808f011a3d0c75f8f6f03220c4477e481d834a022c046881d06ba3a9a40ec2670edf030c3b7416182c2059485c443f80c602440458081011e02347c88ec11e8a3e3c7c180c3007e05840b28453075609a413590b8834b22bc0d2843f1156171c35288dd0dba207246ec62907ba4cf2457c1a5087e171c89593bb0172193a0d2c43f0b8e06949dd80b9016e009c391864f0b7d06960d288af202610fa455c8ab13b922be05c829105ed069621f895b11ba0dd446e8efb277602e405b80910116023c046892711e61b6c36e82b3034a2464327892d115e140471f8fc091e7171c47948dd929a240c4a6838111b9256e4a6892112c52536045808f036218ac159492191fe0dbc49a48559f16162c7dd443f887e215472e491d8cee))) (q (ReplayFast.packedGroup 6 0x3a2c70e82a51d1e07dc09b84191d0a3a54191849d046a44142d045df9d1a161474990291c3a0b3c1418e8f0eda1e942fa8d928b870b1c98942a78b26080e71b8e8c83b3428c781401385923a32007c0131ca61e1474482031d36076439c82a71d0a003c217c40f1d2d003e0078e8d0646256a153c013040f270c729420380263fb20ecc7b904063a7c0098e53001e3a34211840f08363a6c74b8e950b1644f424c849d03b23a72101c0131c8507660eb8e84836f0114868401380263a7c0078e8d036e02fc16481d91d0a074c0eb81cf1d0e3a7474480850192080c74891fb054e1d3c10342a7801e3a3403381b70e961164147c40d1d2d080e0ec8e85039e3a2406481d71d3a004c74f800f1d1a06dc126838f0406081e0f2853f040b108474d420383b23a140e78e890192074c743808503ae3a740078e8d0592019c0db87510e9e1bcc88b874b268a0a3c22c85851d42080c74b41d9801e3a3419181b703b20a9c08d8e8703aa410c74e41d9801e3a3419181b7017e1cdc2d390a303b209241268e8b1d223a4c17c9029054a3a2474780c9010e07dc78186430b0a408c75041d9801e3a3419181b7017e170c89380d9019607647454013801e3a34128820501923a240e781cd1d0a3a1c19180131086169c003870b00f50816103800f1d1a09440db82051d2e162c1649368840b10bc74c800f1d1a09441028e9d040e177c2fbd2212171177e044800f1c4110be0078e8d04a2081c0db84051d2a01f402287070e1a1bbc37d84f71d42177c16182bd1d1e3a44303842f23c5177e0078e8d00ce06dc86880851d0e074c58a44f784a20b2c4a6442f87fe16142028e9508163a6c8e1842f03fa22642ef9205079910be05f828086ff38b4140433b8aba181c2de4207801e3a34128828f1d4202ac1028e9d08b23a5c103832d8e0a01f2102c00f1d1a06dc102428f815602cc0078e8d036e117474e81d71629081e86280b3001e3a34103858521a608bc1198e8f03e20a3c157c3231d090a3e05f81d71d3a115412bce990487181c1404207a27602ac0078e8d036e080c74e820583ae170c7424203815602cc0078e8d036e148422a8e99076a4db458a81d31d0e219488e85eb1d1e07dc19d41e7819a032c74487851ca501e6160912a8027073c0e68e5d1d09003e0078e630409003e00984f71d0a090c0db8e5300f2032400782570236169c385807c8027369c00940799d12074474e824300f220140d0c6e71d4101e674481cd1d0e090c05f80bb016e358c0fd82031d163a3c1ae81e703d62af44f18ab70a220da40d0872f0e421b4c3d0828f1522476c157400f9ca6090c064800f1d4220140fd82031d163a3c02180750e1a1e2403c9135085d003e729860d001e010c1038e8a801f090c27b80c9036e0cb403a800f1c650cb60318243036e032416690d084af394c12180bf1d36126c24e8e9d1d2e07540e88d951d0e3a2474f80c91f0e13dc3d980431d15004e20787851d363a14102831d1d123a5c24e895b0e621cdc39c90c303061ee40098e9d08b239a2009ce97040a0c743c28e89048607546f38257040620140098ea084af07547438e8f06ba183c40a81df1579090e1218e851386095a121c32d04ae103c05f823d03f63a2c12185f70b4a3a7c12a8e91017e08f49b881fb06fe0ad4313864e8bef3a5c05f8257048616140db8ea108b63a4c0a88e9b093a0fdc3da85a7022e385c6f34013863a1e1474480bf002603347498f8b1d210cb61a08e9284af02fc72982571c52090c74582531bba3a446a38e8484af095c74f85a51d420cb474281d7138d0cb612b8e9f0b4a3a842d58e9708b637ac2fb8e9d03a20cb26f5ce53017e08f40fd8e8b04a63a446a3c2fd1ca63a4c1298e9107260cb61968e888bef3a5c24f8585036e0c7408d87390f7217da12bce53017e095c12c8e8b1d263a448a8832b1d0a01e48148e88900b02fc11f85a525ca3a5c6a388049b2b075c0e88e8500f23a226a3ce9f017e08f40918e851a8e127c74e81d11d12369c03c4d47817e08f40918e85063a08fc2c281b702361ce42d387b90e16369c729807b00120fd2402c0bf047e4b9474b823d063a16140db8e9b02463a1424e811b0e72169c3dc870b07ea44f40048e9500f6106c72947a3a27a3a52217ce9f085e3a42306c45b08163a5a2fbc49f07ed13de18e8205817e081411e432d80f23a7c72980c9036e02fc031832d063a45449b882431d163a3c2d585a51d2e3a8422d815d226e4e2a196c0791d3e394c06480bf1aca081c74582531d223a4c2178ea1059a004c74b85ab047e38dc1968e8f092e12ac0438e9d08ba3652217c0bf0b4a209c3268e371009004e0db82cd08b6004c24f8e9d03aa3a1c6f380850df1004e8678d95010e004c74783f90b0a38da103c0bf1ab2454203cce53019206dc05f80791d4210bc27b82571d16454471887a3063a161474b82071d3a07547438de70c1a38d439c85a71d2a1ee4385807700120fcc2298dea89ef10bc03c8ea11ca603240db80bf00c635942fb831d23763a2c021935f047a4dc403a85850b6a16dc0f88e8f0e0a44dc83d8e97058a057489d8d4708b23a6474e84f703aa17ac19d8e868bef394c06481b70bee3a2c02187b300ea3a1c38281d521aa3a7408d9043893e126c74b840b1d3517de03c8ea11ca603243d18e97040e) (q (ReplayFast.packedGroup 6 0x3a4412c870d0f1202ac00182070052003c1be8e8d0b6e48ac7508e8f00f20dbc003437d840e038c157429781c63a14017800f052d000e0718e85019e00dc1368497081e394c00180b10156045c85685f68007081c0718e85005e003c0018e91052f489c122c3231d19000e2078e5301c63a140f381c7006e09b424b80e31d0a004c06781171bc6169c0018fb8840f09142d3870b081e394c1038e9103ce17da138c40d1d3d09160718e85019e071c08a420781c63a14067820705a60b441678ea11d1a3a3c2068e9f0b123c0c8518737122108be8588f02840f00bc0078780800f021c0718e850026033c01a800f038e001c74882071d1a0b4411686f90ea23a842db823e845b0b4401a904a840f038c742832303ee001c74881c7010e019400980cf006e00bc1168771221a09cc2f586411d420b4c32186531ca6168c74f8603215d001e0718e85038e021c0328013019e00dc1038e87045e3a640038e8d064608b43ca910d071234fc22a838b1d123a746d7817b2041001e6b282071d0e03a407585af045e3a640438037006a09b4122849708ae001c750831d1b6108be1038e8701d603a40438037006a35941178e8d0b5e09b41228497046a001e0718e85038e004c06781190e621cdc2d3911703061c2c1c48d3f1d121e14729829704e609c400382e300e90a5e2f586411b8a3a82117c2071d0e038c74281c7010e019400980cf006e07dc191822d0ee21e548868273236a0e242f582e31912036474e87610a62169c08c422da1ca450408e87e11e05081e0718e85038e098c067815f045a05d427082071d1a08bc74c90470bd616cc126824f1efe394a117c0cf01c63a140e3822d02ea004c04384e1040e3a3419182971d3a07dc01b822f04da125c8978f4b085a20fa117c5851e061d845d092011a7e3a22103c0870026038c74281c700ca098c0af822f06ee169c71586ff006e00d41038ea1048a16142d885ab1be63a7c74c86590bea1912122c0e31d0a071c00980cf006e00d41368497225e08d618e8240840f0b642db8206845f038c01b8035045e36c42db830d262209b2117cea108ba115c74e8e9925ce37cc3409048845b1cfc89b8405081e103474a8e531a7a3a7a103c24504da0c7424b8f4a82d71d0c0c187750e7e45040fb83230f3208b4171860e81c7004c06780371aca038c07280e71d0e02142dc8805046a3a8416982d705b23a447478e8d03ce0d74033816b040e3a5c3c18e9d09623a640e284552175081e2dc82351d420b4c74882d91d1a081c03380e31d0e0b5c747835d03ee079c40280850026033c749813b1ca604dc03e8e890e0a1c2c386838f2276015c3a586f30f120bcc0f2827302ea114c4ea4207849a081a0b5c5b9046a3a8416c8e8d05ae3a3c0fb82d31d22079c0718e8701ce03940098d650b0a16b42cd8e971d3e093c3d9816b045d08d640285b901c63a1c04280e701ca004c6b2837d1d220b3c1688e8f1d1a13dc3ae85a90b0a434c4e18e5304a23a7c11a859d1d2d08d6746806708b647540648e89046a39f22d4c4f70b720df474882d11d1a019c0718e87100a0214009873923aa270c74989cb1ca513de0718e870b720df474882cf1d1e0d741688e8d03ee201400980cf006e445c861827302ea17ac2fa84e1214a3a621bec0e701ca00dc01a8d6506fa3a3427b8e970b5e09b4094824089ef0df474681e71386394c22d803501ca039c27b8e9301c63a1c4028085002600d419582410b0a2b5227bcd6504b23a7c749832b048216a49bf437d9c8a079c40280e31d0e021400985dd1d3a117427b8e5306fa3a5c3c28e8900ce079c8ba87890f2e19647bf44f7900a019c0718e87010a004c3de910c880f4d2427b80451d3e101c74a45dd83ce004c0108035102a116c39c8e970b0a1014207840d1d2a394c74f86591a7a1c2438687890df60bbc70c85dc902b019c0f3880501c63a1c042801322ea1e2440a8e530f0a3a243cb8659084a3a7a40ac80500ce038c74380850026443401b88151c7e3a5a40ac4af04da1614921480581c6279a3d9c1c30026033c01b81f706ba3964869817508a61d742708e99222e42942f582728c07003c1288efd1ca512c6136860309611e0e257826c8e730394071845d08b6115c74e8e971d3241249b645b9805200bc00780c08b5f16c42dc868480270ae401a8013047a0b3475088151d2e1ce400980cf005e003c6b2831d061a210c2c285af100a4c0c07384791d0a14f474e87831d32181c3d98e8e9087004c15c8035047d205640a830d0e72004c01b8d65059a0b147508e8f0b6e1814981826c902b004c15c803504791ce615c803505021ce2402c5af26651ece7e082c31d19180e30188648f4b17a45898e9e8edb0b2c24f85931e851d4622d84571d2e3a6404887808e730b1474746138e0a42f4383840d08323a5c74a83a51c363a3c0fb8613019e1ce41698ea108b6164c1f947399c363a3c38586f30e0a44ec00782fd05f240a41c582831d121e640de8e871df60782327c24d210d0a9e2c282a68c87003c1698efd003e3dfa306c2d30181177e1d2845b0b0a0fcc3dc870f008a168474485df1d1a08d47228e908bbf01141d2845b0b0a0fcc3dc870f0bbe3a4406580768bbf01142d08e8905a240a22d0c0c900ed08d62c283eb0c5e1e147298e8d0b7e0b2c2ef82491d26) (ReplayFast.packedGroup 6 0x7643c7840f1d2e116c212841b1d2a0e941f987b900d21e147448e371d1e0b1c0de872503ce3a441688e31047e071499782f883b3103c74b845b084a3a7c20d8e95074a0fcc88380690c5e007c3c28e8900d6000c00785bf03b201540fd803b0abe16ec19886a91d0a46ec9b881bb1d223a3c0f3815c83b318bc212840f0b7e3a5c22d8e9f08363a541d283f3220e01a43c28e891d1649ac0e28fbb1d22079c32c8255113e06f4160910c838b109474f841b1132007c00792271cd506861918e7e82eb04ec7424173865204aa08ec00f244d046e12681e70f7903ae74281c71629033e22d82c103ce033c747808701d63a34722915681d73a6c8a3832b1d0a12740e38926819f0b040f380cf1c6e03aa08ac5570b01036602182c103ce455c03a8e8d0e0a01bc89d80d881c73a3c0de815c81b3003c1608dd122ae3a3c9158e8c819f455c101407d9d3e081474f8e93019e3a4407184251ca6036474481e70c5e358c03e870b0e1a1bcc3c484191d2a01140de82ab0f2e0e3c201861f03ca0dac2a08e5081c7003c07180eb9c8a3a3206cc00f0f0a394c06c824d1d1a038e16c85a51c7503660f380eb022a3a3c382913b01b23a3416c80e2822b1e14076c07d1ca5036686280d9026e0aba075c7851ca6003c04782d722aa06540388e851d2e053c74d849d00fa05cc8de8e991a8a161422087a281c7003c03785a5245638a43268e8f1d1617ac6e840cf9d3e408c2d28e8d084a394c2c284191d2a01147498dbb1d1203242d082c90e0a184c86281f31d15005e00f800f00e602cc3c08e9701923a247428017093a3a6c0a78e92802f3a1400f800f00e602cc3c08e970156029c05480c100de3a34301858b002e3c041f940b59cca3a22059ce5301923a241978e8503ce3a441688e8d064609441698ea10b120b3c74790d3218a1c143b085a7014e0454002807a807b0eac22b90bd07e6164c7468585237a125c034873d22760224001800f007a3a3c3c985f509c202cc74882d1047e07c4139835d20fe3a1a059c00f03ce1d2c0e585371d3900f61d58457217a0a9c1f940138a7e1fb2003ce891ca6004c0038e9100e23a5c2298e99015602cc0378e8d1d2602f419182651d160be415684430079004e05a800f0c1a004a05ac091003e3a6474f8453051d001e037800680273a247298e9109d63a34067831d1d120e3c72980130162003c6b2853b0a7202d424b86ab08e23a1c08d907b0e6e060c3078e8f050218146fa83271d25033e1c78e53002602ac059827b22a23a7c74585a50f0e139473640b5801e359429d8e0f1d32114c74b85b7095608fa009c2d9000f13ac746400380063a5c0038e87002611642298e9d1c1e3a62009c5b901d602d474680031d2e038c7428013019e03b475085930029033e07580b51d1a000c74b80e31d0a033c05381e71d220a5c16982cf023a3a8474787370b260762076c0eb016a3a340718e850026033c16b8e8f038e0c8c84e40eb816a3a340758e9d00063a5c007849701da079c2dc8e91052e0b4c16785371d423a3c2c98f03218205d2076c0e31d0a125c0758e9d01da06ec8798e8881db038c7428497016a3a3419180eb1d3a001c743800f01da022474c84f90a7903b607180ed1d0902d62dc80eb1d3a0b5474782d91d42021c00982d11d22079c0718e8500ca071c39280b502ea033c00791c51bc505d60038e8700063a5c27084f90f263a62075c1751d1a03ac0f38e9105a216e2075c0031d2e033c0718e8501d61fac87281751d1a072424f8065002644bc0ae8e8f05aa08b40d040eb82ea3a3418e80e3000614840038e8701d600d4120823d097a3d7a0bac1c51d22000c74b81751d42164c2dc80031d2e038c74280cf059e3a3c191822f0fd505d60e281751d2108b601a80870112095c74741c581c63a140e480031d2e127c00980cf03ce08b47508de3006a0712116c1e701c63a140e480031d2e127c00982078b26391403c41c5810e02247478e9905ae090a03ccd4926ce0fe2003c079000e3a4203cc0791d4205d6014802f02d7003c30640078b72079c03c8ea1000e3a340718e850382000c74b8013019e003c16b8e8f06460d740b581c502ea116427085391d3901e60038e8d01c63a141038e9103ce01e2103c5b900063a5c0038e8d0b26038c74281c1019e003c1678e8f03ee3d341ae83230eda125c3c88e9d0eba430c880817480f30c8c00182071d2d001e01a800700f2079c8888e9080f3001c03c8035046a071203cc0031d2e00a4017800f08b6425c750400781c6057c6cf8035000e3a7c03c81e71d22182c168842505fa0c3419b8e530726032474440798b0a001c74f859f0b4a01e40018e971d42081e22d81c581c63a1404281c101db033c00986f880f3000c74b8ea108b6038c74281c1010a019400980cf006e003c18e822d1d22079c9b891d50e4a3a3c86187b906ba05d42708df1214a3a641d581c507f2471474e400781c6000c0af85c7000e0b642dc40079b3e09a42dd867f01d9000e10380e31d0a09142078e5300f2000c103831d01c63a1403280350b6e16ac30593711d423a7c7488e8f0cb2079c12c81c7000e38ac1b7878926e501e603c840f1ca501e603c8003040e038c742802f001e0df474f825904a23a44258d2271d190df62d5824480f301e4055807c80f3081c2068e9f052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc80e425989aa0bc212bcb991755095616982cf1be1094e2c884490569092e31290b4848b00e413c827f05ae444a121c4c71ab908d62b280e28467258c22d86fc82e3012c062818d1bee05c2117c0350042089a116c5d70c3e18e4894914c840f0d946a7420589be1a943614203a5fe0c620fac8cd0afd07ce1f390a883cf3fd41ac41e5860a0d04081831683b30c141898dc1043e04a401d41cb868220ea0e3c55f080216ea0e2c03b01ea35620dbc30521dd06d61ff9014834b0da41b08a2c8033006476c8ebd050a3b3a0d0ccd10a4e33d20bad2af19f105ce33a8683066d05ae97c85f2827f18742e4854d0cb623d42b6413789a236aa08ec30901f2361208dc61724b104661ed918c821f18ac2c040ed8c5e43f2075c3c108564ab2071c43b1071036610f810f0631033e9df85130a2232e205ad25f24b632e203ec68b25b501e634086730669010e30f86310aa6069201ec0dd2695006600c8fa3051a3de200cc29505123dd200bc6dd0369003e1d38dfa8013189469d4007898a131c62a40038012001c74b8071002e006474682bd02d6394c0f38063001e000c03e801f01820b5c7478087007a443489b8d3d217100f6003803d1d2d000e0038e97007a005c00c8e8d057a079c0018e99011205ac72980630012001c74b824d080a06dc74a403d801e071c0e58e851d3a004e257853a80073a8400480071d2e005c00c8e8d057a05ac729824d03ce000c9b6840d1d3e03ac4a684af0169000e00c800f000e3a5c03890e9002e0b7475082db00123a3415e816b1ca609340f380030b0a0ffc206884701d604ac20386a918260cec8234009802e006474682bd02d6394c12681e701d602c40038e9702d6394c00b80191d1a079c001800f027e04ac25484af1d363a7408d87531d2604dc0098e88800f000c007803d0162001c0048497027e04aa01ec0191d1a00f400b82bd02d6394c12681e70de100f62c9803c8013001c036804308a6002474c4043802e006474682bd02d6394c12681e700f2081c01ec58b00fa3a82004c00f21d2005c00c8e8d057a05ac729824d03ce455c750807d05ae162c74790d30eca43143dc870507ea00243274007802e006474682bd02d6394c12681e71d0a3a4c01e858500863a8437884591d3a001c067824d06464e4c3b090c50b4e1c1408c80050c9d033e24e814f1d35010e0b58e53002e006474682bd049a079c8ab403d802e006474682bd02d6394c12681e700c600f4750859308b61e3c920403d802e006474682bd02d6394c12681e700fa162c37b8e991a8a0474747401981b20b5474782d91d420ae400b81e702d6394c0218e8b0032096474f8e93081a108420c8e971d363a542ef80ce80330b54747808705b23a8415c81e702d6394c00c86591d3e103420c8e971d2a116c1d2804500ea4d2438281cb038606f485e803d1d3a3a1c74483f11d32125c81c401985720b6475082d51d1e038c0f3816b1ca603b4196808703ce05ac7298063001e44ec39e874b0396070c1c18e9d1d0e14e41398e0f09c2006421a8e9881db0ae416c8ea105aa3a3c071816b1ca6079c22d845708ba3a5c74c8e9d081a101474f8e951a7a1c1438687890f2e0bcc744838b1b5e062440f8e0f1d0d038e0b58e5303ce17d474c84411d2a011403a87050e1a42f43c480e305de099c56240e38cb218d43188e9f081a1f5c74b4043810e018c0218253050a07d403a87050e1a44ec3c48dd1236a038c17683730c6a1d2a06cc06f002e079c0b58e5300c6003c8748e99011203b474b80d908a60eac12c825300fa3a2c7498ea11c52454419582c10b0a3a140e3910881db01bc00780c1003e09c206cc06f002e05ac729800f24560304747801f00fa3a842fa80d91d1638a4135889c81c70aec0e240b583963a7200bce91002e3a7c20680ed002e3a7c74b807d1d42038c20c8e95074a05ac72984191d2a011422d83f30f721c3c05a40e381c646dc74640e39d2e005c0b98e9908823a541d2807d1d42116c076816b1ca6018c1f9910702ea0bf474482cf0192038a0bace97002e01f4750845b1d3e03b47498421083204dc74d8e951d0a12741d28323038e3dda0b9ce97002e01f4750845b01da0eac1f987b1222e0bf417f82cf05063a3c0fb85c2816b168405a40ed81da3a3400b8e9f00fa3a842c9828e81db161400b8e9f05a238c471b914b05fa0be415a862b0f4a10848384017803e03b400b801f001e16242c58ea11d2e02ce1698780802f02cc0b58e5300de3a34128806d002e0b2407540b3803e05ac729800f01660944258411d9d02434a059c01f016603b608e8e8c8167007c0b5800f23fe030474780b321a6431438280ed02d705cc0b58e9082e705d42c2840f1d2e068475084251d3e007c3c28e8900d6000c00781e70836030474a82b905b20b5c1d28e8d1d1e369c127808703ee434c0de8e9b0c7e1d947b787b91d0a0fd424b817282eb103c74b84251d3e0764746858b03423a8400f87851d1201ac007816b1d22093c20d80c11d2a0b5c7478da7071e3a6c5698f6f02ea0e6a0b5c1a11d42109474f801f00d605aa0ecc1a11d42109474f801f00d6003c84b41a1884a3a7c0d08587085d071614282ee8343103c74b845b08363a541d283f30f6e428c0e28e8d059606842128e9f04663c0c127824b1d1e3a4470d8e8a838b) (ReplayFast.packedGroup 6 0x17047c082688ebb136c338d05b0d0641f231ac06b21ed16b6297859105ae4e0a26cc5e707c2136435e86db0dba37822bec6a50b59113631a865a882719cc33a84d91b190e3e2ad81fb0af90e365ab8b6509862d621aec80b242d0ace399829a847f0e044fc4051884a014211ec08301123ac2119c08d201a20fc0c040e58f4a468431c8d1880a307ec119823f017201ac02a80510836451c0a280e502224cdc07a803b02e638dc888840f077e4f1c222844705660d6a119c0e5022223a411940959eb23f247b58edf03820252119c05500a207ec20d80f5028a08cc3f0814100d646ec11e80b905b20e6c88f803b07fa16ec80186708467051c02840958096063404a405180a2104a0e3c7310dde0f2a0a8c2e305d22e4a0a5c6890d163302098c36909c50146098834100aa4dc48dd834f0696470c1ad862d0566111c2268051071904ee946933a826310940fd805500d60c54182823d01720b6411940e583f601540358425029604bc09d889f062a0394182823d02624d7405f82d9038e04aa0a5c42503f6052c88891471c6e08fc97c8205017e1d740a0814522ba203c794839b02a23c54782838f06ba301431c8c0882a30e6c40281511e2d201644e8f088ebb052c209cd59228d0e3e787838f1e3d054632c8c8d100a32520a5c42503f60154035841311d208f405c81510296050418a823384d20ff497f415180d601540fd841b084a23a411e80b92376104c0a887eb081e400c119814501ea1f8488f88f4846707ec20d842511d201ac207815123761fac02a823d017220dc42182b926e2104c2c2807302ae0d3c3ae81bd102a08cc79c8f2f1e763bd4240838f18c2318c2ed8ac8902b3c7c78d8f1d1e323bcc40a83a50902013422dcfcf0f6108ce066838f046619647968f331e2a0e94043845a8467256464c8c6d18c2130c119475d82ae3c3c3ae8f071de23c44785865909022f0c630836f183123d62dd803b0ce319c447a83be88b701a422d910884673cdc79882331e5523d637685b5888625aa209c2d922a216d444c415183f61094209814702a20c546ac926f04d123a63548898852f120414b48cd81ee124244fd147025e356244ec38f1e2d22661a08305066d211e04883bb080d20fe364883e90873fec9ad483f8d0a208e23c8822906f096423991c8904711dc01d481f898e2b921ddc3bb265920567908f1b12c63c62402c5d315ad1fb626184c715d51fae1a5839a8fc340d410291468faf2c6c55182e715b11f4e64392d519291e0e2f387828f83155c3af83828917122c81d42858d6620ac84f853d050a17ea3ded0011a4633c42608ccc84df34542938ce483ef07dc161826e80eb182c99a80748f6f189c2b282770be51ece2f382928f4b468468f47a38d0e463a3cfd2711b311e661b58b3280eb010406480748f2f2ab455a84c715511e4e4038045275d1e46327924723791e2621d80088233136c08c478789b637523c2c6890c3a139a39cc73910551e0e1ee86028f03131c75947758d22174c35947718bc643222f7c2c70bde1f023b6ca41098e28ea3b2c6190a611d86513850d17fd1d7e3238d3a8ea34cbc93f44e389c60dd43a8475d9cc204ec78647518702284a3a1c457225d1ce63e38eb28e6f1ca41ba93c48e53251c289850f14811c965f5861917e91c36643861919211c263048684858b0b241628f828dff03a40c2410588ce14b425040f781ee041401d41e38372078a37ec61f24f1100e34b840287e717241f942598d4e096237dc1b9214d0a5602282948df31a6490746f7886e4f0a14dc61b05351bc630e93948c9f114c84a44f78dd613da102c349040919363168d9c838f1a9c0e34645855241a2321c51b0fa5190628d8dda8c7f030c9bc461389324cc2305c18b2361145628a8d6a8c07188c41b45f781064dd22fac1d3213111fe30c847e8bbf1a848c445dd819a34e22e1c6c91be915862858ffc86170c2c2b045bf80ba41b20f1c0c503c516e60e093868b670b5c3038d5a8b6319d489f432d8dd60cb22d7c2dd0cc116b626e90728b57076c8c190da8b5307f480445a38d26131c287904e8b3f13646ea459d8c5e43ea2cdd14d0f3e46ba180c3011045150631c875f237113be286816909dd14f670486b28a631a1c8bf44f78d42414a275c54d0d3d13461b5861f0cf512f61b4867a8963179491c44af8bc24232255c61f24c1112621a8d350c7a34da21ac6330c7234ca217c6190c422d42203c34126ba040c83b44038aa6243a116c2e504590fce2a691b91ad243721f8c61d0c66366c6b343838b2214bc1bec2d70ca10dce31c813e86771744952433186ba3e0a197c34310750cb61a683130cee1b02195c7270fb61b943f381990a890ca61829298864f14444ff41158c46045218bc30310450c36107917c85e711c46cc42f18c7a4b42119c069046501e603c85bc85df131486d42ed88c21a4c47442db88d610ec9d184928597155c0718629022a25b402d82a901450af62d2935e85770aec4fe836113f50aee1b38363144d0abe1b5836516850aae0bf818503aa13f2007c457001d0a9e31991d0852f116429f849907e24ecc26440ab8f621c1c1f880ab00ed0a567b891390b410a3e069872885031154700427b84ce046a070c0e123b909ce182932d259109c68918ff284d735dc110810e830303740c0426588f2)) (q (ReplayFast.packedGroup 6 0x16ac18949478bb6185c58549419a2a176c57f49319502176c4f74917997e176c570491186d23e72070c0e12445242e2398874867b147c19e4905843e00ea47dc36b243522f630c88bc91eb0d8c90d48e98142393a153c267054d239e376901a849318cc124433983da0ce2471c62f04c637c246fc20f01de3722191c3c101de147c19146478c8e0302469ce2d04fd233628887a2916f05a46a848a78682227a38cc7ef0e324742451c107114d227e0839076913b07cc01d401d803a4552119c01d046520fe00e883e90470074411413b803a04ea423c01d108d221e00e88cc906f007441b45bf803a16fa07bc01d01ed1d4600e8750880f00742034203803a080a132c01d04c909ae00e826a838b00740e241d9803a0762070c01d01c1220e00e911e90eb00749654273803a09ca42fc01d21d11eee00e87ba8c1b0074306485b803a4bba40ac01d1aed085600e82148ffb00749ae47f9803a4c2a194c01d06511f8600e92fe8f37007497e43e9803a0fa23bcc01d10bd18d600e91fe8b5700743cd4579803a4072244c01d203d030600e80c08077007401d447b803a3fea1d0c01d20050e7684f87fc8727077c841429b85c60a6a1a9c26709550cf600e80a1139e08540d9433981fe273a195c62d11890c8e05092ad036610ac91d42b38aba4cfa156c51f26b1064e29181931d660d4c3e2818f1e7d064e0c9832b24d1053e0a790cc84a318b405082b484931c0430e93a50cb905661338762829f0acc3fc4149841e0cba076c03508f502f600e83a08177098c07640958c4a3672036c01d02124c0200ec01d00da0cf426f832c80db0cf400e834d00d901c62e4935480db007426f801d1f660ce419e903700e2149c03640718bce0072036c33d003a13dc82b897f206e171c3758fb312ea083c4bc864d116e4d548f3406b844218ac473401d867a0d2c00e88a3012a0ce444e88e91122220c263806b09aa221c3498d8f1b2d01ae038806d00d610a40ac815b078203bc0ed8488812b0ce419e806d00d6171c2108941012a2274338815b1122220c0ed84c7171d025634690170d2a21d2037cfcd1f26164c7ee402d8a42413a00ec33d1e4a01bc01684d5097e0cf41a588e90672007448288d312163ffc41587c7142e03bc2938094803b00b426a83390176149c00e40bb8702238a00ec02d09aa01bc3f084bf003a141c8278338812b00b403784bf067a0d2c00e8507067201b403585ab02a501be01684d5067a0d2c48888fb067202ec29d8a46805b0cf41a588e9005a216c038806d229e007405d89a6805b0cf41a5806b00da056c00e80bb005a23d429d83930a2e25d2016c33d069618d4077806b00da056c0ed88e9003a0ce4016896f00de262450b87c70fce35b428b899680df0cf41a588e9005a25bc47d863501de01ac036815b03b60074283833900e2453c29085450fce1f1c242845f04b22734115889e805b0cf41a5863501de01ac036815b03b623a400e8507067201c4016914f0a4215143f4882d1ffe35f446f402d8fc2076c038806f00da01ac7e68f931cea3c8c128904d0646127c471402b88c20c5a00ec94111d20072014c10d1abe1a0c247401d80d601bc19e8029003a0e5c1cc8903073a216c2109316803b0cf41a5802d00de01ac00e802b012a1b8405e89030af218b411340bd817a053a04ac02d0ef22052014c33d069605241ce8947049224c405d853b00de01ac1568251005210844814029817602f4014919b05f20a0c0bf8421067a0e2c0368f27082e0252156c06f1ec603240388f8f00da3c4c48b8f950842105c4c484591f2e3e342e98c42849302ec03780290a760c4c0bf868309fe25d47ca82491ef9053e15682f88293053c19e806b0696052472f414f873a25344a380bb00d600a40a1814f062a05fc341853b09fe25d473b494d873a216c035833d069639d242dd32112c905261ce80bb0a76076c19e806d00d605241a581528293076c1ce89310292419442d898910b625342ed8984929b01ac2108e7892630cf4036806b27110e761ce88f5867a01bc03683450b6223d244fc06f1f250e761ce8931067a00b41a58845113d24c619c833d00de01ac26a834b262e24c426389050702237a498c93111f50e7619e80bd0db618b417c834b073920161b284ee87270cf440283931fb124c61c08930928f0cf41a5889c92830d2c19e489d867a01b403581ed113924f631386e091b317a4214433d91b20d0419e49378d2a1e8a493c0a10c5a0ada488c4df09aa2622053c0a700ed243e85685b8916f22dc310897891eb01c403684d5267123a626d81070c692366822833d867a0de47cf489f80da01ac26a815a913b03fc0a9485b80e201b40358e57093e39c235dc5130d75210e35086c0902b01bc0358e6e9017186495846318c2e18c432d480580de01ac741433d92ae0cf440284d51279201619e84bf06721a642938fb312be201442d904e867b0ce405d806f00da202c49e853b0a4e3ecc4af84c5200e3cd431c88d9067a253a405c07100da380c863852120d6202c7db433d860a0cf2405c80b2396253a405c07100de438c8f685c70b3915b62a685c90ad9201619c85270b4624dc08688050a12381c4a048058d1e201482785210a4e24f42668e02900b131482f893c8fc31a4c34a88e28f4b0d8c1b28a0e84d31a0433b867d0d06) (q (ReplayFast.packedGroup 6 0x37241348d3d07fe015402d81ac805300b434a801f191200a48e1839e8053136c014439f954625bc6a740fd81fe0d2c8b881ed1b920c1c184822516ca1b6c1cf402d81fa124408c802c8923172c07ec0fd103e1a1c64489f109221444371882b0d2a25bc35a4c1387023062550c9d31b0226f2266cc4b1541124658285d31a3503f61f08c13043a089400f847b01fa03842e38491099a35b425f8c891a9d03f6283862901f912461f084911b1a156407b4c898b8e470c64482211155339657785d919c913be233852d09dd36ae35391869b4f2abc6cdc37915a1365665f85d915c935ee3e983791b1d207e8e1881e9a7b007c2e38da6903f366c070802d0bb6175457f8b0b122e2abc2638d94805b366c6c786950e1a00b46a7470d8742207c26385d9197d0e8669e8d14805b363c34a8d9b01c2171c30a8b83150a245c68a870d098e1a9c1ff84d5074200b48eb470d9b1e2a1468a89171706366c070801f0b8e40046728fff105620cc3e3872d142e03bc6bd870d0696372418a821f1b4f09a41fe87e0950b176430c8b1693e32a142e785db13e135f62388d7c9b3f2f8c2638bc29b3b4e145404d9b9b3635dc8e185d51121366e6bb85cf1b2f365c287851314e9365e659851114a5365634a93b89b272f742888a1c950b27d42e98a849ad703846b58ab29b1f03845f585d9156524b62ed85d5125a245a6bec4d5096535ee68a90d9150135de6bb8a570a2232da6bbc50f0a2629e26b6c6930d2a2f326b5c5d317e134f62ec8b04993f03845e185d51779279e8f489e68057154c0154997898e131464f43a184d219fc1d085c104324dc418c8313132e0ad24fec9fd06ce0d8459e4a0f9a7a283a6b4cc7b0a1e316a4c4d205131106860d08d658a4a4652249ca7d06d62e0207ec0fd0925351e6a38a0906ca2cf26a3c36b06c628ca4efcd4713ca0d9c4ef4bdf97be28241b38a4497bf0da41b58b4e977f2f7c2638bbe901f203c18a4bc186c6300218dcbe10a1e2f02092c12504b10426189831b02121f826a4c06d0fc20c52528c5a317f9285650a836706c22c7250acb9506c62c7a3ffc7ff1776144450a442f885e4844642494fa4ee0e820dac6a703692246528894f19610f666a4889115bd03f607e83d89ac7143c6a7451d9916186c5a740298a3a04349958029091e11be2378578904318b4410413781ee04da6aecd5d06c20d9c5a04d5d96a60d8c6044d5b965a0d8c5d24d5198fe2f8c1b78c3c9a93144c28789ec9a8f0dac1b48a928fff144c8ac417d904605f43ff4d3f86ca0d8c4ef4d3d86c20d9c59d440184d210043f04d3981b64cda698c3d7278d315662a85d3198932264c285d30b9e2e3a073c0e7066d26166448984980b30142ed85d31919071628881c49913185c30f8b8898ab2b8c2e78ae49897174c5c5496f9896207c2e7896f1601207e40f8b049897176c2e98d1b098e3312602cc0515ad304e00f85c70afe07d4523c559148d30162e78ad2954730142ed85d3198a143c68d40e181c20f7407085c7154622aa602cba10b9e2eae580850f15c52e86582850f15c92e3e7fc8aa09547171c07093c70ab22a8a4c2cd310c362e2a3f6d0010bb619e63f689848b7f03dc24943d98b8e0f6400f857b0cfe19e433985be82d738dc0b54b65803e171c3bc88150af504061f08100910f0f8426d88869547007c5514b57981a13146084b158812014480a4007800e319c2618c5895b747dc52748878b8e0f6400f857b0cfe156c4434ad58af215641944aa3843a101a523c55b01ed283e5a68363180527f65a7836318090f466b083d11b950ebe1d780f692df131c57142bb857625bc1b2836b1661009601c8025044d279e9168cf2939b04b419949cb8d52271e182833f06b24dac19a49c3860a46924d3c3691455197e32f884c932f05149d64989a59a32c24c2cadb098a2b7a24ac3671671123628d83e7091e0f4424643e78a3611b423d80f707ce12524bfc53b03aa140a4bac52716cd25be1b482ba92bf142c2878c2a8b7f16fc249495786c6312a070d35101c115a606e818481c3255c07085d90baa2c14577856915ca046608381188ad315a407046bb86ea2b122b4c4c50d2614442ec85d50d0e1ad435d882b0ad2139c562495781c217642ea915d13e9168e29385a2928f03bc6ac423b847601e41cd49418d520cd21e8c3d101ed01e635482d300f103868ae80e0838b149c34381c48ce3208c13941c59b2225d437140e1928203844a386711706257c1ac8219003e079c2e586a90b8e1d744b781c5197e0ff42af84c71b7e16ea338c0e11262251c62283650a22255c3b980ef229235ec25f8671197d251e49885110bb6251c55f836521be4d445764979823e00ea4bac65524950b6e28d83db05b525be290852504de483468048b78a4e131480340e181c225043ae895f12de471c18288b692df173c6418375225922de36386a90aba00cc342846b116d03864b780e1128225d42ed877301de2a6c5708abf06c6187c6bd497594a232fc2638d7f0ee620ac41980ef0f8e1cb4242878108be1e7c68040e192de2504363801f060a0d640f387730b9624c410c86a90aba038441f88b692df257c2ed896b95a225961ba8abe92bf31144abc375190d22de4ab85db157e2bb445b8af492af311467288b71a01253e528851314e525361828d590682) (ReplayFast.packedGroup 6 0x26e04d8c5a8b5f153c7058c132199152663d8c7108c62c421cfc5e3073d1476418870124cd125655884c700c301841b0849488df0e0459d444d8c524a6c184c68106120c1c3bc858080b7016c954850b19e50b1e6c092171a9a0b1c936400786f2001a1f4ccf30a1a29ca1f3c2212026409c18983d307c61f82085c5ed246a0f9c9be40c78702289a04dc24918c100ae1f280c708da11bc854400787d200ac34a80290d0e1acc41588310e3a1134003809b18da291c110862b15961dc46cd409b8e521a5435988310e3a20ac3e3809b1a7e1f1c394809b0ed2042c19d91c317bd026e80982210a3a3614340830901351476077810301ea204c3a8444d87d200ac34a80290f0e36349178d6b05761e8a1f4c02b0d2a00a434386b3105620c41f48c6918da291c316824887d300a434a8119000e1ca41f486b310661cb441587c717d24ee42268c7b0e1a06642a4444d8e521a549dc80290d6620a441586870c961fda1f4c6b3105220ac3438a3d1486192c51d43178c8615e41f4411d841e16ba087c6cf00521ac4419872d10621c040c48ce5089a196c3308d51264618dc06682e5116222cc6ae402b941e00a434a92a1000e1ac44158687005631646338461238631f42a9831680c32f045a5402b941e00a434a92a1000e1ac4419872d10561a1c8e1806101fe4bac121810f0c3614745a3802b1661018650791c300521a5495080070d6220cc39688310e3a1b3c07f8061021e27f42018d50821f273c0ed932281370c1c3bc810e80c32ac4110811d0ea2026c03f83e300c11d46315893b102a1d446308ac90bc60cec62e4a0fa542283c0148695000e1ac4415868718b2319c63d84610a9e0c5e18b8c00941f00a434a92a1000e283c6258c5b18d2090c2309211162302845884c4b80521ac4415909f0c3232241218b451b2a3542507c029000e1ac4414882b0d0e1b446258a0f1562192c5fe8363168d312e36786b11056427c62580a118b631a42308b109b370cec6354b179616187458b4d958c36403a6b6caad1ada27826c6c221018d35be3f083129acf26b46a9886a9abb143c991904f037e42da43ad19710e935465678ac915262adc1b1824299cb31846ae8d5093cb249c8b582508bff1ac441587f11ace0f04866820f0a9e186484f85ff16a50ade15a91e5056d20966b48ce4880708ac201410b8d0e27945678825152503ee08580fb102935b628890848b5f16bc4934d6b8c36185c5a94d638dda19326a8c02916a6354430d82429a9f2d146308c5d04f62fea69fc7a32772186c5a94d3197f6099c5a24ce58052283c3d14c898c32312e95d854f2452304e10783c10bfd2fa60148687105220ac6308c7f0a1e192c6434a1186d20d845084adb86d20d9c4fc4a47968e28f463388258c364eda063c0c70bda291c873456d8b3e2b6a168c0c3104907ce34181f280f30b4403c41058d3204122a0c6970a8107e630b81f887d3190c1f441b58bc606d2245c61d0ad9104e2f3841287630ec424546f78a2e1bda321c5591a6108f6042823c82971a1c0a5446d88da190a5b2c5090a852c4628791de82c302140b042438a1e090a56dc51b24ad17e630b85f8904b012c41245418bae1502138c47104e10b260668ebe802b0b2400a4a4b8c3a4d5a0fcc5d303f109ae809826a8ff31fe408447258e4a187430b8be88bff09442ff92ac94632b6c26384c514951e6651883650f3128c6514836313fd282e505836b06c628d2505cb3f06ca282a4d3d131134e28c2558cab1168a0d8c5fd4ab186ce0d845994aa394260dac58f464b8a9e192a542cb9506ca284a520ca4106ca3002518d13117f9192e230864b101527c64f88b5106c6301a4f8c36706c22cfa4b7cc13178524c65f1850f178524b665a851114a9245e28687a28fa714242888a688b072ef42878bdc805b486401644cd93f2144459241f3860e03dc0f987e080d7303c2848c1080b74aa4658402da32232d2014c05b005a00a42e3834b00d503f61278fb0805300b402d80290b0613341b580fd13e1160e8e1805a8abf34fc4f1836b152100b602d80290abe18ac00f85c7273a0884602858306d20f8c01689f08abf016c01491c3180a0d9c266c4cd0b9e176c54e405b80b6363c2af805b8d5e2c4c0708917125a24c402d8917125a176401486af0fa60d8456249318bb200a46ce8365158924b648b802901c231141b08365190e016c54049178bb6175401480e1122e016c6cd49178bb617544988365157d221e539836b16f1207e40f8a3106d62cea40fc36306ca281a0d6c1ad14620da4601470d98d2204c62d46df8b9628dc1b18a0c8b970d941b58b40835b0d841b28a428053038401485cf0bb606b455891c3035a00a42afc5db0baa038455743a18c661be20d6c119035a00a449681ad005217541d089170bb617542878afe8923157c1fe83cf08ee4e421d0c1ad0d2a00a42ed85d527722c2a0d6d1c303590e7e0da926f23f106b60d6888709b6041c36f8db6835b00a42ed85cf035a1a541cf41ad8c2e470c588402da65e04743bc826a805300a46c78029238635aa014c029005a1a542e386af07422c4c0d686cd17062a1495080a1197e1c347ff88291ade1e2c22f866d08c2339426a83ff04b212cc0888521064a401c11492be835b1a5495083a10e1a358c6ca405b81fe171c1a5917103da)))) (q (q (ReplayFast.packedGroup 6 0x10ec1c14b1795560e0455d4b11839618a458883dd06963732588cbe9000d1f5e9dd81b1000d094e13b825282a305443eb480b90162c5a56dc849142a2b6c69f84c7162134fe4248a1515b6131c5ad4d31a77615e408a4cf38bae2a3263dc629230907de88c81f682a3054464a815118f533b607a81030075339630f8cdd85ca0a7266dc61f0a791c6638c90cc994730fc60d84c11851324658c85d71a6d32269608d0e98ff2b9c66085d71999291e8428a470f4531ee1728b5498db08ac6174c67958e314c2eb8c469897178c9ce43d190b20f42609cc3d06ca29e252ecc1f06ca2972603c61f0c3a2a6a1cec21312a50cee445839d06752ff61209147273d2fee8fe8cc097d30f7408a438f99b632d215ec62304820af41c746798cf22c1c57884c115cd2f461738a90978323cc91787a294cb29ec52c84c114c91d4611787508a7b0b9429e47d38b8e180c01443e98fa60fa25dfc2e50085290e54585111a410d861b08a4906ca302a50aca1514852ec687f861922d92e7e6658513151505e628f8823086e4b8c0bc853a9733328c6578e4119712e1e95a867a8ae71a242b94a0f941e34b25abcced198e130468e436186d20d8451c4245817a091401d4b4ba0b227225a3c66512a52cee693861f17012c862768fef08c6326a588c61f197d2b6e30e8a150c42131c5af4aa3954618743108b4095472cec30f8c44950b2d5c26184c7183d291e3488695177d290e68a861f16f128f661e850f183128ee600850f17f525de9558cf90a1632da479c8f30c3e188464348f396a618745a64529a6ca14a4803476191e625da0b3c4e30a1a059c1bc83810ec121264248b930c3a2e1a513c51f0f992856310861d16f90bee98f82fa90074bdc4014a118aba1d7c70a8590941f311c1338b8693fb332c31e8cc681cb27d428780e493eb467c8d145ff8d0617fa4e6c563048b0914485425784ae0e045cc8bfc8ae315342b843b5876a0e0a266c4cd195e143452c49bfa5da0dd41bc8b968e1b189441c870d0a5d123e26e848f0dba1b023e6c6c70f99253e3f08245129d254e344903e929f1a0448587e092771bdc28b8f410075192e70d864a84f309e42f9492d939a0e6a485c439107122c629d84fe9093187c3108d2e9087314c1c08bf8904b042410c821f1a911e96389880e855f1e941578a38901f1b1c2ae9197121600ea079c0d101e5202e30c861716191e5e4fa868715f6165456242bda6e20af487e45af8fc216ba3bdc6eb1085162e28d84508b0f161c2c4858b1fa5161e7c785871f311d46892858e8be719442f9470d85ae09e2325d0230b1f17cc2c780910179081e30f820689df0d349e48504851b3dcc760828d1f050d761b284ee854b0a9492a403f86ba4332001c041007e000a31bc67f0cea253a0bad2af02e917fe34083be8b5f03dc18a452d8c6644a2266c5130a1629c20baccdd0a5a05d224acbeb0702311223fcfd31f32162c7f1437f98a2088e1c08bf682b327b42868af28137249c12882cf06fd001e04d800725f62ed204dc09b0446141c003802900561ffc07f81ad10921134107893102b21dec41686b70bfe1aca0acc47f0a1e2ebc5928159173911fe5908ba902b22e5a236cb210a1e2c9214dca1b0a1a2f4204dc2230da2001c014809b053604642c1847f000e046438680290d5e2c845cb879704260b8c0a7429b8052001c111809b0536160c236850f164a3654556446d96423654554429b8052001c35b882b0446026c36686d10536364c2668d951ad90a6e083846d0eaa1fc481881f31abe083c8668bb1155e2c9c14d8b9e813704643ff85830d1e026a111c007005212540158223142a18dc8e18bbf0d221e8c30d85ae8c6f001c0148495044628549269084892b046431b80070052192c3b284948e1b2ebc2638ba88c9718dc00380290e4a4212321c1df264518de0038029142a046431b8baf06c22e7231bc6370bda2c44333809b17620d845cf463797520d845cb45ff8d22470c5df45ed94222a122d7c9bf1649152656d8aa2892b484c5de4483925a143c2898a76805717b4083802a885f187c6484353811e022c812400786f2001a135c0290a61001e003826a8647131c991426b8702301a121c0ff0359043e75983230905031e047808b0569001e1bc8006813718642d74007800e203404d810f1ad60aec34a80290f464bac28980c6821f026c135851f01fe21242268d6b000e083c406869500523544359882b0eaa10bc0878243169630041a98c7e821f001c406809b0a3e03fc424826b089a083c01486951ad63544359882b0eaa10bc24a810f00c110be5a28c61156234c4255426b813610bc003880d0d2a00a41358d51258a12b2135c42f1049026e04d8223835a040c07a83dd04d506b6110862d063206b43409132835b0884809831904061a04111411d92a6203a04dc029000e18b4406809b023a20343948549190e185c0d645498d2a1abc3598831023a2034394862d0dda19342a484630602131c1248c7e8a93092463b409b80521a54359809b10610c0634386b1060220aa0d6c6950d6620ac34381ad0dc50c062a783011015047628f80ff10920474110844c823b1a54357905f050604742ff86170b5e358c2a445af8d6620ac84f87f10b5d17fe63f8c87098e17fa08ec6b310621c0441587f118b631848a9811d2199) (ReplayFast.packedGroup 6 0x2da092c689175a2edc5ca8a130c3a165208ec6af00361a3c35988310e3a001c37687cd0a0e049408e801b000e1abc37687cd0a0e049404a868f0ace0de45e04125803615246d7411d8ed2277c2758bde816f2e945cd861d0d1e245a00dc567003617542ec8db11b1d013e2ae86250aca10ec37b875f01c609dc01d80b70181006e3ae823f023a4604418862d04920a0c092918110561fc4866868f1c16013c84f8d810c3220cc39686891aee1b8c2738c1312522b1460c8c27098e08441e184e10a52006c1804125847e04748c088310c5a09245118381146d006e232801b25660b1a08ec1f305820a148c0882b023a1d7467b852f0fb61f1c347836d0f3e0f4208ec75d230220c438e882b0f8e120c29783d106960e043478c4f158618742758edd189204746128527142e06644d5411d898e11c409284d5023a12cc7aa8521031e26aa1e8c3d106ca305a297cc3b0f0a347a142c567050a0d945d1436d9a1630c465585130f090b0611f81f314421d748c0883113e620a48028a7715121a3c9b0861d10d2219c14188330e5a1c04415838b0d12120c52a86e3098e0e041b686610cb64c8c16082eb037a47521e8c68909061f44664428597c21c942888530847f07cc3448567170608fc14283d10a5e147628e91808a5f46044158b7d09ce2d021e8c28503e60c32142c23f0ace07cc5c1918110561fc43478689276e0f442a790cd242a0a1458243d1a30220ac2b381f3170608fc1b58f9d0d124edc47d8cf70f0e32d2186cb3f07022caa142c68f050908fe0f9823e850b18cc142423f8d1e0c3411f83d1070228821e8c68f070248544f0430d946a27ec90a89e283e7460441587f107a21b3c186878107a214bc1b286cf03e61ab431291811052401441587db101a309c3cc939b11e218bc2338463274e4dc49d4875d18191e661b286d10d9e4604419872d0f3218bc9d393712752307429384c50a8520363c083d10a5e0d9436781f30d5a18948c08829200a20c438e882b0fb6309c406939b11e218e4231875d1b3920365cd8abb09d630ba3c0c3d10a5e0d948c088310e3a20342ae8780901b0f4429783650d9e07cc35686d10c4a4604418871d10561f6c3c08c2b187a1e643178d3b274e10ac9b893a923d629723ccc9a923011e0655e8c3d162a13ac61c452f87a21b3c8c0882b0fe20c343c083d10d9e07cc3568625230220a480288310e3a20ac3ed852f0f324e6c478862f08ce34ec9d3842b26e2361c9d4835714551e6650c8381145914be3128799273618bc297842b143e361c31c8357146d1e665378a1913d613ac535478194360e0451746ada30220ac3f8843b0a2e3d0437b85650fc21ab433f854b274646642b746ad81c628cc13b88228acb027c1ef896c83e70f4431291811052401441587db036222dc2b2836b06ca2ce40f9855d166e1d746e241f3a3020f4445b81b10aca0dac1b28b390d9e20a480288310e3a20ac3ed87f10d5a0c340f946ad96462dd454b84eb16e115963678625230220a4802882b0fb61fc44f685650aba1ab44788dc50cd2119c406856f13d2084c50046ada30220c43808a6f14064a3c4f545658d9e20a4802882b0fb61f1c3f888f9273618bc88981f30a961a042b2856f041e0c6407780f70f021e620f9d39b0c5e444c31286c70d5e23c46e2845f101a07cc35649ed940a0d8c51748b787a21b3c8c0882b0fe227b41b5836516720c34519824b08e218bc45b8b3493db10ec8c0882b0fe227b41868a33049611c431788b714c628044d189e893db28144f68a791aba268c3178008861b152c340830d0add371647884630f31357650289ed229a29d247cca0313d6453453548f1a736357447843d187a2371414d838127790a6e14d851111f13716366918110621c0438e843b0a2a0f646bb87ff09d6365c9d080088a2b10ec235880d0a2a4d8c6dfc1d50a750f46298861d07a204dc6cf8381184f460441587db0f8e1d745e1c68f186628dc60c879f8a4a1e7a09bc5310c3a460441587db0f8e1a3c6d78bd914462f8c09b852517861e7e4d5926903161e021e8c5310c3a0f446cf82db0a6218741c0918110661cb460c84c70f3e28cc12584710c5e22dc6134d9f870230f21e8d18110661cb45f18dbf0aca1e7c25f83d11b3d36fe519824b08e218bc45b8bcc8f3f19fc3cf415982b214449184dbb9b7614242868a789b7733e42888a6e9b6f36dc284850d140936de5b6851114052df65be8511141936c61c08ac491f3142450c41378a364604414900510561f6c5ec88f914462f8c9cd862f22261edc09b8bcd1c822e926d7d1811056486c298861d165936263c0856103163622519c24b1b3218bc9784a1f943e0e045194d9d94a60d9460a4d9b81c214c239cc7390d6d216e2ae885a89d718e42754d93a6e24e9a6b6d181106234f6380923c962b286c1b28b9c92171d7457244eb8b9a13aa3e0c3051a7902de01080b68b5b188c3e044d98ac6242a209c41309b108ce3418232850b186c142441f8d8e16b2038c61d00e105f620f8b14816f02dc0be4171837205c22fdd09f0bf52d1e5a387a295372a6c2ea92dc95372a6c2ed8b8488df11bc5934d5f8d922164235885a97a30ba45e8412982520cda6aec62f1f1103ee33f80fb21c135460fc8d468be7049c0ab4237846e17ca6a6c26321f935262f1926a9a7f)) (q (ReplayFast.packedGroup 6 0x13dc5c682670c923eaa27bc2210c9217a45898fe2854b459c3b9833f054a0d62233c773067e0d6471b82a5854a24b2177c46715fe0bbc4f78511161a2bb4293898109ed0d461a884b089ef0e8437c9283161618bc58486c70c4e1edc69d8abf0702211c5574467961a2bfc57684bf098a2c3c233928312ca2c2427b8ad088cf2bfc57684c115c2151c3ae8ad085df2bfc57682ef098a15b458742ef961a2bfc57685270ada0bbc1d086f925062c2c3178b09001210ac21d8af508ce375a177cb0f15da2bfc427882d05dd151e427882d15da2bfc2a389ef0ada0bbc587454790a61cb4293851103be151a2b6caff15da16942b68b0c8b4b147c9ac896a8adb149c050862d161615b41d08ae1109a214c23084c10a1e1f1c39691d885b3169416c8e2894271b343678527038a245a504c68b137d205640a93c69403125c4f9c4e10a69227e424920a8f4b36e40ba448f820e27cc24744018c3e4a4202fd1430c06017c311821d08021e922f9c34f113d135e26b85f28d7f1a8435f45e184422c422bdc6210bae4a421d8c3050d5215542f0834305fe20ec70986bf043a08946e986db107e15ec1d8928893f7176c66d49f78c2e00a494549f38d06419a47fcb7505c62bea001c00300ed23ee5188a6491e301a40448453221905f60be88ec91c7321c54081df1a291ea616380068de339cc73b84e91cb516f66848bdb04562bf2245c4c523dd0e0e30e8b86827f2f142878be480872fe44788be500860f042458383144a2fb421d862511fe04fc5f9875f0a2a2f1428787a925d20302021c48b0706289421d92ad165e010c5d3448b8876071a1c1cbf917da2f941c1818911e21ea447186f10782122c5f9855d0b79238e30e868907061c6c36b8365174d1bc69b18d9903aa148421d862511fe0b2c5f680c10ebe1bc45f947a988d611c45e28bcf0a4e13044c086f88b5b238c3be444d8f5216b470a43838a222f920e3c557238618a41c1415588c21a5c287852709821be432f84a3109a213c42987c70eb61cb450b84a10a8a01340aa83ed038d010e55a836317f2187c17288f1089a010c5f685d7045a4a440a78bf310322fdc2ae875501c6098c2554043956a2fe417291c317e6010c47d8bf6889b23fc10789ed089a2fb24f6c213156923c631786330c722fdc3c48bf2846f20ac41487db200a23c20b5ce37046e05aa4f1c6170a39278624c8f689243435485e849f08b2248487a49df845628220cac19502e5277603180691ce1273e7c784591f2926ae01389dc934b41dc02e821d084e0ca235fc5e10d7d1c0e4d28703199e12124d2c891193632c464b8916932f089407a8815132e192c09687ea932f2084199497995b20dd4563493d82a610742bd4937813e0ada213c5590251054e21381528f37179c84641298d561e6c094803a925318ac2ad821b0b01245e26292028237098c08d40e781ce1a1247dc5570b61107e238841e91f3145c21d93c0916f154c6b9441f8aae107a44ec62f01ca21a62ab824a906f187c2e88639106d219e2f3820490b7187c41bce47252120860fd816a885f35ac2178b50901b2e3c30f8617153d1fd632484491f851f3634489530cf619a42a687c9198e2d5c242479f93ee0d9456343d187a22c4a3ccccf313ed17e6691850f199915f6665850f1a411426583850f15cd0fc61f88adf0a162bca1f8c509258503ae1f880eb0bf1137626f9070864f0c9c5ac851314090ebe26e857d0dba1b542358dcb1ac2417418583af27450f7e2a58df0813b0f7c04e896c826f189409b8439077d1e0634c920a8ed318f490546e18c66482a356c6890c3a1712338c1ed256d197e32f86f88bdb18e472845c58d3a18e42e2441f8876107a2e2c5272415162e26e90708147028c2c545bd9b32092c071936303aa00722d8c6251a7d16be34489a48b2b10ac41c4023887625b4386802301450c9e287832684b3049c12c8837047216c21c7d25d071d15864b6864501c514be312843b070619fc9b18dbf1b3114a63238df089d70f3c1b644b38d8e216a232c219055216ba228c4d904ea0302208c6c90ce10f56354879b262a0cdc11c897887a3049c0b9825887871b1c49e40f78d9211ac37b830b01ee2272154c51b09b20f5421c82a908a1094613b8250876b0b1c00386250d8e006c35788e6873b0944493827505f90e3e62b850918b10db6312851f267a4ab421c88248603265c1c742c780360b062b381f2850b10e41e78563252908fe2e284110b7908466248363171107ce07f834b03da329495b89cf0fe9063e8f0907e826f0ff41da41319bbe1832092c68f13390476310839c816f05a42b0401b8d5e159c00d80b70baa35ea05bc01b000e04742ae86af0c4a1b1c8c0882b10521f6c80281250dda02dc37088210a0e04dc0c781310fee2904271836517fe118c478418fa30220ac3ed87c7031d059e6c993a8816f049400d8567057602dc1c08aa302ce14c205bc01b016e04968c08829200a006c003811d0aba092c519862f08e2095c37c8760823b047400d80070d8e1abc376902f0a0e2084326868f0d6620ac3ed87c7026e0494098818f926e18746cf83811785049608e801b0d5e1bb432680070d8e40bc2838125026f006c00385ed026d049600d868f0d6620c438e8aa713060e042758c08816f1a3c359882b024a006c2f684e306ea) (q (ReplayFast.packedGroup 6 0x3dca009c03d000a04bc11a84bf0852003c7608e671f1a06240d48f63052a004c7ca4059825e036c02c919b0b560c3c48183fb076e19e4352812a801f00f47cb801f000a04bc11a84bf0852399c7c68f91074e0b4431f80c30e0a1dbc848873d0506159c2b58f7300ba04b48928f631f060634144800f1e8a3e147cc81d3016502d615c80c0807b3e442068f8f08a608d47c68005025e399c02283a7025a3d8c2d08705217a1cf43098807086228047ca40059f2208d47c68f13000a108420684251f263e3c733849d008a04f48de8ec10f6a1ee42d3870f0b7216843c88f451ec613840e6803c800b3c4c7c880b5000a3e4a05ac2351f1a051c2058e671f1e114c05a813d237a1e4c76087b5120624242d3813f233502d62058f8f08a6051c7338f9700ca022411a8f8d092e127c7ca80b50312045c0a1d0f31ec5045e022801f00ca03240dd89af24421c1402b874b057203041b881d502de3d1205ac40b1f1e114c11a8f8d028e399c0228f97074e02241c78705217a1cf49bd85850b0e050c7b182c91f0a478c2f58432800b3c4c25f8005092e126c24e8f951f1e103c879815a800b3c4c7c882351f1a09142078f8f237a1ec43da91210b4e16e47a280050312068c0d38f631d82012c8784005881e3e3c8de87b50b4e16e47a281411ec606ec4ad8117063a00148de87b50dea1ec437782351f1a0e9c3c883cb09c2006c0c084cb03aa02d2122c4bf1e2608d47c68e67008a09141c7870521aa16e47a2884b02b50e3e733807b0c7e240c484919b1d81091611a8f8d008a06241688ec10352069c7b18f45121e168211ac4170836101411a8244827f069c09f42459cce3e3c7c98f13093a091211ac441080a3e3c20d8e67082e3e4c7c8823503a6112c760813d092e0c6e24c853b1f2908d67c88107083204b47b184051f1e106c73384171f263d1411a844b1d8204f40c68497093223ec7ca8205100508d620c8f97003e04b47b18f45037210147c78f9108a6106c73380c9082e3e4c0c482351f2a075c06082b921662f5a11ac499046a3dc2160c73d0861091622584411d8204f47c84235a19646f20bcc44b1d8104fe2dc8f44827b4ec431f41098df63d12075c6e71f31039609e8f12819f1dbc024828305123dcc2d98f82816b14fc7ca409d894e3c4a035c6890c3a1b6202dc54f01d500b602d838100b600b41ec405b871e016c1ba838f0e5200b6016806a80f310ec226402da38600b403c8381016901e6016852d005a027407086cd174235b45d5402d805a01ae0f98078805b039451e850700f200b436480e5113a237404e806b1a36174c1c0893121f614849708b1103ce2b5410e81790af101ae01680e5113a18a40678283013a1b342878c55198a1f3c1c08ca112621aac20f918100d620ac13385530bf50396016889d013a268c067409d846a039404e833f070204fa04ec507005a03947a085f90a1208d4067828300f2091423291c3092216a4084814f045e15f404e81fc848b141c7a08509019e0a0c03c85d10c7208b420085a910321fe484f89cd04f615f2072c0790a0e00b436480e4846b00b436480790a0e160c072c8c50c5207ca05acabd0a1e2ae2035ccc90a1e347a02dcb970a1e2e72016c50707e203941ac802d00d602d41638b1100b501ae1a688c50cfa0c4a016c0cf0c4a18a4016897700b601ac0a7c2e50426053a072c3f1019e083c07286250c5200b44bb805b00d60b940a7c5d7029d03961f8850701ca171c11a80b50bb625da11ac6eb069a247c28240e5841e0fc406780790d9a1b4411a805b2386091405a91810d1e20ac3aa89770a7a12ac3178d4d01c9091637585e70f8508d61608078819f0c6c03c8339019e0e3c1c0846c83fb09140fe823486df1b34933431b86de0c6c1c78c9886df0dbc241838f0769120e03c82431ad20e3c24145a99982143c68b45839836143c61f448386f2160a18dc31b06df4c941c7846d06de033a1c7d15d00f10c6e1c7848300f2141c7a085a9048624c4296858306361ca65d4850f175d14b6554850f15590c6e03c85071e8216a436682e90bae1ca4296831a8e5302841ce896d041e0f0495345a981424b5c36486a5065e0c141a182190f76209421b92ac8a5b01e4366854f0a5a15862b7820f13c9120e1c083d986f228ea1c7c3d9071d04c609889270b5221e21ecc37500d7257c03540cf9666143c59c409585ba0d5203cc0790ffe0e049e24079812a365c6bb86cd00f2033c193c0e11ad9025604a8079019e03846bb8a670d9a470c4488359041e1a3c70690110782152c2a78561090502561ec872900f2033c0708d7714ce1b3417486ed2516025424140799aee0f6439b908d0e520ba43a888910bae0d0c1938fb500f20bf239bc3d90ea222446bb85e5064f299c36485070f9a0c9c19587368f9b08b46cb47518a0e299c3648629118a1cda2d2c4df20e915b60de81c31e79151e8e6908088cf119c62644f788d623e2233c46506ea323a232cc4d08ca0e045f94465a2ba3134543836508ce18942a38d290d120d640f384f71a3a11945c69125044e1d4431082350c5e1b6468481690dd111962338359041e1dcc0778a870c4a13dc0f3833f0a8e34a4626836513a2119469a8b130c3a4d443e6454788ce27443128773067e265c1ac44f78a223472233c44906b20cfc2338d33189a) (ReplayFast.packedGroup 6 0x1477f840f08463e3c14b8f928093169c38580a9000a3bfc00e8f8d009a01da00ec1db000a107420d801d1e8a012427085f4809310147c7841b003a3d1402480031f22106c73380c900c6002c22a81bf213501260e9808d0169007673380c9000a3bfc031801d00063e440058455037e022427480750c161d0402b83770e9e0ae40f0838b05be0bf47c2401d800a3bfc0cb81788017000c7c8800b08a63e3c00e8047880a3e3200ec07300063e447c980051dfe007473380410b421c1c3778481074e0f2200ec0031f22002c229804880270014831400b80263e640de80731f263e540018f910112001477f800b1cce010406485a101a21c1c38582c522421bcc00e804703aa3b047a2818b051e02c2005c0131f3201cc7ca81db000a03140058097058a033c00e400b80e63e4c0028eff00ca002c0348f131f1e10247c68481013903167ca807303b6001406280cd1d823e14045860d019f075c0ab409780e6025c7c94099a2f23e3204bc1bd00063e44044910d0f56106c04b8f8c808f06f40028eff032e350402c81e105063e141c5882e802706f40018f910112001477f82cd01323e340678ec1008e031400980d180c6423c2d040cf813202c62258f8c813b000c7c883a7000a3bfc02683c90f4e1eb439e80d7086203c42708189031647047a2409980063e4404480731f2606f4166803d1cce10947cb80970f4e42f44b18048812f000c7c883a7000a3bfc240804d079100f603180c9211e00f2039cf95082e000c7c8840b1f1e114c0348089000a3bfc7c684230842399c7cb80c92442007c38281bd0e960ae406081d503ae3d14789818b022d014e4bf85348007111c76080031ec6001477f819708823e34026807300a6003c733404b8c0e0c7a001c09700e60534025809308823e340398e670186000c2528f9501ca169c38592208007399c24b84411f1a01cc0028eff1f1e000c38290bd21aa201c05889cf26320272025c00500e6110477f804b1e8a06440a68e671f1a0134007404b810601cc0028eff02723c4c06890391f2a072410a82b901323e3c4e7849f0096378a04cc40b00e701cc04bc4471d8101ce04b8f6302123e540a080971ec604247ca80051dfe065c7c9807303ae0264395813e81331d4c04c4097885603cc0678f951cce3e4c04b81419c1e3d1204bc0c3000a3bfc0c8828f012d03ce20780971f2604d47898f8f074a001477f8481008e12740a08807016203ca0a0c481008e116a084c0051dfe011c7c980c5037e065c29f8800819f399c06180ce8097030c02540cf819e3e42075c0051dfe073c0e981091ec5033e73380051dfe01046f78447088611147608077001e1c1c0c48197032244847b18f4503de21147c280cf01d503960028eff092e12a49da8f12816700149d58efe80a710ac220844701663e3476087150e2e448404180c521ca1bcc0728f45081e014a072c0051dfe12fc06981e302e23fc42dc80e480a7001477f805303aa13e429b8497094e4d1c78940539f1e01a40028eff1f2a273c0df805323aa4c6415c8f1303a6217a09fc0051dfe062c0698f930fca025a059c0051dfe111c6e18ec08133001477f873f075a02647c28635066102660dc8058812f11047c6407383b6001425f815680b303344c740538932127c0728f92809705347334049881e3e3a01ec0450b41004e20d8e66801f18fc06187f2800b03fc0028447000a08d47c68ec1001e399c0a38425081e04bc7c98f971f1e3c4c24e81411ec603140098f730ad60e94760804b07961e9c3d590bd0e2a36941fa80991f3216146a2828c8027003c733810702823d8c2078f8f028e3e4c0978f13093a10947cb8053000a024411a8def002600f43f6804919e2175c2e88ce723862d5a024c4b1206e1b0c33993c70092016466c81df14c101662e685d111c5012663585cd18d100f64f4867915d640dc0ef8aca80270a4c86393c707a22c4c48e863710e9003e76082351f1a004c2e3840d1f1e0e94007803d00ba083c31f87072242030c11a8f8d0096041c0168ded0ede025c848828306d6159c31091251f060a2412d87590cf500f60618f730ede084c848400f80263b0431f87072242003c11a8f8d081a3e3c1d2863f0e0a42f42108f930c2601747ca863f0e0e448438280c300c608d47c6804b01060014083802d1bda1dbc04b909105060dac2b38621045e089c6ff81f11e8a18440c6816520c22af2009c0f51f2e3b040398005012208d400989031212017401e8e1b088a20547c1876f0506089c17c82ff04024c7c9438029141d00f603989031f2e00146f785d90b9a175c2da876f05060be417f92870732119411d884280273e5c7608005046a004c02e803d0ace1dbc1419125044e3e0c10082891f0a0be40248445263e00a2024cf970122481c17c82ff088a183498f92871f3232443198b1a807b18fc38386ef01863e34025809121220f341d183a50af23e3c57f840b1f2613042638aed05262c3a009cec10c7e1c1c890800f9ee61dbc0248283051a3e149038634800b001400781331f25003e11a8f8d000a04bc7338045007a003c76080130b420e3c0d48f628027001411a8f8d1f220e9c382873d0026075c0e98f9505023d12009c7070dde003c760803d1f2e007c0838005025e08d425f84291f1a399c0228f91074e37bc0098059222a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee260868b0f5d01de34e83ef1b8d01d6231823680e708ac001401d8c3a01dc03f8989003a2f2430e81f3143a284c5ee401d803a187430b86cd01c201cc6718947051501ce039807f0c3a262407086b710561f1c30b86cd00f601cc30e898900ea025c4be808c812f1a3c366904e811b14844f38d9908ee253203ac0e10c3a262400e86cd128e0bb200ec0770d5e18743668c9b193e01d400e407f80e618744c98d590396457407a8103043203bc070861d0d9a262449d870280ef187418e899303e601cc30b861d0d9a262417785db273201dc41587c700f6284c1c08c2080f726241a586af003a344c4d08cd721120a2c1e080ef1b920c5410c821f0d061a0409b87fc80ef18743668a5f14e601d6293891680e7187430f86af0d1e2a6c6038b831182230c30a9181105240140398a0700ea0d2c5bc8adb26c2284c5b384d51fb617a42c2855d07fe3f341fb910700ee3ec432b82e105d6401c295910c80ef4c7c17c40758c3e18745a68375154501ce8ae81f3164e0de45a64069a55a10e41b6831104a201b2032c463021d015641d821920ee0c14352895101ea015426f84b10d824d4444c929f0db604bc09183530f7614ec0328e370669019683b883b043e04b410c8305066a2f1c71492f90572163c4fa8e7b1f963f4c7f08f5b1eda3f74064896680ab1b54118814720e900be00e8055005d011e17485d70c3a4d043b3905904b500be5dd8047263600bc00e834d00af2ff400140498bce13ba023c01d06a200ba00ec01d196232e402283b4803b32e400e85e116b10116023804518b1011e0238c1106ca293c1829170808f32dc00e8b591972011c30e85e11961011e0708048803b00b465b861f003a30441b18047003a015602284dd18b1007602a8cb7003a015c65c85db15bd015e56f8cb7008a31642e883511965007665b861f005a007433d804518b22eec02b86870d1232e46588351057a179c98d8df8803b2b7c0228c59177632dc141882d0eae4e6465c8351069a32cc98d8bfd243a179c00e405780ae32e40168055196e187c1354057808a316402a8057211a171c1a38cb5196e00b43198287196212bc56f86491c4e216a02bcbbb196a32dc0228c59005a18cc1a8834d15be32cc324931b17fa17446fe885a80ab0d8c6084049805a14c2023cd9b197101161ba8c10805f31641bc8bba803f32cc65b861d0c72172400f8cb9135225ea00fc01f041e0d641a68bbb17fa4c6c001401f8dd632cc03889c9068e4c6c5dd401da50a0d34024400f8c4220ac41888350fe21d543b5873b11c20a8c13091af008a066c0074019a4922dec30f8d1e800b22ac0028231134a0064001831d000a125c046808f0102022c048801f1dbe39e47d48fd71eb2030c1618127003a3c9c7f181c101aa1d0a00ed3bb017200640da86528033001400c858507fe277400e808d011e022c048801f1dbe39e47d48fd71fa23d64061937b08a6441c0e1815c803b00642aa88ab03f60e7c0028231065100664558005228e38a405c823113490016431800516220074047808b003218ac15a4019803e022c0478e4b0032234200ec005003a00bc1f183d3028a080a017c005003a05140fa401d800a0074472857e803b218c0028b11008e06d4233801d22861024324802e808f001403f841b0afe35242ad84270481001602881b510c6015402383d3000a15e2023c051036a218c023805100ab08840db82910fae1632023c00500aa2052002c3dd000901061a58012805f4d3423f4005800a0154009c037005e00d43fe400589aa103c002400b999a174457340058c0611d402881b510c60514090906f097219dc6c2864906960bfc003846702a2112442a87f48007004c02380051dfe007473380410026002c7b18def081a000c383863f00f60e3c7608903089e06aa001c0051dfe01247c98481003a399c0018f91074e01047e740498816004a00ec40f002700740058f630026000c7c88f8f0756001477f81351cce04e40208f93027a3b04055844b0dde026200ec00b1ec6004c0e78f8f092e007418d8f92803b002c7b1813900273e3c0058f631e26004c00e849d029a3e4a00ecf8f00063e441d584531e2600741fc80490e62491421985eb22c23e3c0018f910756114c789801d07f201243989245086618f47cc404981663c4a00ec0051dfe1ed42d393aa80273c4c7c780031f22001477f8e670082007400991bc803b3c4c7c78497093e3e54005814280271ed43dc85a70e1e029c98c400b801606fc0018f91000a3bfc00e8f8d009a012400984230816399c7c780c900ee44dc478401380063e4400e8f8d0016001477f8f9300ae3d1403284e10bea004a032c0031f22022400e8f8d001611540df80491f2600f473380051dfe120429f80690faa0194264406980063e4400e8f8d001611541d382c080af034c0c584e90fca43b430540498016015c0248e6700cb103c2118f8f09323e4a024c05701520ae40028eff003a3e3402680031f22002c22a804900ee1c140348f8f188612644908f931e26108415f80651f2e3e1400f860d0b0d01a60028eff081610347c98f972686007c78980c100cb000c7c881d3269e03aa02bc0a900ae399c0028eff003a3e3402680031f22002c22a80770e0a1c2c85e86f5100e3e3c2058f930a7e37a202bc0031f2200747c683a70016) (ReplayFast.packedGroup 6 0xf5424641558a220d9408286890a4e1a6430e920b0c66008c078815500f6332a0aac51106ca008c082861d0d12149c34c8375241618cc0aa835101cd055603d8c5e820b039c011805306ca03c428885270d321e1c082810b06ea0d44642410b8a22149c34c86170c66482c3458351136504166968bb102961b82073c375020a042c1b280f108ce167c07341058216008c02983650a22149c34c8105197605c4692410586ca144429386990d121874905807b13e9039e085836501e2119c011805302aa21341c083a102f205f469240238216014c073802306ea04141c0817902fa320c26e8be6820b125c297402386ea039c2f286a10c4a1c4c2ae8189020a013c07185f1004610142e0410581ce1794350855d06ca144429384970a6a06040b48e411c0a1f743f187d90c5e1d6c39a8df10bbe16ec13182d507d60d7c0828663097e1b6435e86570caa1bac17e8fbe83031794102838106a22eb20bec3650a221a2430e835d00f632a20bcc1790d1218741ae8c730b162f520bccc830b162f9a0aac10b00a60d9428887db02b6390467e40e782160d9407884670aba1b1c02985110312149c34c849702aa14d41c0837501ce1a2430e806b06ba1f6463c807b0eba2e62073c1891a0626dc5f681690d520d147ab81850dfe039a0b2c36501e214443ed815b1c82340a0aac6250e261e2428a804f0c5e052c44f410b80a60d9407885110312161431c92830d5a21343ed8e4102aa042c0b28cc105b6340a0b2c165194e05be083864082cb14542d8867309be41544d9410ba506213428883650d5a18e40aa87db1c82427c029858501e2062429384970c92042c30b827b214217147268d430a6a145c37b8f4104da38e41f6864f0f7e1eac1e38e2f07b633045ad894d06562822085ccbd19fe167c696405386ca14442b391c302161e0c2f384130c9222bc33f816f02ca18e40aa805310ce4a1c93e40538c72145c29384970c2e428402985c482cb145c2f388af0a9619fc8e187830c920d9428885270d32125c0b286f9109a05e430b88090dc6014e21580531c9905e61ba92871915059627091c30f0619243198375234e1e6c1c0816482df042c209878323860d9428885270d3205bc0bc8169070238141ba8633234e1e6c5f741799a0a32a40b8c6170c661f2a0b7c4970a6a470c08587830c92104c2b383650a22149c31c92831c9a213480286d90fb6185c72081551955042e8e183dd0ace0d94078849708ce18e4941884d10a21f6c3808e4102aa05bc324852f0c062e642e38afd09b6042c2008b7682df470c1b280f108ce4a0c42687db1c8205c41c0816e82e3470c1b280f108ce4a0c42687db1c8218e42888527092e0dd40b8853518f20d147f04171a386119c31c8869111a332c6318617068a389c2e2416f97b622345e2416597aa21a45f740f18a22149c078891682ab0e040aa415d86ce18843aa84692681056e34487d082af1134588414d81c21aca0a3c221065d051630b85eb0052147206bc2e9027d01561a1805481ab318430e8ac90bae189c363802d0d5e14c4376901b0fed028e0518db11565028e0518b1b09ba035a051c0d70146034c41587c7028a2bbc582877301de285c48540a3828a2bbc55980d5028e0b1c58680a902022c14262868f01461ac20a3cae5160a05142d18aee828b2c14450814515ae0d2c3ae935115ca0b1c5868b11043a122411287fd0ab20fec1e983bf0fa610ac828843715f505161bc93511565050e314830880b306f402c41418d92151a09fc5eb13ed04f60be877082730d2426b41378d26122a09ac859075d04862ea9102822f18b415440e586ce0392087c50b1079042680987d681eb142c0c940f38c4e34fa078c4c5038903ae2ec8d9481cb187c14f40d78d762b5a06ac37915ad028e2f08b11043a0894450882b0c520f9406180a3087210dc7fb879681a703848c040b58d4202d2032c7c70fb60192067c813005d02ee359882b10621d54380876301761bf2062d3a10f11030e1f2851b08f616fa009c61f0dc9003e48c8abd001e30040678c3f002630dc16385d90ee60cfc1ac81e7230203bc107882b0fe2464c3ae802f005a0a2c12c8c1e8027004c0678c3f01c24604416882b01862ce40628687001e30048ae875d145e00bc01684d10b963e72009c0cf187e2c4410e822501862ce40078c01157a24640698c390bc60d2c00987790c0630f49e58c3a81a7033c61f8abd173a2c4410e800f18021614115824101a30d2c00140cf801e30041a88c39069a2af426e8b9d01932ff403940c38bc2088461f85e71155003e46b8abd0716030c61f80e1230220ac41a87550e76003c61b8b110bc2083c59c806105c646bc0628531054600b40cd8101145d031630f8c3c801f45745178369157a030c61f80e1230220ac3f881cb041e433461d86c706820c1448c800f167241dc2d580ef020e158c946802f005a0a2c60f400f90560b8c007921a81870d0c061832f041e12c461b83430d4a30f41828b4b1871030e55e8343187a0ba41c5891907ce029c2f383b105fe30e42e88fb4816b0d3c24740b38c72173c91f40b186ea325203fc07f165d02ae2a7857281530f843e940a78bce218a04ed31f05f9026604c845508ba3f9a04ccfe508ae3fa204bc61b0a6102362ac858080ff27b45f6405b8c66016a021c04317b5)) (q (ReplayFast.packedGroup 6 0x20c02e81ab0dce3b9a02ec09b0142017409885f702ee0bf443c4177817e0b4c0c3818e826302840d5813080bb06ac04d80a1010636a402e86a30d4a1a843c7936d09ca05dc0c285f5036d017604d8da900ba05dc6f2911b03021b1c38441778356028404280831d6a1b9c75c405d813636a40508081239a1edc28f911300ba01b40d9405da2261edc0508081039a05dc887803b00ba0e720dbc1a901061b9c772849f1d4906ae0d581d503a223a20d5c09b0a71068e041808706923b1a098c083010e3b443738ecc81370284098809b0112020c043843b12da45741ce8ec926e2386c20d8aa71d863b541268e548263146404081b3047a279421b81a281370204364813125ae10fc0d584fb086e209435c809b03fe24120d5c08901063ba40d58633032506ae492837512a906a649f83751219068e1888824833725240cbc375001d064e4ac819186ea24aa0c5c18b128606361ba891283171f6404280891b0d06167628eef0b263b8a0c0d1cd031d05060448083010e1b2425d80a11ae205046bc417d9f7a09fc183831882e31e3c0428083010e3aa411e85f11a8a3a9c75c85930b123abc2068eb682cb24040aec37911a905068f0814080e7458c25d404f81ce24cc0448085009e01cc07389990eba25c46a587dd0f920e0447e877326a203bc50b898a80e726c41a6835109ba2ff4447878f00e623aa027c04f01cf137c00f404f914a013c4368089010e1d744b8802d13b61a2c0ae89d701ce17f438f86d702ca270412188cf06c624ca0b2d1f10bae016c467415d809e21b421d81c703e5013e4d880810112021c0c48511114a057446789db02ca27042eb817113ae10ec027878f0bd216c431c8fad0c0a3faa0b8c165138202240438dad06ca24ca0b2c9db114a02241f3822118960cfc3c78be911fa0cec4eb415d82ba187c4ed415d86d614440428083010e1d744b8868b0da61cbc399819f11be0a820a2c0810106028412180e10d5e079c3b9833f01f23b7c6ba82730bd103ae29a81a11fbd024631486c711cd00961da88a7004901862ec85d5014500960128061050602441b38363001e2944558409181220ed2012c2c706b21dcc10780ef01c2018401680250c421a3c0698531202220ac1b186690f8e2a14242915d145101861418567076a01841828359067e4dac83c4061804a0ed40488367028a0d8c18280e10c422adc109910b0a96170c31080e1004a02441b3814506c62adc109910b0a9603ac35b828300c227c45588bff0c4a01d20a2d15d0ed90246070802d0c4214c2012c18900361884012836b01c2083c0488530804b062400d80e106d618841418567168e0514016875d0049051600d80e106d618845a38091914600b2012c36b0c42006c0708b471b1600948c08511005a188441588350fe21cec2b7854b028a0574917809118f905760ae91ae828b00b40ac8b010123487c6af408f811e024405c900a823b15342e6811c81cf2ec4121923680e34dc48a582b0803f0d340a2832d041e039c375801f00e21b142f3877b20e22ff471e816500e62bb20b2c145065a083c07386eb003e01c436285e70ef641c45fe81650eba05f40b8807315c105f60398afe828b0cb410780e70dd6007c03886c50bce059436086751c7a41c45e48bdd02e241f45de401f8302059437586c50b8e1b0400f832d0eba0514107802d030a1d740b8817d19910616196820f028a028c00f80e70dd61b142e390711a3e2f8c20189c52199007e196801f028b1d740a286eb0d8a179c68a414583021bac3628e3d0bce32fc1378144803f1d740c0816520e20614073854d0d12159c10786eb0d8226340c086c50b8e1a3433b877b20e20c540518be3003e003c1158461060616bc3378a150c5e444c2d5418582e225ba0c0c0e70dd61dec71e9071179a2ff403980a282fb0c8494e41798dc6261a073c17d02f21bac36086770cea1dec83e802f198a254452980e7182905f60bc86eb0ef638f43ae8c9c82f31bac3bd8e3d20e205e45e58381184505e60b2877b02e2346c375877b0d8a05942f381711a221874375877b0d8a171c0b2832d041e1b040b884610d1638f40bc90cd1a3214bc15681a119ea29d4402800e82f311f4016868b0e360c8436b4171942e1f1c3f3850f0982149c6d0854482cb1bac360867722e505562608fd8828b130428786eb069a1b0433b831501de248a09acc2106ea31a207bc13501ee1abc01483010cf205143d489890bc20e349e587bc828b45740e580d31462083c415836b0fe20e3486685e1131103de07b8029028a178409a83010eca26220a2c13501ee00a41808097071904d6083875d1ab2001a085d15d000d0416655850d14a903de08280f7005a12fc6ea40f781ee00a487d8cf70c6636ea07bc0f7020b4a8401640f799ee05140ba40b58baa119a009c3630025014e93a8a9880470d9428885270d32014c0738023016a03dc30b863302161a2490540f7826a008e07b802300a60d940788bb102ca21341d08d2d020a343205ac0b501cd04d607b80e70046014c2888527026a187467f8e4107021f6c39283750fce32148d68542826b0d441ba8c8518ea0416344835c81ef039c011836501e214440c485270d32145c37b8f41020a1a2430e920b07020dd4319815501ee0d4409a8bb481ef11ac3648bf7192603dc1a2830b0042) (q (ReplayFast.packedGroup 6 0x39414c82e30145017e3aa80130106021c45a836705320b8c442405d80ba1d540098083010e017c07288110145017e0098375115901763aa80130106021c46180e51379013e1ba891a8097013c00880130716001c02580f90025013e00880130716001c02789b901a620ac3aa805d0bc2231a027c01100260e2c00380ad0322004a01ac6170dc5004e04d805f006a004c008804f1379026e00880350d1e1acc039c3dd0fa5017e0098011006a01cc0a68ecb0d6a1acc2e7878f002200a42e382c70102224c02f80a91112130c44240738d1e0042027c0d3058d00d6009882b0fe21d1c3ed909f009e026c0428089154200d44ca8d87135900d600889bd058e0d640f3808100e600d410c81fc80e700444de82c70ee603bc1ac81e7010202140418227104601cc36786cd033e0514435409b92560044415809b0fb61e343aa80850112020c04385e106b2083c465836306be0a8433686cd0c3613cc4e980791329026e00885e10f1a24ac04d83811151026e042808706c60d7c18188f6809f004c04d8011058e02bc00885e11056427c04480870bfa0044163882b0eaa03a44dc88c70c3e0044588889b041e013a074c011058e03a44618b1110561f6c042808900f222ec6c388be81d320ac3aa8083010e187c079820f01d103ce00882c7162202be47783811235026e009882b0fe2026c30e80af00e701cc00880e101020214044808303ce0cfc18283590ee608641078d570ade1e3c2a586a90d0a037c7a98edb034e08ca039c6c7028201ca06fc6a901be0eec01d40af8ace0214041808703ce0cfc1ac8773224a3b1c7a48ef7034e422a04dc82b213e1f6c3aa80110102021404480af067e17841ac820f01e602b446386c7134a055c45c84f5013622ea079c083010e187c074c04f05420d8c43d40af8eaa020c04383591126083c67280ad13721b1c3b980ef06b20c1419f81e70102230c10c80af0b2e04ec2b18128815f1f1c4cf8a170eba25a2027c083010e3372009c0110106021c4ac80af009e22cc30f887f05ca034c4158755053a083c1098012809f004405780e112b2013c42e890106ca17844a5868f0c3a23344a440ad80220224043916901a5013e4808011015e03844ac8081010a022404383050bc2252c34780d30c3a20ac3c687db009e0d7c36880ad041e086410f8d8b20221e3c2a586690d5213cc41f8942815b25640448087002202bc069882b213e17f41ce8954809f256405780110bc2252c069882b0fe21874070866b0ac1012e0698d551b010056588801080272c444a54011809e004405780ad009e012c00888b306d60054042808312921444009819d033e076c0778139127e240401189588027004402780150be624e43458721015a2524288804b116624040098958802302b40258369002221c445f8d5303be1c843d0908311950046074801106f221da074c2e3002a0d3c025804f05fe02240418ed3088e3eba008c04b002a004402780850d4a03a417382ff06860c147a78bc7066d03a6074820f065e0052074c0ad06d20044041808701460b8c14c877f0e42359a052c8570a1a244a025c0a5015a013c025836506d22402025c5110096005402780850112020c07489431b0e1f8c397819f01de4a2405740e9809e012c6a9818b0e89012e00a801100e6013c040804b014a03cc42e851112b2145c21d890106ca008c49f86a308e209c47f98d9911f2133c0748521006a008449c8685101e1a2c2ab878f129618e434b861d241503ce0c880a5015a354c1ba872f0a220da4025812b1236155c8e180f282571a248bb404b8096013c0c9404b814a02b404480870a22012c6a987490e3e17f407cc3751249012e02780150112021c480895506ca36b41c0804b028e252a056c011009e215c1ba885c814b065c0278948802b24cc027837512c10046008801522ba23f200ac04f00220de44b04011809e02941a180a50022021404480831db600547a940a5814a02ba008c011015e0044052c37502c9004605280111c1e1a9425d8081010a020c94480f906860c141978ead077a15e432240a58022383c0428087015a0294057c9010702236a056c0111c1e0dd40ae8085010e02961a48f488137022404385fd0876231a02ec083010e274c0728954802b069c9444011802200540d3805d2512012a00ac01500ba068c025405d86f247ca025c8db06ea235200ac011002a020c8af85f10096017413e8181017e05ec27d88d30d461a94350812b26da1e3c04d81850dce3b94752849f04ad026e00a81a702f9017602e86090c020054025844701063bbc00a85f103260bec76b86591dda020c2ef840d030a1e3a02ec6e7088e004402e86a3010600540cd86090096026c75d81cd2236092c2fa84b68137012c041853f09a63baa02ec015088e182402585f10496177c2fa936d036d004600a805d0096005402e85f1010a004413f8039041621942ef878f26da026c0cd85270351026e7b08f470b263d72008c05d002a17c400882cf05ed00462f5809b088e004405780ad010a020c7538eb91d6e3aac3fd8589049e1c4204dc015088e17940b8405d888e17da00ac08900ba020c050809b047a17d475181ab1dce021c76492ad02623ba416b8651002a06a4202849f1dc100562c2808901063a8c05280af092e005476185b7082e12d2098c0a10112) (ReplayFast.packedGroup 6 0x2bda08acc77169631ca06cc01b068612c2015c01b0056036426e8c7106ea30b206ccaf517a6036404d8cfc81b30d44967401b803600ac68180d90c3a343a06cc01b246633ec06c8c7900921d74657811500f6335208ac01b186a006c9a8838117b5036600d8375186902b69678bd2812b02b406c402b8056363401583e7069e025400d8d0e812b00ac110801b0092312c45583dd0b8e179c08a84cd195e119c2248d0d0d1600d430b88b71032098c04a865c8057006c024813316ee2bf4687802b099a32bc34588372386119a099c0490bce104c0538783238649440168535026604ec3458add1952325c2e88e48827704ec06a8ae9106e2d8a09dc6e3109a04ec67a83a11a0904ee2e28af3106e2db2099c02d195a334c6858d0702ea1a2c34c876882270de456640c386f2482200dc01b0092030c089925104d5044e061801b0092044c619813307022f62099cc3316ea18946cd86211a020dd4588821d0aae470c63b882104f20cfc3b982551259044e312808f0d8e04cc061801b0d1e012476e861d0c3e2cdc5b78b110aae470c5b8838123962c8c19481128267030c00d804901462a5c30f8d9b162d030e0ac801b02660fa406191c3015236ea061c3e916220874112801b139a4eec061802c8267006c0128db680371784099801b17a60e0461641338bc21a1c069882b026630b453483e909ce0dd40758c708267229c099819702760dd4516413b81a620cc396837503be0c8c6074133809204cc6cd802d0eba48ba099c61d01d631da059d1c31a0d02a6928812f05ca4f2c0598d04810b31dc1bc8bd880930694054836515762ffc0248c3509ba02141a88c6d173501260548365009230b40d28bff02ae04ec00d8359026630c431380bc8153055c0d280490da21b3c43089eb147e29a40b58a710d1e006c2ec80d3060a1dcc1ac81e7105603bc10782190fe240446c590cd0a9629ac536880f0d521b1c52d8685051602a4526416b93d613740428351143208ac5354049834a055c2f0822102d60d9451f804914e105ae5ff80491869055e09d8a0306ca2cda09dc36306d628b2068ca9704560342099c0d310561fc42f58029041e433461685e1166d025e2f5802906c6025a097cb7316e207e454b40eb86b208840b58ef906b2088426e8219067e1dcc0f38305004200ec075867311060ecc1dc8337025e04cc46c40eb86b208640f3802100760e8c0b5822109ba0cfc3b980eb0b0a10445d882a5114e4d4409d801d02ea14d47118fa701be17bc7ea413b89ba2ec407088a726a200740ba90fa81d70d6410c81e7004200ec0b582210dee13741ac820f067e079c1828bb10c922c4c2f480d31fc63894415813b0fe214d40758fdf0f4a055a0b5c615017b023c1ac8219067e1dcc0f38177017a05ac199892d01b6192a05ecd39017905de363877303ce0d642ae86a901be270c2c8812d1c361faa0b8c31d0036264a043c22b010d0596344868b161e00ac57340b58b9202d20aec98917f5055e31e86391a55053613a931f030d012e292804a829314945b241478bb602ea098c1470c3e04c20a3cb410c2e2cfa021c04317ed006600c84c716b905162e388ae82831494007413983ee3c0a06ac0d518d60dd461140d581ce33643ae80d519c2119c3438c9d005a131c2f08b691afe20b461183630cf6187c67540d588ce035464e84c7076a034c41587f101c20d643b9820f01de1ce48668cd10a5e33a206ac8a7076902be4df805518c6034c41880e1015e318431685e118b6092406a8c5e80ab02bc02a89be815f050409c8c5b168a02bc62e89bf18c22b2417f92970bae0d0c2f28fb4828331845a2861f137e318c06980e110621c0494b8660827302bc8e18c5c815f318431c814118b626fc09c8c63028e16146308b45028a317c6a7909f103202bc5644145937e04e463186a50282316c2c286230aae05ac0a24139937e034c418870118c2038409c8b4508022b2209cc139028331844df814118c605340a489c8829b26fc3528229028b0d0c8df41418c3a0c9a09cc5e118b501660de82bf00b21bcc08b41318c36313a01ec305014a02a2008c0110079047600885dc822f00441bb41078d8e0c14112821d0aee4eec09d4071a28e01c207cd2a308cd03ce0728d6f04321ff2074c47307f646aa072c21f1c3d010621c81c68043008402040d991fe31da057c5d1080102b69499281169102a606c847a814b086411c82770419026e1158089869e015a043c34b00ad02161a6835100ad020e6888aff04562f72040c4dd18ae0dd46074065951a18cc545405f817e38a4199405d86d60472027c2e50b5a216a025c0651b21005630d82f080270ca458840118022005441580d3009621dc1bc80128097004c1bc88f7002200544158db4802b00543a38011010201742f0804f00be21ec2ec80830432087c23d8107041e013c3f8804b0022020408b83b5215212cc1e085710f1d020e008891501060c6418283b48107012c0098085010603bc086885709ee0da4052819e80bb021c02e404f809e004a043c7550026004404180871622083c02f88ad261221ea02fc37500250056009801506ea241a00ac0150fb602140448d4b00be0634009405f80260e2c00886af1ac500563ed804b010a022402e8015041e017c6a5809b00f222ea04dc20f0eaa004c041808706ce)))) (q (q (ReplayFast.packedGroup 6 0x2a5400d84c71afe20cc3968829200a20c438085e110e6470c1ee8149153a1f4c00a8017014618c454f401f8d1e1784588802d0c520f743e987a32302028c40680790c3e155c00f801480a700940c480530abe0d942f08abe80a7006c016802500a62afc55c85e1098e4524548861f0145014e051802500a602b48e18ae0815b006c0168025098e02b444a80f122920dd45768c0710162b44142834b01e502b68e18052812b0bcc00a4053803600b4012805316122b8c04a868f098e081a029c01b004a1a442e788cd0c3e014c57085e11529014e34885cf0d6620ac3ed802500a6301c405838101522aba029c189003617841ee880d059602dc00a401b804a014c0568da700a602b42f080bb00362a4a05dc68f01462c4410780070c46187c1ee87d311da460405d88311a7a2b4a056c0530042030c58885e1043a04243bc80a30fa62a6430f875d005a02b429840c3804a2bfa029c0530ee603bc3ae80d310561f1c9a88aeb005a033a029c02515fe2c4410785e101c2028c54c868f004a2bfc5678053017604fc58140b3844a2c42056c363001d0276313809d0561029e3638dd909650186419872d014d00961da80e101a620ac3f880250396083c8668d5901de08641a080e522ba018408c86af26a201cc07b882b0f8e00547598105015901ce32680730dd902b660b8a550f0a3322030c025076a0184054c62d011e2534889837d09b1018601283b500c2087c0f24061804a0ed4182862d011e1aa42ae86c70d0a02944078061060a1aa42ae86c70d0a0294023811906b21dcc19f903b09b211440f58e1b0735018636380250c5a1abc47383b5060a023c354855d0d0a029402385350682101c4238d5908a21d7c2b481952619011e2b2883e806319cc2d8402580c20b1c069882b0fe2038401280a921990096056802500c20b1c069882b0fe2038418e85670d5e0d640f3833f041e4dac11391251b72000c018820102723ea42f486a90eba02cc317804727520e347d240b381a620c43808120815b009403082c70ee603bc070915d141a1d745af851326a20a2c5b540a9841e0d6204dc4fd0029018601280a906ea018404d856711e6012429840a980c2159c5a08aa316622f4409240a7898e190a050d351002a1494963409b876a457415d40958bc22a72049c09519ce311c0498a831a2e008c6974095812a0e046234097863a03242334095a6a22fb2049c1f3136d021607180148103229c65f4073804224ea034c21922f9016e7e38fc509d23d4202ac9df13f1012608c802c808f08bc1ad8883047d00ae28b8014803f2a5403a8a9880370de45474017962209946d9401580d2005400b84d3003e011c00d92b918e5006e00d801500d2005c269801f005631c40238acd18ee08b45a485410a4203a42eb894500b631d41ce821900da4a22023c015002e01a4269801f23a500ae00a80a7002f01a400a8535002e3194637852702de0d3c26f815500a9005e07380158056005c55580150225005e00b8049008e00ac00a85db00d22eb434a85e1012a2d2430f899c80d300ac06140498056005404240478056011c1da8016808f00ac0568015802e011c02480150d8e4eec2ab8069162201cc0408abb166e11344d18225043a1dcc31c80df185d020603980470092005c0408b231556268c31c91c317a90206023808100d2470c617408180d22aec00a80470c46005c58885570b0a2084039863900921a3c4fd80d080e730cc034c017008e012400a8073230220ac2ab862327762c4402091c31042006c34381010ff200b419f80690dc60e04591861f17b101a61b18b7101a22c8a00ac04700d2020400b8029230220ac84f804916ea342c13380150165020600b804901022be48e180a88103005c014918110621c04024863301022a5c1b780968103005c014918110621c040248401238604ba034c0470092005c6198c3115764f2c59b40498bc2005a023c1f3003500ae8ae801a802f343c00b8d0307ba00ac68686330036005c681824316ee187c4cd80470a9603ec6578c350d160d8c133802d1ae5011e61a80171a0618a42c0820f0056343400d824316ee470c2338bbf15f900ae00d80171a06090c5bb861f1336155c63d91c3008222bc57e820f08ce171c17286390cba206c3ac825b0b7a30d41ba8c79067e1fe200bcc350056427c00d80171a1a0a9c5bb8c8900b5005e01587f10c3a005c5bb86250d8e006c28f899b1912011c107892701020e7442084ea808f0284312856f0aea152c1e0814d00d1005e31286c700561d5430e899b003623d41b1901b15fa084c172822d09560a8c233826301264a8c32386ed005a07a408680168057322440c861d1336006c02480470c5a016c686865b005609d4034c0690679011e5bb88190c3a011a024c81900910206493851f078620941ca839c80930f0430e844124ce196c1b98d0d0c5e00242334047a49e1982015c62f0c7203e200dc01b069e006c258801b01ce011c00d802b175a2b3404d8c728057006c1a780470056006c0248081022a1a5c31c80d9041e0c4c3418dbd005a47d4802806a822b011c1bc8bd481b3011c015868900920e0c1bc829a8103028c68380c917b1011e015801b009213741a183050d4a0cbc944820f01de03642f98081005a04540238a6f19f2077c8498da319a5011e18280471696) (q (ReplayFast.packedGroup 6 0x46466540098002290c5458365012601ac3ec8d21004633bc05b801508e2004c26a8008802700045218a8b06ca024c3448467016a17b2004c00107fe41bc11140078c520f5c046400180021784004802522ba005c4c940018002004c012800717d60004004802507020de40f98c02800f001c0008013004a11ba003c0070026006c012800124c631041c08be68003002400093bb0aae0074588844d0856147c08c89cd028a01e45139181002a20ac3ed821d0ff201b41cb81af02be352c6c3802e803b000400486af0121005e0f9800880274574004400d819a0162004c009000e000405480010c4a023c08c800901a620a4802882b000e0094343800d1a8e00b43718013002e2cea009c007001a00246a3868701a620ac08c802d0dc60004312808f002a00742ab8012803b009465d8a15003e29f2009c015023200b4069882b0fb6001c00086c71622071c194842b01aa06847f7400d8002189404781190012034c41490051056001c0128687001a16c400b843b0a2e00c433f84fd0a42472c5c28d15150232fc9db8061138e23ca006c0090036003493180a12395003600a81190002009400685571a2a004c540400d802a0004312808f023200243638025003a003421581c71a2a004e00f8cbe801b0054069882b0fb60094357800d008a34540878b11065205d2006c0e1004a007c09b8cbf00263282004c001001200341ee8041004234c200ec01b0eea000400e807514f2498c502401d94ae498c4ff400d80121784003800d003a2ca41bc8b4e803b00242f08007001a2f7c588820f0d1e00741bc8a45180a32348c0861f105604647ce80ae803b001c000801b1766051c5f8400d803600741c0800d24c60de4604400d801217840068b110036007411585d30eea083c418876b04ba032c414878b0e3a1a3c1bc8b53070a0e1c31c91cb0d3e16643358459064a127c5eb401d801a006c00485e1003a498c019c2e3176d007659682e9163d003600485e11622083c00d85d323664c142a4801b0eea20d439d8007001a498c5118bb707222f8a006c549165a015458f83931649002601289930002002400e80330072189c04786af001900e601280150a4a472c24a4033800e00941a5808300ad0076012800717ce001c012838118810026003801b271e046401680070d1e009435780091702124c9b792651a4d0026012801b003a0024593401d800e006c04381708013498c5f540078012470c0128007000215743578625023200740ae8d7f10561f6c019883914221c34104802522fa264a019c02d085610ec00a89e716410076000862500121a9c8e18025000e0ffc159862f0232006c00e8033098e4d4a019c025197e268c5ad401d8002189400486a72386001c1ff82b30c5e35fc4149005004a401c290935305e64e6c00a40098002470c0038025001200cc317801b003a176c8c08829200a4d4c87d939b0a4235f400a40338aba059a00ed1c3004a001c24a4009a386009400384952386009400081190d5e05746bf8033005a20c4380882b0fb6006c2ed801d018a0054590842b0b3a0022019d1c3004a000408c86af02ba35fc41887010036279c13785db003a0312003c30523860094019800701a620a480280010aba006c01c824b0c5e42fc13789a312ea2de201cc119005a000401980070aba1aa4363868508be034c41587db2386009400a80ed13ce13b4215870c8067000400391c30eee157435486c70d0a117c0698829200a20ac3ed8025014a00f4023802d002a279c276842b001218bc85f400780021574363928d1102253400340298aba220405f82750a51001e00086c70aba00cc2e191c30d521a1422f80290d1e03840168007142a1e8a014c0010c4a157400a823701a5001e8e1802522ba221a000c0070eba000200cc39f03f606d2000c0192386000200cc019005a00a400d805300722614523821100be255c5c5405fa7962cf41c08b2880a70064000801b0bc200a48c088310e3a014c18681f900be0e0459640538d1e00b4014805300c60d8c3d1861f07022fd2031d263189d014e8c088310e3a00b430d81f900a6291a02fc4031639014e2018d5a803345740038001067e470c3b980ef1622087405985e101a620ac3e3802d00361a1c02986e3119200645ae8eb3090a005422f86f70a2e24ec09480dd01b6017c45840539416354436f40078002178400380d310561a1c0858119005a0aec371842f06ea04c201cc5e1000304640298001007200b40128029103e14c201ccb830003014c01286af000226ec53f8119197a344c00f80150c9a1bb4006c34b01ca03cc01c8072800300a48c08829200a20c4380868f0506014c012801b014602b418e808126c2494c09f861707420dbc06b852b05d60b84000935114bd00068c088310ed620ac012868709ce0e243ca92010e9a045c03380630002003410b825c8103014c05180ad005200943578a810102007c00a8d63004a2a04288918110561a1c07584e7188902060128081015b009424a802913c5028e014918110621c040128d1522ca499a029d15d03e6001a00fc4c71afe20cc396882b0fb61f1c6c4401b82320094029801b13de2afc012837503e62b4200dc01f00362ae42638d7f10661cb4414900510621c0443e91c307ba052456087d3002a005c05186311585007e2f0801f06c6) (ReplayFast.packedGroup 6 0x6e00b8029001218cc0178031003600ac02280690092030402c803d006a045c01f8521013600540978bc71b5603ec19d805f067e076201fc0170c6600c401390a101f6312c049854f007e2024107869b06b2017a01ac0270166041401a8780805300c4316801b0056011403480170bd6023c0038133012602f40218381001e00f40148105069600840798fd526ee04c2014c07500ce150401480fa806b003c02e80b301c6041444b86f903322642017c0310c5a0114020802f017a012a017c031001201941c0801f06b2083c110809301de00fa00dc045005e0104062801b002e00c403480a313aa14948ce80090e4e1b1c42991b9070203ec00f855d0ee60cfc0f380df006a27cc7ea402f808a01240138047005e017429283652032043a023c0170062009c0238365001e03d4059806113aa0022030c34b011e013614280f2808f009c36c813b0fb205a409f4045867200c200bc017008a02841b28060808b00c400b806106c60ce403c401780da005c013806100f602dc1c09351008d00d60f380a4806302a40668095006201141ba8040806301340578031041e0212018c09501c202bc0138049006a01cc01880fb021a033c0a28092806300c404682e105d600d431380490d16009c371884d0da61cd42ae80850442024c2eb89532082199433583a90aa20f140538591085604cc0b4813a814f02ec131835f02c24d84056408d80921a2c0138031010a088404985d71b9d02161c081cb011901ce34580af006201cc069883701f61574042820f0426024c3118770810b1a2c36c87d90efa0214131846302d2165427940858efa098c042404d809a0da43458049004e244425e87670f3a20643e480cf060a03e4174908303ba0d049a8837501660dec2308487136a03ec35491c3066a024c07282290226097c31d8010806b00240538095019a1a2c01380310c66012407080350dae2064065865d0ba2175c07d91c30125032e38f82dd01a618b406580931896088407d811b06a9032e2eb88bc814f0334004868b0c66025402480e1006a20640138375018249ec01e40a5860a029c052880e818300f407285d10163470c07d4095a2ba033a026c947019d012e1c0801e804f02c40138095008e013406d8027016e005c049861900121b3403687bd0196149c02581330181032e013804d01b603ac05440c18d9a4ab41e0903c8163009c9a88047004e02561c0806080cf025409480c0809b009c054802701ee013408083dd019601845f48603020e0e04023404d804e0184013804d0012186c03c80f70202009c058404d804e02dc00b80670c2a01b402681331b0618bc0a483c1021505260998d830aae164416b8e150b0101de09981c6809b009c3de806d002e02dc23085eb0ace1b3429191c301f61a740a4807709420fb402690890f8a1f64276842b038d013629184610a861f9c3e387db142e13b402684331f420f2a0a4c5230eb61fa45b24067a77618540a340278c2a009c30e8617012600240338147828e001a033c0670c3a024c30b80090c3e02048e181c701f610ac8bd813280eb1484292809480cf01d4033861d0126009c080c069000d01d630f807480cf019c30f810080cf187404986170012155c013822100cd001e11081ad000e33b20a3c5571252086c1294137855604da06ec0dd026d051611081ca815702ac004410f821e13c40b4801a827f003c8ce805c8277142c8e74131824a04c409b40a981520dd4030401589fe005209cc501002904de2818014826710ec00a4131887a0052097c437002904a62998014824b11dc00a412188f2005208bc47100290456364801481eb130407a4069860e01a2089c61d22dd042e260810a811f189c04740f58d9603d203dc50f00f5043634483828217143c32f409d86ae1ba204bcc4b01f5024669d80fa80cf02740d6800704ee33b2004c06700120dd404840018002025a049c00101250426000816480870004021410580024892032c00100c902c600080b080ff000403f400b8002002a080c001265103ee000846681f300044bc40f7800226aa078c0010f3d03be000879881db000463f40e58002319a071c00119450386000836081b7000442440d9800227f206bc001055d034e000815081a3000421a40cf80023262013c001004d033600093068197000491b40c98002337a062c00110dd030e0008972817700044ae40b7800233c205ac001179d02ce0008c28815f000460540ad80023202054c0011929028e0008a7a8143000454640918002324a046c0011771021e0008bc481070004583408180022d8203cc001172501d60008b7e80e700045aa406d8002348a035c00117c9019e0008c5080c700045a140618002314a02fc001174d01760008c1a80b3000449a4055800224ba029c001165d011e0008bf8808b00045244041800228e201ec001158d00e60008af08063000456c402580022ad200fc001144900760008ae68037000452c401780023332004c001002e31440048001003603ac1114009800234dc00d8009070208841ac8bf6803700041bf801d0036272a00ec0010036024c00b875d173e2a2c58c8b9100ba119a00dc0010eba332c3458017173e2c645c88c5106c6470c23388371a6d005e0008b1913b245741a5917103e62fdc3fc809707fa178c1344013845637f2004c0010012))) (q (ReplayFast.packedGroup 5 0x1a5c1828773000e003c06b802d004e1b8c90581791032148436e865d05ba0e6c096884b1b8205cc00a4005800200c419f8009238603ec003800f01ae005c01385c70ba2002c002803900f6020a004c03100020d641078305067e001c00780d7002e00b4049936b021a250407d40018002001c00780d7002e00b401380190126056c09588190e66006c029802500fe053c2bd84ab0bae254c004862f04c60f7a00dc3810001006605880170c72006a007c031000e005c007915d03e645c433881b10032253c07d80d10035006600c85e31155006e0008017005a001c00d85d10702014c04383630d16216a00dc02f000100560648014802702fc29d400f8062147c1a5915d03e645c40f680ff0c521a0496c893c8003005c00780090c660174345802d000e009c00d88190dc6035c00b800f001200b4009800700c600f48f880010125006e0038063002e00f4172802701821972000c03d00620d2c8ae931d00be00640004013800e018c00b802d001e002401e91f101260164319805d0d1600c4059810501c600d423084a3008204441a5802103da03fc0a98316801f01743458017005a001c013803d00c6030400782e50026024c11680fb0aba084c02780d7007a001c031805d0062003c00b82e503e6004e00b80272386071c03b80fb085646743ef89b4800f00c431680070d16052c061801d0442312c0a3835901f6036403886490026021a003c0450052001c018862d004e02f434d86670bd64b4c021806b003e017c03a8804800f005c316801b085600a40158045006201a404780070092009c05e80371ca2205c02380750a4e04141c080b4806f024c07285d7005f0e04012402b8c5e18e40484029803610ac018804500d200a4015803f005e022c025803b006e049409b403b8076080c09080dc80970884049820f005e022c018804500d200fc01481150012005c0138a4b01ca2c4c07785d701da1f041c083650106009403d833f00724af40ec402f805200ac004801b0856005c018804500d20124316802705ea2a9410782210782024c525802f015500fe316821f126d00a60048017008a009c01f820f0442024c01480e501de175c076816906ca020c292807c8053006c21680170c660114024862d00620e2c0138249219a4a7438c88510fde1fc40788029103219741758047013a1ba4020805502c6183c0c18e2a808f003c1b280a2807f006c215803100d218b400b80c7056e027c01f868102861f8404983cf0bfe4a541f583fd01920fcc07d403fa2fa00c2017c5d701e100a61c0814124e5006e00b8049004e00bc01480090c66006c1b286d70e461c7c049888b012d) (q (ReplayFast.packedGroup 4 0x38c40fd8e2905b24a2405c82b92056004c0818ced20664a7c2b6858f077a277409c86f100b6001c004800b001e00447d88f671eaa00340b4811c802300444f0400f80223d92005c3ef013100267cd8135134e0432003c0d51aca43e47ec8cc309823462002c8670001000e5538005000600041f385e709620bfc5fe8902800700040b789bf000a2a9c3b083e70f66179c00384df05fe095c5fe84c1000603f47ed400780021a8435f86db027900160008993154e1d8400285e51306002c12b805704562074003800f0a4214fc07480f3095a166c004400f8a8205b45db4007800217944c18aa700ae08ac40e8bfd09a6001c17f902300de0fec0794007800217944c18aa700ae08ac40e8bfd09a64c5c7d88415000e01bc256804d0c91002e00080050bca2a9c3b0849702de137c4df84c10016451c0078425262d003e00084df22b6408c29d930e801700043b0816f137e130426f80050bca260c5538ca51ef6022427182470456002c7d8902d1ecd0016000829304ae1d84002816f09be26fc2608fda8017077c5ca8023176d001600080050962260a004c22d176d001e1728032800b264c2e68aa6800304640188007002e000419f8009238603ec31c80050d1604247138081104e0b947084005800a005c0008031067e00248e180fb0c72) (ReplayFast.packedGroup 1 0x834f0002039c00084b10002000c18286a5066e001419a831d1c6e049c8ae816f040a048c26f811f02fe00b42d2832f0db61b5436e820f00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37278 : (runProg 6 (evenMask 217) (s37278,get4 s37278 0) p37278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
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
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h63 h64 h76 h84 h90 h93 h94 h100 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4928,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R (R Z5514 u93 93) u112 112),Z1805,Z1805⟩,⟨Z2755,Z6452,Z2755,Z2755⟩⟩,⟨⟨Z194,(R Z4140 u84 84),Z194,Z194⟩,⟨(R Z1075 u93 93),(R Z5044 u120 120),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2151,(R Z5636 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4371 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R (R Z5173 u84 84) u112 112),Z1235,Z1235⟩,⟨Z2345,(R Z5825 u120 120),Z2345,Z2345⟩,⟨Z3335,Z7114,Z3335,Z3335⟩⟩,⟨⟨Z647,Z4603,Z647,Z647⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5298,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2611 u122 122),Z6108,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3534,Z7567,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4962,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5553 u93 93),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u62 Z2790 62),(R Z6548 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4180 u84 84) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1101,(R (R Z5070 u84 84) u120 120),Z1101,Z1101⟩,⟨Z2210,(R Z5758 u120 120),Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4404 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u31 Z1353 31),Z5212,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2401,(R Z5848 u112 112),Z2401,Z2401⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨Z678,(R Z4652 u112 112),Z678,Z678⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5426 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2644,Z6212,Z2644,Z2644⟩,⟨Z3618,(R Z7633 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4984 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5572 u93 93),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2839 63),Z6668,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4229,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u7 Z1139 7),(R (R Z5110 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨(R Z3120 u122 122),(R Z6961 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z583 76),Z4438,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5232 u93 93) u120 120),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2467,Z5942,Z2467,Z2467⟩,⟨Z3446,Z7306,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨Z2663,Z6288,Z2663,Z2663⟩,⟨Z3668,Z7731,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,⟨(R Z996 u28 28),Z5024,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),(R Z5614 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6789,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4332,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1189,(R Z5151 u84 84),Z1189,Z1189⟩,⟨Z2295,Z5802,Z2295,Z2295⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7016,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z602,Z4463,Z602,Z602⟩,⟨(R u62 Z1504 62),Z5275,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2548 121),Z6028,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,Z7396,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R Z4906 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1752 100),(R Z5490 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2694,Z6376,Z2694,Z2694⟩,⟨Z3739,(R Z7767 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4932,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),(R (R Z5518 u93 93) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2764,Z6472,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4155 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5051 u120 120),Z1079,Z1079⟩,⟨Z2162,Z5641,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6886,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4384 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2351 62),Z5830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,Z4614,Z652,Z652⟩,⟨(R u31 Z1574 31),Z5303,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2620,Z6128,Z2620,Z2620⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z4969 u93 93),Z917,Z917⟩,⟨(R u100 Z1868 100),(R Z5557 u93 93),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6568 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4195,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨Z2224,Z5763,Z2224,Z2224⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R (R Z4409 u93 93) u120 120),Z535,Z535⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R u63 Z2409 63),Z5855,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3413,(R Z7256 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z4658 u112 112),Z689,Z689⟩,⟨(R u1 Z1669 1),Z5433,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2648,Z6232,Z2648,Z2648⟩,⟨Z3633,(R Z7650 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z4989,Z973,Z973⟩,⟨(R u102 Z1957 102),(R Z5577 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6701,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4240,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5117 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5783 u120 120),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6976,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4443 u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),Z5239,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5964,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3455,(R Z7333 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z4699 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5475,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2667,Z6304,Z2667,Z2667⟩,⟨Z3710,(R Z7746 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨(R u121 Z2112 121),Z5619,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1200,(R Z5157 u84 84),Z1200,Z1200⟩,⟨Z2310,Z5807,Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7026,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,Z4567,Z609,Z609⟩,⟨(R u62 Z1516 62),Z5280,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2572,Z6040,Z2572,Z2572⟩,⟨Z3510,(R Z7450 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z787,(R Z4912 u84 84),Z787,Z787⟩,⟨(R u102 Z1757 102),Z5495,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6404,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3760,Z7831,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z868,(R Z4952 u93 93),Z868,Z868⟩,⟨(R u100 Z1852 100),(R (R Z5544 u93 93) u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2770,(R Z6493 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4164 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,(R (R Z5059 u84 84) u93 93),Z1084,Z1084⟩,⟨(R Z2186 u122 122),(R Z5647 u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4390 u93 93),Z493,Z493⟩,⟨(R u90 Z1328 90),(R Z5183 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2364 62),(R Z5838 u112 112),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z7201,Z3372,Z3372⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R (R Z1632 u28 28) u64 64),Z5308,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2631,Z6168,Z2631,Z2631⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z4973 u93 93),Z941,Z941⟩,⟨(R Z1893 u38 38),(R Z5562 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2826,Z6628,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4201,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z5097 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2235,(R Z5768 u112 112),Z2235,Z2235⟩,⟨(R Z3092 u64 64),Z6926,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4414 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1387,(R Z5222 u93 93),Z1387,Z1387⟩,⟨(R u63 Z2418 63),(R Z5863 u120 120),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨(R Z702 u94 94),(R Z4667 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6248,Z2655,Z2655⟩,⟨Z3644,(R Z7693 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5015,Z980,Z980⟩,⟨(R u102 Z1975 102),(R Z5582 u93 93),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6712,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2272 76),Z5791,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3193 62),Z6981,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4451,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z5243,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2516 57),Z5980,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3470,(R Z7354 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1740 100),(R Z5481 u112 112),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2673,Z6328,Z2673,Z2673⟩,⟨Z3719,(R Z7752 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z5034,Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4348,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1206,(R Z5163 u84 84),Z1206,Z1206⟩,⟨(R Z2319 u61 61),(R Z5814 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,Z7038,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4583,Z621,Z621⟩,⟨(R u31 Z1555 31),Z5287,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2584,Z6056,Z2584,Z2584⟩,⟨Z3521,Z7490,Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨(R Z1787 u36 36),(R Z5500 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2729,Z6424,Z2729,Z2729⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),Z4958,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5548 u93 93) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u62 Z2777 62),Z6520,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4172 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1097,(R (R Z5066 u84 84) u112 112),Z1097,Z1097⟩,⟨Z2194,(R Z5754 u112 112),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6895,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4396 u93 93) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5188 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),(R Z5843 u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7240,Z3378,Z3378⟩⟩,⟨⟨Z664,Z4643,Z664,Z664⟩,⟨Z1652,(R Z5422 u93 93),Z1652,Z1652⟩,⟨Z2638,Z6184,Z2638,Z2638⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z4977 u93 93),Z958,Z958⟩,⟨(R u102 Z1903 102),(R (R Z5567 u93 93) u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 Z2830 63),Z6649,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4219,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5105 u84 84) u93 93),Z1129,Z1129⟩,⟨Z2239,(R Z5772 u112 112),Z2239,Z2239⟩,⟨Z3104,Z6931,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z579 76),Z4431,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,(R (R Z5228 u93 93) u112 112),Z1391,Z1391⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z5874,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3430,Z7289,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4679,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5441,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6268,Z2659,Z2659⟩,⟨Z3651,Z7716,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨(R u7 Z1995 7),(R Z5610 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z6758,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z405 1),Z4318,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2282 100),(R Z5797 u112 112),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3198 126),Z6990,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4459 u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1458 31),(R Z5270 u112 112),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u121 Z2541 121),Z6004,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3491,(R Z7360 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z754 u95 95),Z4716,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1746,(R Z5485 u120 120),Z1746,Z1746⟩,⟨Z2681,Z6352,Z2681,Z2681⟩,⟨Z3733,(R Z7763 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4132 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1070 u93 93),(R (R Z5039 u112 112) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R Z6846 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4360 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5168 u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2336,(R (R Z5820 u112 112) u120 120),Z2336,Z2336⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩,⟨⟨Z629,Z4598,Z629,Z629⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5292 u112 112),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2599,Z6080,Z2599,Z2599⟩,⟨Z3528,Z7520,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),Z4922,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z5506 u120 120),Z1791,Z1791⟩,⟨(R Z2740 u61 61),Z6441,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4929,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u103 103),(R Z5515 u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2757,(R Z6456 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z2157,Z5638,Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4372 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u57 Z1248 57),(R (R Z5174 u84 84) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z5826,Z2346,Z2346⟩,⟨Z3337,(R Z7133 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),Z4604,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5299,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2612 u122 122),Z6112,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3545,(R Z7568 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z4963 u120 120),Z909,Z909⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5554 u93 93),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2803 126),(R Z6560 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4182 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1102,(R Z5071 u84 84),Z1102,Z1102⟩,⟨Z2212,Z5759,Z2212,Z2212⟩,⟨(R u121 Z3047 121),Z6911,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4405 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1358 31),Z5214,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2402,(R (R Z5850 u112 112) u120 120),Z2402,Z2402⟩,⟨Z3388,(R Z7253 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4654 u112 112),Z679,Z679⟩,⟨Z1659,(R Z5427 u93 93),Z1659,Z1659⟩,⟨Z2645,Z6220,Z2645,Z2645⟩,⟨Z3619,Z7641,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),Z4985,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5573 u93 93),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2842 63),Z6672,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5111 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z5779,Z2245,Z2245⟩,⟨(R Z3121 u122 122),Z6965,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z585 76),Z4439,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1424 90),(R Z5233 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5950,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3447,Z7320,Z3447,Z3447⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4688,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1720,(R Z5470 u120 120),Z1720,Z1720⟩,⟨Z2664,Z6292,Z2664,Z2664⟩,⟨Z3670,Z7732,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4096 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5026 u120 120),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2937 57),(R Z6796 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,(R Z5152 u84 84),Z1193,Z1193⟩,⟨Z2297,Z5803,Z2297,Z2297⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7019,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨(R u62 Z1509 62),Z5277,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2550 121),Z6029,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4907 u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1754 100),(R (R Z5491 u112 112) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2695 100),Z6380,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3741,(R Z7768 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5519 u93 93),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2766,Z6484,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4156 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1081,Z5052,Z1081,Z1081⟩,⟨Z2171,Z5643,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6887,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R Z4386 u93 93),Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5179 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2354 62),(R Z5832 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,Z7194,Z3355,Z3355⟩⟩,⟨⟨Z653,Z4615,Z653,Z653⟩,⟨Z1606,(R Z5304 u120 120),Z1606,Z1606⟩,⟨Z2623,Z6144,Z2623,Z2623⟩,⟨Z3572,Z7587,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z4970 u93 93),Z926,Z926⟩,⟨Z1871,(R (R Z5559 u93 93) u112 112),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6608,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4196,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5094 u84 84),Z1114,Z1114⟩,⟨Z2226,Z5764,Z2226,Z2226⟩,⟨(R u121 Z3060 121),Z6921,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R (R Z4411 u93 93) u120 120),Z545,Z545⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨(R u63 Z2411 63),(R Z5857 u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3415,Z7268,Z3415,Z3415⟩⟩,⟨⟨Z693,(R (R Z4662 u112 112) u120 120),Z693,Z693⟩,⟨(R u1 Z1672 1),Z5434,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z6236,Z2649,Z2649⟩,⟨Z3635,(R Z7651 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,Z5012,Z974,Z974⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5578 u93 93) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6704,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4243 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5118 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5784,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 Z3190 62),Z6978,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4447,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5240 u112 112),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,⟨Z3456,Z7337,Z3456,Z3456⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4700 u120 120),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5476,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2668,Z6308,Z2668,Z2668⟩,⟨Z3712,(R Z7747 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4111 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z5031,Z1041,Z1041⟩,⟨(R u121 Z2115 121),Z5620,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4343 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1201,(R (R Z5158 u84 84) u112 112),Z1201,Z1201⟩,⟨Z2313,(R Z5808 u120 120),Z2313,Z2313⟩,⟨(R u126 Z3303 126),Z7033,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z4571,Z615,Z615⟩,⟨(R u62 Z1520 62),(R Z5282 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2576,Z6044,Z2576,Z2576⟩,⟨Z3512,(R Z7451 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z790 76),(R Z4913 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1765,(R Z5496 u120 120),Z1765,Z1765⟩,⟨Z2719,Z6408,Z2719,Z2719⟩,⟨Z3762,Z7842,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z4953,Z877,Z877⟩,⟨(R u100 Z1853 100),(R Z5545 u93 93),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2771,(R Z6496 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z247,Z247⟩,⟨Z1087,(R Z5060 u84 84),Z1087,Z1087⟩,⟨(R Z2187 u122 122),Z5648,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z509,(R Z4391 u93 93),Z509,Z509⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5184 u84 84) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),(R Z5839 u112 112),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z658,Z4636,Z658,Z658⟩,⟨Z1649,(R Z5310 u120 120),Z1649,Z1649⟩,⟨Z2632,Z6172,Z2632,Z2632⟩,⟨Z3599,(R Z7593 u28 28),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R Z4974 u93 93),Z942,Z942⟩,⟨(R Z1894 u38 38),(R (R Z5563 u93 93) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2827 63),Z6632,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4203,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R (R Z5099 u84 84) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2236,(R Z5769 u112 112),Z2236,Z2236⟩,⟨(R (R Z3093 u28 28) u64 64),Z6928,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4415 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1388 u95 95),(R Z5225 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2440,Z5864,Z2440,Z2440⟩,⟨Z3425,Z7276,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),(R Z4668 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5438,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6252,Z2656,Z2656⟩,⟨Z3645,(R Z7694 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z5016,Z982,Z982⟩,⟨(R u7 Z1990 7),(R (R Z5584 u93 93) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6713,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5122 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2276 100),(R Z5793 u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6982 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4453,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1448 31),(R Z5244 u120 120),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u57 Z2518 57),Z5984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3471,(R Z7356 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z4711 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1741 100),Z5482,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2675,Z6336,Z2675,Z2675⟩,⟨Z3722,(R Z7753 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨Z1049,(R Z5036 u112 112),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z5627,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4352,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1207,(R (R Z5165 u84 84) u112 112),Z1207,Z1207⟩,⟨(R Z2320 u61 61),(R Z5817 u112 112),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨Z623,Z4584,Z623,Z623⟩,⟨(R u31 Z1556 31),Z5288,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2585,Z6060,Z2585,Z2585⟩,⟨Z3522,(R Z7491 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4917 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z5501,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2731,Z6428,Z2731,Z2731⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z4959 u112 112),Z897,Z897⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5549 u93 93),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2781 62),Z6524,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z290,(R Z4175 u84 84),Z290,Z290⟩,⟨Z1098,(R Z5067 u84 84),Z1098,Z1098⟩,⟨Z2196,Z5755,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6897,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4399 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5190 u84 84) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z5844 u112 112) u120 120),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨Z667,Z4644,Z667,Z667⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5423 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2640,Z6188,Z2640,Z2640⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z4981,Z961,Z961⟩,⟨(R u102 Z1905 102),(R (R Z5568 u93 93) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2833 63),Z6652,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2240,Z5774,Z2240,Z2240⟩,⟨Z3117,Z6945,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z580 76),Z4432,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1392 u95 95),(R Z5229 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z5894,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3441,Z7292,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),Z4680,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5466 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6272,Z2660,Z2660⟩,⟨Z3661,Z7717,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),Z5021,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1996 7),Z5611,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z6769 u28 28),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4319,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1177 u95 95),(R Z5148 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z5798 u112 112),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3201 126),(R Z6995 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4460 u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1459 31),Z5271,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u121 Z2542 121),Z6008,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,(R Z7361 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z4723 u120 120),Z758,Z758⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5486,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2684,Z6356,Z2684,Z2684⟩,⟨Z3735,(R Z7764 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4135 u84 84) u93 93),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1072,(R Z5040 u112 112),Z1072,Z1072⟩,⟨Z2131,(R Z5632 u112 112),Z2131,Z2131⟩,⟨(R u121 Z2959 121),(R Z6847 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z473,Z4362,Z473,Z473⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5169 u84 84) u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2339,(R Z5821 u112 112),Z2339,Z2339⟩,⟨Z3325,Z7067,Z3325,Z3325⟩⟩,⟨⟨Z632,Z4599,Z632,Z632⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5294 u112 112),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2607 u122 122),Z6092,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3530,(R Z7527 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R Z4923 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1793 100),(R Z5511 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2741 u61 61),Z6444,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4930 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5516 u93 93),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2758,Z6464,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5048 u120 120),Z1077,Z1077⟩,⟨Z2159,Z5639,Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u122 122),Z6884,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4382 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5175 u84 84) u112 112) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),(R Z4610 u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5300 u120 120),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2613,Z6120,Z2613,Z2613⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),Z4964,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5555 u93 93),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6564 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4183 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R (R Z5088 u84 84) u93 93),Z1103,Z1103⟩,⟨Z2220,(R Z5761 u112 112),Z2220,Z2220⟩,⟨(R u121 Z3048 121),Z6916,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4407 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1365 u28 28),(R Z5215 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2404 63),Z5853,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z680,(R Z4655 u112 112),Z680,Z680⟩,⟨(R u1 Z1663 1),(R (R Z5428 u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6224,Z2646,Z2646⟩,⟨Z3620,(R Z7648 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5574 u93 93) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2848,Z6692,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2248,(R Z5780 u120 120),Z2248,Z2248⟩,⟨(R Z3123 u122 122),Z6968,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z586 76),Z4440,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),Z5237,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2477 u64 64),Z5956,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3451,(R Z7322 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),Z4695,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5471,Z1732,Z1732⟩,⟨Z2665,Z6296,Z2665,Z2665⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z5027,Z1027,Z1027⟩,⟨(R u57 Z2093 57),Z5617,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),Z6806,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4336,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R Z5154 u84 84) u120 120),Z1195,Z1195⟩,⟨Z2304,(R Z5804 u120 120),Z2304,Z2304⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7021,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z605,Z4554,Z605,Z605⟩,⟨(R u62 Z1510 62),(R Z5278 u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2551 121),Z6032,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,(R Z7446 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z783 u12 12),(R Z4908 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1755 102),(R Z5492 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u100 Z2700 100),Z6392,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3756,Z7820,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,(R Z4934 u120 120),Z859,Z859⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5542 u93 93),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2767,Z6488,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4162 u84 84) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5054 u120 120),Z1082,Z1082⟩,⟨(R Z2183 u122 122),(R Z5644 u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z485 90),(R Z4387 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 Z1277 121),(R (R Z5180 u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),Z5833,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z7198,Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z4624 u112 112),Z654,Z654⟩,⟨(R u31 Z1608 31),Z5305,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2626,Z6148,Z2626,Z2626⟩,⟨Z3591,(R Z7589 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z4971 u93 93),Z938,Z938⟩,⟨Z1885,(R Z5560 u93 93),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6620,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4199 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R (R Z5095 u84 84) u112 112),Z1115,Z1115⟩,⟨Z2232,(R Z5765 u120 120),Z2232,Z2232⟩,⟨(R Z3069 u127 127),(R Z6922 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4412 u93 93) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1376,(R Z5219 u120 120),Z1376,Z1376⟩,⟨(R u63 Z2413 63),Z5858,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3417,Z7270,Z3417,Z3417⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4663 u112 112) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z5435,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6240,Z2651,Z2651⟩,⟨Z3637,Z7676,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5013,Z976,Z976⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5579 u93 93),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2874 u103 103) u120 120),Z6705,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4244 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5119 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u100 Z2270 100),(R Z5786 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 Z3191 62),Z6979,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4448,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u90 Z1433 90),Z5241,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2509 57),Z5972,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1738 u36 36) u38 38),(R Z5478 u120 120),(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨Z2670,Z6320,Z2670,Z2670⟩,⟨Z3713,(R Z7750 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4115,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z5032,Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z5622 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4344 u112 112),Z436,Z436⟩,⟨Z1203,(R Z5159 u84 84),Z1203,Z1203⟩,⟨(R Z2316 u61 61),Z5809,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),Z7034,(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z618,(R Z4580 u120 120),Z618,Z618⟩,⟨(R Z1521 u26 26),(R Z5285 u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2581,Z6048,Z2581,Z2581⟩,⟨Z3517,(R Z7452 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4914 u84 84) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨Z2722,(R Z6409 u28 28),Z2722,Z2722⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z4956,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1854 100),(R Z5546 u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2772,Z6508,Z2772,Z2772⟩⟩,⟨⟨Z268,(R Z4168 u84 84),Z268,Z268⟩,⟨Z1088,(R Z5063 u84 84),Z1088,Z1088⟩,⟨(R Z2188 u122 122),(R Z5650 u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),Z6893,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4392 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2380 126),(R (R Z5840 u112 112) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z7236,Z3375,Z3375⟩⟩,⟨⟨Z661,(R Z4639 u120 120),Z661,Z661⟩,⟨Z1650,(R Z5418 u93 93),Z1650,Z1650⟩,⟨Z2634,Z6176,Z2634,Z2634⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z4975 u93 93),Z943,Z943⟩,⟨Z1897,(R Z5564 u93 93),Z1897,Z1897⟩,⟨Z2828,Z6644,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z5100 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2237,(R Z5770 u112 112),Z2237,Z2237⟩,⟨(R (R Z3094 u28 28) u64 64),Z6929,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4416 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1389 u95 95),(R Z5226 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z5866 u120 120),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨(R Z704 u94 94),Z4675,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),Z5439,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z6256 u28 28),Z2657,Z2657⟩,⟨Z3647,(R Z7695 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z5017,Z983,Z983⟩,⟨(R u7 Z1992 7),Z5608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2879,Z6725,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5123 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5794,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3195 126),Z6986,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4455,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u31 Z1449 31),Z5245,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u121 Z2535 121),Z5988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,(R Z7358 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R Z4712 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1743 102),Z5483,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2677,Z6340,Z2677,Z2677⟩,⟨Z3725,(R Z7756 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4130 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1053,(R Z5037 u112 112),Z1053,Z1053⟩,⟨(R u121 Z2125 121),Z5628,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z6844 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4356,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨(R Z2321 u61 61),(R Z5818 u112 112),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3321,Z7052,Z3321,Z3321⟩⟩,⟨⟨Z625,Z4590,Z625,Z625⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5289 u120 120),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2586,(R Z6064 u28 28),Z2586,Z2586⟩,⟨Z3524,Z7510,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4918 u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),(R Z5503 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2735,Z6436,Z2735,Z2735⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),Z4960,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1859 100),(R Z5551 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2783 62),Z6528,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4176 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1099,(R Z5068 u84 84),Z1099,Z1099⟩,⟨Z2198,Z5756,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z6898,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,(R Z4400 u93 93),Z519,Z519⟩,⟨Z1341,(R Z5208 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z5845 u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩,⟨⟨Z676,(R Z4650 u112 112),Z676,Z676⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5424 u93 93) u112 112),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2642,Z6192,Z2642,Z2642⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R Z964 u84 84),Z4982,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,(R (R (R Z5569 u93 93) u112 112) u120 120),Z1914,Z1914⟩,⟨(R u63 Z2836 63),Z6660,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4226 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z5775,Z2241,Z2241⟩,⟨(R Z3118 u122 122),Z6957,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),Z4434,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1393 u95 95),(R Z5230 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2453 u103 103) u127 127),Z5906,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3443,(R Z7297 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4683 u120 120),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z6281,Z2661,Z2661⟩,⟨Z3663,Z7727,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u28 28),(R Z5022 u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1997 7),Z5612,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2900 u64 64),Z6772,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5149 u84 84),Z1182,Z1182⟩,⟨(R u76 Z2284 76),(R (R Z5799 u112 112) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),(R Z6997 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4461,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u31 Z1461 31),Z5273,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2544 121),Z6020,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7380,Z3500,Z3500⟩⟩,⟨⟨Z761,(R Z4724 u120 120),Z761,Z761⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5488 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2689 u36 36),Z6360,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3737,(R Z7765 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4136 u84 84) u93 93),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1073 u93 93),Z5042,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2136,(R Z5633 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2960 121),Z6863,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4363,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5170 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2342,Z5823,Z2342,Z2342⟩,⟨Z3326,Z7095,Z3326,Z3326⟩⟩,⟨⟨Z638,Z4600,Z638,Z638⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5295 u112 112) u120 120),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2608 u122 122),Z6100,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3531,(R Z7528 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z4924,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),(R Z5512 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2743 u61 61),Z6445,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1847 100),(R Z5517 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2761,Z6468,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1078,Z5049,Z1078,Z1078⟩,⟨Z2161,(R Z5640 u120 120),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6885,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4383 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5176 u84 84) u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2348,(R Z5829 u120 120),Z2348,Z2348⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),(R Z4612 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5301,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2619,Z6124,Z2619,Z2619⟩,⟨Z3548,Z7582,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z4966 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1864 100),(R (R Z5556 u93 93) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2807 126),(R Z6565 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4184 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z5089 u84 84),Z1105,Z1105⟩,⟨Z2222,Z5762,Z2222,Z2222⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4408 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u63 Z2407 63),(R Z5854 u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3412,(R Z7255 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z4656 u112 112),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z6228,Z2647,Z2647⟩,⟨Z3632,(R Z7649 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z4988 u120 120),Z971,Z971⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5575 u93 93),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2864,Z6700,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),Z4239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,Z5781,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4442 u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1427,Z5238,Z1427,Z1427⟩,⟨(R (R Z2478 u40 40) u64 64),Z5960,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3452,Z7329,Z3452,Z3452⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4696,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5473,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2666,Z6300,Z2666,Z2666⟩,⟨Z3708,(R Z7745 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4105,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5029 u112 112),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z5618 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4340,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,(R Z5155 u84 84),Z1197,Z1197⟩,⟨Z2306,Z5805,Z2306,Z2306⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7024,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z606,(R Z4562 u112 112),Z606,Z606⟩,⟨(R u62 Z1515 62),Z5279,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2560,Z6036,Z2560,Z2560⟩,⟨Z3509,(R Z7449 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z785 76),(R Z4911 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1756 102),Z5494,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u100 Z2706 100),Z6400,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3759,Z7822,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5543 u93 93),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2769,Z6492,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4163 u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R Z5058 u84 84),Z1083,Z1083⟩,⟨(R Z2185 u122 122),Z5645,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6889,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4388 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1322 90),(R Z5181 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2360 62),(R Z5835 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩,⟨⟨Z655,Z4630,Z655,Z655⟩,⟨(R u31 Z1614 31),(R Z5307 u120 120),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2629,Z6160,Z2629,Z2629⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R Z4972 u93 93) u112 112),Z940,Z940⟩,⟨Z1888,(R Z5561 u93 93),Z1888,Z1888⟩,⟨Z2825,Z6625,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4200 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1123 u94 94),(R Z5096 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,Z5766,Z2233,Z2233⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),(R Z4413 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1377,Z5220,Z1377,Z1377⟩,⟨(R u63 Z2415 63),(R Z5860 u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3422,Z7271,Z3422,Z3422⟩⟩,⟨⟨(R Z701 u94 94),(R Z4666 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5436 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3642,(R Z7691 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z5014 u112 112),Z977,Z977⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5581 u93 93) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),Z6708,(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z5120 u84 84) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2271,Z5790,Z2271,Z2271⟩,⟨(R u62 Z3192 62),Z6980,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4450,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5242,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2512 57),Z5976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,(R Z7343 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),Z4703,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 (R u100 Z1739 100) 102),Z5479,(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨Z2671,Z6324,Z2671,Z2671⟩,⟨Z3716,(R Z7751 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5033 u120 120),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z5625 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6829 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z440,Z4347,Z440,Z440⟩,⟨Z1205,(R (R Z5162 u84 84) u120 120),Z1205,Z1205⟩,⟨(R Z2318 u61 61),Z5812,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,Z7035,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4582,Z620,Z620⟩,⟨(R u31 Z1554 31),Z5286,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2582,Z6052,Z2582,Z2582⟩,⟨Z3519,Z7489,Z3519,Z3519⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z4915 u84 84),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1782,Z5499,Z1782,Z1782⟩,⟨Z2723,(R Z6412 u28 28),Z2723,Z2723⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z889 u26 26),Z4957,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5547 u93 93),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u62 Z2774 62),Z6512,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4171 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1089,(R Z5065 u84 84),Z1089,Z1089⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6894,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4394 u93 93) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5187 u84 84) u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5841 u112 112),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨Z1651,(R Z5421 u93 93),Z1651,Z1651⟩,⟨Z2635,Z6180,Z2635,Z2635⟩,⟨Z3610,(R Z7595 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z4976 u93 93) u120 120),Z954,Z954⟩,⟨(R u102 Z1902 102),(R (R Z5566 u93 93) u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2829,Z6648,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),Z4218,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R (R Z5102 u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,(R (R Z5771 u112 112) u120 120),Z2238,Z2238⟩,⟨(R (R Z3097 u28 28) u64 64),Z6930,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4430,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1390 u95 95),(R Z5227 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z5869 u120 120),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3428,Z7288,Z3428,Z3428⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5440 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6264,Z2658,Z2658⟩,⟨Z3649,(R Z7696 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4067 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5018 u120 120),Z986,Z986⟩,⟨(R u7 Z1993 7),Z5609,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2882,(R Z6754 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z404 1),(R Z4316 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1171 71),(R (R Z5124 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2278 76),(R Z5796 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3197 126),Z6989,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4458 u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1450 31),Z5268,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u121 Z2538 121),(R Z5992 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3488,(R Z7359 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),Z4715,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1744 102),Z5484,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2679,Z6348,Z2679,Z2679⟩,⟨Z3729,(R Z7757 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4131 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1056,(R Z5038 u112 112),Z1056,Z1056⟩,⟨(R u121 Z2126 121),(R Z5629 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4359 u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5167 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2332,(R Z5819 u112 112),Z2332,Z2332⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z4594 u112 112),Z626,Z626⟩,⟨(R u31 Z1558 31),Z5290,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2590,Z6076,Z2590,Z2590⟩,⟨Z3527,(R Z7512 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z4919 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),Z5504,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,Z6440,Z2738,Z2738⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4961,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1860 100),(R (R Z5552 u93 93) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2787 62),Z6532,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4179 u84 84) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1100,(R Z5069 u84 84),Z1100,Z1100⟩,⟨Z2207,Z5757,Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6899,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4403 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1352 31),Z5209,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z5847 u112 112) u120 120),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3385,Z7246,Z3385,Z3385⟩⟩,⟨⟨Z677,(R Z4651 u112 112),Z677,Z677⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5425 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2643,Z6208,Z2643,Z2643⟩,⟨Z3616,Z7627,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4983,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u103 103),(R (R Z5570 u93 93) u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2837,Z6664,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),(R Z4227 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5109 u84 84) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2242,(R Z5776 u120 120),Z2242,Z2242⟩,⟨(R Z3119 u122 122),Z6959,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z582 76),Z4435,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 Z1421 90),(R Z5231 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2461,Z5910,Z2461,Z2461⟩,⟨Z3445,Z7303,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4684 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5468,Z1706,Z1706⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,⟨Z3665,Z7730,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z995 u28 28),Z5023,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2083,Z5613,Z2083,Z2083⟩,⟨(R (R Z2903 u40 40) u64 64),(R Z6783 u28 28),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,(R (R Z5150 u84 84) u112 112),Z1187,Z1187⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5800 u112 112),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3207 126),(R Z6999 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨(R Z1472 u61 61),(R Z5274 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2547 121),Z6024,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z7385,Z3501,Z3501⟩⟩,⟨⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5489 u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2690 u36 36),(R Z6364 u28 28),(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3738,(R Z7766 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4139 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1074 u93 93),Z5043,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2147,(R (R Z5635 u112 112) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4364,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5172 u84 84) u112 112),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨Z3328,(R Z7097 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z646 u93 93),Z4602,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1564 31),(R Z5296 u112 112),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2610 u122 122),Z6104,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3533,(R Z7529 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),Z4927,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1799 100),(R Z5513 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2744 u61 61),Z6448,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37278 ok37278)
