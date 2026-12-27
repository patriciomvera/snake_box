import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 936838887815544864) (lf 57349)) (node (lf 1297071879269580816) (lf 7084360455804573614104) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 846779546229620890) (lf 8855491099955487916090) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772475619) (lf 828747002958528520) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740205143287027277830) (lf 3318163) (lf 972878685722574886) (lf 9740205143287027277830)) (node (lf 1450151) (lf 8855247897879028072492) (lf 1450151) (lf 1450151)) (node (lf 15235326147) (lf 1035947775424774230) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7453376393276635529224) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 1026904284635267083) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 1008908583192444980) (lf 7449600047) (lf 7449600047)) (node (lf 13624713357) (lf 134699569905676) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 972854491634925580) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 14630838344) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1035927976699035702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 134701986332720) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 693636812295585814) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335429) (lf 3506487) (lf 114361557975072) (lf 1335429)) (node (lf 15235113123) (lf 1008908581313396760) (lf 15235113123) (lf 15235113123)) (node (lf 35738356211743) (lf 123159933616192) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 6125057697579801018376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 3260783) (lf 7453376411968333201450) (lf 9887652990688889487364)) (node (lf 58827831877675) (lf 7896071249239915102252) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 128657894621290) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 1026919677798449204) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302214727) (lf 1103486372243030036) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 747678904554356756) (lf 2040055) (lf 2040055))) (node (node (lf 972861642219094152) (lf 1035945568885194763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 1026943872557416502) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1103512763743715396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 7674584207470803320854) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 114355518177312) (lf 4630585349)) (node (lf 99517413499043) (lf 1035911484024619032) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 8855473088855513284672) (lf 12819325103) (lf 12819325103)) (node (lf 135805726941383) (lf 7969741112153366380552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3424633) (lf 972881985465417790) (lf 647215)) (node (lf 8633913990596238000266) (lf 1008923975818592300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035941177349128326) (lf 1117018066946818148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 7674521151578461880332) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190661) (lf 1080962875944468532) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174817457) (lf 1026943872423198772) (lf 16174817457) (lf 16174817457)) (node (lf 1513254010252492816) (lf 134704133701664) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17249018041) (lf 828753600833699860) (lf 17249018041) (lf 17249018041))) (node (node (lf 120409073868947) (lf 136354072682616) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 8486367067296275890234) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007638) (lf 7231754255613330292744) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211543) (lf 882806692101259286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 891802892481642532) (lf 13221798021)) (node (lf 56628540137507) (lf 1053965468308422680) (lf 56628540137507) (lf 56628540137507)) (node (lf 869299194305118384) (lf 125359358771272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801067) (lf 855785093397463048) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7600842271574581133446) (lf 128651921014795) (lf 7969885257028256448574) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101460473106039078920) (lf 134699301470216) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507191877809) (lf 7969741114352389636108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985504407) (lf 102263910105146) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 1008908583326662710) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1103489671985922086) (lf 14430134467) (lf 14430134467)) (node (lf 140753999085758) (lf 7453367392674450538516) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 2080595991) (lf 1080989263955099748) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 1026940574290968634) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441489) (lf 666607517949919240) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326241) (lf 891795195900248086) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548869) (lf 3211569) (lf 882796790993436704) (lf 548869)) (node (lf 3422855203) (lf 8486313005409049673752) (lf 3422855203) (lf 3422855203)) (node (lf 1548475) (lf 1026926274868215872) (lf 1548475) (lf 1548475)) (node (lf 15772442787) (lf 7674539163777948139528) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 3391845) (lf 882796792738512934) (lf 1138699)) (node (lf 12416589989) (lf 981884785868062764) (lf 12416589989) (lf 12416589989)) (node (lf 14161633475) (lf 1026943874704900182) (lf 14161633475) (lf 14161633475)) (node (lf 15906726061) (lf 7674755336560062316552) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 1053925882802143243) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 8855274923874838855732) (lf 16040468655) (lf 16040468655)) (node (lf 15906513037) (lf 134702523580428) (lf 15906513037) (lf 15906513037)) (node (lf 1728691) (lf 6124994653782087483412) (lf 1728691) (lf 1728691))) (node (node (lf 10330573011789929414664) (lf 125353654517832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307581975) (lf 981902378725457974) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 134703463465030) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 101165136347158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3440955) (lf 891817184522125344) (lf 1597575)) (node (lf 55528357404707) (lf 864774696171208728) (lf 55528357404707) (lf 55528357404707)) (node (lf 11732412989545260630046) (lf 1080983770222166080) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400238163494748198) (lf 7231862342004387381256) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11611021453) (lf 3375473) (lf 891813893100847152) (lf 11611021453)) (node (lf 90068884532267569981440010) (lf 8633941012189639344172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630151028807) (lf 1053967671760863332) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 98965106786356) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 981902378591240244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 1103478675795738646) (lf 7449731143) (lf 7449731143)) (node (lf 2023639) (lf 882786895388737556) (lf 2023639) (lf 2023639))) (node (node (lf 972878684850651272) (lf 15034171399) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010591510958326464662) (lf 1117015865104990262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 134703462727750) (lf 5973401625) (lf 5973401625)) (node (lf 3195149) (lf 7231871356900223533078) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 11611185285) (lf 1008923974476415000) (lf 11611185285) (lf 11611185285)) (node (lf 7084410014100092207262) (lf 123159664312392) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870067985174806694) (lf 7305676339897124077576) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 3539321) (lf 107764488323140) (lf 1302673)) (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 1117021365481701482) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 747674506507845644) (lf 1974385) (lf 1974385))) (node (node (lf 30238247673875) (lf 119858981683207) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 1117015864970772532) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 134702523777060) (lf 16174948559) (lf 16174948559)) (node (lf 2105589) (lf 7674593213570546450452) (lf 2105589) (lf 2105589))) (node (node (lf 12684845197) (lf 125359359058020) (lf 12684845197) (lf 12684845197)) (node (lf 12953526453) (lf 119859250266170) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454570648) (lf 7969624018563054534664) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326231) (lf 101165136855062) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3260753) (lf 972867685774458916) (lf 319495)) (node (lf 10847144912192639614982) (lf 8634103130781108699160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231119024) (lf 136354475212872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1630363545428901930) (lf 936849886690279432) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 810731504870522904) (lf 936856480941473860) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 8634112148975479734316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328513094792527882) (lf 1103478674856214536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107209818288) (lf 7674638245168773726220) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6715326495144419672198) (lf 1035930175722176523) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856932) (lf 864791188845625398) (lf 169328347856932) (lf 169328347856932)) (node (lf 981902380672499858) (lf 134701315244070) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105593) (lf 7453376399873705295892) (lf 2105593) (lf 2105593))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 1026943872825851962) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17181712592) (lf 6051207670890045292552) (lf 17181712592) (lf 17181712592)) (node (lf 3309861) (lf 8781623039076013375510) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 891806189405683744) (lf 548875)) (node (lf 6644129827) (lf 981884784525885464) (lf 6644129827) (lf 6644129827)) (node (lf 12685058221) (lf 1116998268757803072) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542244) (lf 101164196823048) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 3539301) (lf 7969930279830390702118) (lf 614411)) (node (lf 1515685) (lf 8633895976193365557292) (lf 1515685) (lf 1515685)) (node (lf 4899512387) (lf 1117015867252473942) (lf 4899512387) (lf 4899512387)) (node (lf 1941733) (lf 936823495592640520) (lf 1941733) (lf 1941733))) (node (node (lf 5570224147) (lf 837764092583575563) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 1008911881727377460) (lf 12819226791) (lf 12819226791)) (node (lf 129756332376204) (lf 1103496267310956556) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007221) (lf 7231799298206673846292) (lf 2007221) (lf 2007221))) (node (node (lf 119307280507029) (lf 131950455947336) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544503578646) (lf 8634040096878999814198) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 16443179102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 936831191234117654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3244351) (lf 107758448312352) (lf 1335443)) (node (lf 55528357404677) (lf 8412580072309605793816) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575611) (lf 1053965470992777280) (lf 12953575611) (lf 12953575611)) (node (lf 16577847527) (lf 6272640657369000624136) (lf 16577847527) (lf 16577847527))) (node (node (lf 253969) (lf 3482023) (lf 882802290296651824) (lf 253969)) (node (lf 129205167038635) (lf 119858310742060) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217785703672605851654) (lf 1080990369036763238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 7969660049559096819724) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893637) (lf 123157383012404) (lf 1677893637) (lf 1677893637)) (node (lf 12953460911) (lf 8634040095779488186420) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 1103496267982045206) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 81370168950804) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270046982769172490) (lf 125358956118027) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 5534653800828964536328) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 747680007824130070) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 891813892295540772) (lf 10000343173)) (node (lf 15369281669) (lf 9150548914451132366872) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028256) (lf 1080981565829988424) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974503) (lf 828759097586614280) (lf 1974503) (lf 1974503))) (node (node (lf 1433739) (lf 3383707) (lf 972886383511928902) (lf 1433739)) (node (lf 1351106279510458380) (lf 1053962171115716652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453641) (lf 8855491123045232099428) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792661942320) (lf 891789696731185164) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447000599) (lf 123157516566539) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 8855473082258443518004) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353681) (lf 1103492970386636836) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007229) (lf 7231916391796985692180) (lf 2007229) (lf 2007229))) (node (node (lf 12617728140) (lf 128657893703687) (lf 12617728140) (lf 12617728140)) (node (lf 16711622837) (lf 1053944574500208698) (lf 16711622837) (lf 16711622837)) (node (lf 14698561690) (lf 6124985639985762959368) (lf 14698561690) (lf 14698561690)) (node (lf 3244315) (lf 855766398881218582) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3490133) (lf 828759099599880230) (lf 1368199)) (node (lf 15503515811) (lf 9150638986443679940632) (lf 15503515811) (lf 15503515811)) (node (lf 5033730115) (lf 1053968763756265544) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245291) (lf 7231979435594699227144) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 83571943997464) (lf 7969930297422576746566) (lf 5435957257)) (node (lf 3288719399) (lf 981884786404933684) (lf 3288719399) (lf 3288719399)) (node (lf 15772246211) (lf 1103490769484300296) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 972878683977744396) (lf 811059) (lf 811059))) (node (node (lf 7896026205551422750854) (lf 123158188318784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740181) (lf 8412580088802280210486) (lf 101716973740181) (lf 101716973740181)) (node (lf 729157) (lf 1103490771766001706) (lf 729157) (lf 729157)) (node (lf 17249018097) (lf 7674755343157132083220) (lf 17249018097) (lf 17249018097))) (node (node (lf 12819095703) (lf 7895981166252251250712) (lf 12819095703) (lf 12819095703)) (node (lf 103916399583387) (lf 1117015865373425722) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1071957876719599642) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 936845484885409824) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8855256894083166552088) (lf 11476983971) (lf 11476983971)) (node (lf 35738356244535) (lf 8486466149786613104704) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 909801896485847048) (lf 15369543845) (lf 15369543845))) (node (node (lf 1663115) (lf 3391851) (lf 7969786166841337839658) (lf 1663115)) (node (lf 1450121) (lf 1008908582655574060) (lf 1450121) (lf 1450121)) (node (lf 6778560517) (lf 8634112172065223917654) (lf 6778560517) (lf 6778560517)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 119858311258156) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688749) (lf 8855301945472603127860) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465227) (lf 1103472078591655956) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 119861129830486) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 1035947773277290550) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 1103490773510832196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 6272631657866327261206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3375425) (lf 108857959956512) (lf 1089541)) (node (lf 10773348923200854310916) (lf 963853888912949272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 8634103152771341254720) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959))) (node (node (lf 385035) (lf 3539315) (lf 7969930285327948841008) (lf 385035)) (node (lf 129205167022243) (lf 1053936877918814252) (lf 129205167022243) (lf 129205167022243)) (node (lf 127007486173379) (lf 1117024663613931632) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194319) (lf 6051207673089068548108) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 1053941275965161483) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 1035947773143072820) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074416656582) (lf 134701985955872) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 206716307161176) (lf 7305649324896429572116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12550627475) (lf 126458468065382) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974297) (lf 9150639002936354357302) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 6124949611188743929864) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260687) (lf 7231916392896497319958) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 882795693226885156) (lf 11074117765)) (node (lf 125906229436549) (lf 1080983767537811480) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389105) (lf 126458467762248) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040037) (lf 7453277314084833198088) (lf 2040037) (lf 2040037))) (node (node (lf 1695879) (lf 117656804573195) (lf 972891881070067792) (lf 1695879)) (node (lf 103915460059301) (lf 1035951071141085228) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166948361) (lf 9150666050922397696102) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194321) (lf 7969732107153134878732) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 1053942377691824182) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9150666023434607001652) (lf 12148170915) (lf 12148170915)) (node (lf 680003) (lf 1103512761596231716) (lf 680003) (lf 680003)) (node (lf 17249001663) (lf 8781442893991406600212) (lf 17249001663) (lf 17249001663))) (node (node (lf 2214846491) (lf 136354475212807) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184537) (lf 8412679170193105797178) (lf 136902151184537) (lf 136902151184537)) (node (lf 192420910907422) (lf 7305577260705321746440) (lf 192420910907422) (lf 192420910907422)) (node (lf 3178785) (lf 882787996645490710) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40133852274697) (lf 3162463) (lf 882806693175001126) (lf 40133852274697)) (node (lf 11879637157) (lf 981883686356418604) (lf 11879637157) (lf 11879637157)) (node (lf 6644359235) (lf 1117021358502264904) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690250) (lf 7305793433487435923464) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 123155503964184) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8855256909476329340980) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 134699301978120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 7453376395475658784780) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346069) (lf 117656804573256) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 963870381587365942) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257321074708) (lf 1103489672657010736) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248952513) (lf 693636808134836246) (lf 17248952513) (lf 17248952513))) (node (node (lf 10625612834976808763408) (lf 8486276976612030644248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 102816351084699) (lf 9150611983537613340730) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 747687700647411744) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 972867685371379744) (lf 90117)) (node (lf 1335331) (lf 810731500642664472) (lf 1335331) (lf 1335331)) (node (lf 12953559227) (lf 963875879145504832) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 7231817306008113594376) (lf 15504007363) (lf 15504007363))) (node (node (lf 10268778629) (lf 3342687) (lf 101166210596902) (lf 10268778629)) (node (lf 12416508041) (lf 7084369473998944649260) (lf 12416508041) (lf 12416508041)) (node (lf 13624729795) (lf 1053962173934288982) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 7674737322161552801800) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027202705) (lf 1026904287253135384) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8412553066105004310580) (lf 11879702699) (lf 11879702699)) (node (lf 15906463885) (lf 1103472078054785036) (lf 15906463885) (lf 15906463885)) (node (lf 2023603) (lf 8781623033578455236620) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233365) (lf 14630871112) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 1053942375476953142) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1103512762401538096) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 738672804677025814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597573) (lf 3522871) (lf 118759604551712) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8412553050711841521688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148511) (lf 1026940574693621824) (lf 34638576148511) (lf 34638576148511)) (node (lf 65427854647335) (lf 6272631650169745866760) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1206988890464952330) (lf 3285391) (lf 7969885246033140170794) (lf 1206988890464952330)) (node (lf 58827831894059) (lf 981890283426283564) (lf 58827831894059) (lf 58827831894059)) (node (lf 47833655337027) (lf 131956429504624) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 1053936879865249836) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446929) (lf 1035926877187407924) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 765693303332274196) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878684850667668) (lf 1080981567373705302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669463) (lf 1035951071812173878) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1103492972668338246) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 6272640672762163413028) (lf 1409392645)) (node (lf 125905692565667) (lf 1053925882802536472) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 9150620994035402981440) (lf 12819325087) (lf 12819325087)) (node (lf 135805726941351) (lf 747672311242735624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 891820490707484740) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 8412679162496524402732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035945575395639430) (lf 1053968771675144294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 7969669056758351577100) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607889) (lf 1035951071677956148) (lf 132504104607889) (lf 132504104607889)) (node (lf 1513271052884099088) (lf 134704670638112) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303956054201) (lf 7231871355800711905300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618172539877081226) (lf 136354072559627) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 8633941019886220738618) (lf 12416639129) (lf 12416639129)) (node (lf 123159866687640) (lf 7305541231908302716936) (lf 123159866687640) (lf 123159866687640)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3178833) (lf 7969903257133114802212) (lf 1105927)) (node (lf 56628540203047) (lf 1080987066072694808) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 126458870415432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 882806691161735176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 136348502523915) (lf 7969903271426765963326) (lf 1187857)) (node (lf 8707709976289488486564) (lf 8634103141776224976940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 16175177937) (lf 747674510265991180) (lf 16175177937) (lf 16175177937))) (node (node (lf 118208171548823) (lf 119859250151435) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1103490771497566246) (lf 14430134419) (lf 14430134419)) (node (lf 17181884606) (lf 7674728321559367811092) (lf 17181884606) (lf 17181884606))) (node (node (lf 4228112411) (lf 1080989262411497483) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 1035947773545726010) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140752589619408) (lf 8781316786604770230280) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178789) (lf 7674755344256643710998) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 891803990382395424) (lf 548871)) (node (lf 2886000675) (lf 8633886957998994522136) (lf 2886000675) (lf 2886000675)) (node (lf 12953559221) (lf 1035933474257174592) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 738665108095631368) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3424613) (lf 7453376409769309945894) (lf 106507)) (node (lf 11879620745) (lf 1008906383632285740) (lf 11879620745) (lf 11879620745)) (node (lf 15235375299) (lf 1035951073959657558) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 7969903241739952013320) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 1080947480969019403) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 864790089333997620) (lf 11745452199) (lf 11745452199)) (node (lf 15906414733) (lf 1103486371706159116) (lf 15906414733) (lf 15906414733)) (node (lf 1108019663920054450) (lf 6272568606372032331796) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10330573015638421438472) (lf 126450682888199) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 65424633159703) (lf 1008923976489680950) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 134703731900490) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 855766396733489174) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3473723) (lf 891820483057057824) (lf 1204363)) (node (lf 55528894275619) (lf 7896071238244798824472) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691405495) (lf 1117012567241195584) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040911075) (lf 7305649318299359805448) (lf 16040911075) (lf 16040911075))) (node (node (lf 11610988677) (lf 3408241) (lf 972878686393663536) (lf 11610988677)) (node (lf 102816082665643) (lf 8855301941074556616748) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687899719) (lf 1080989269525135460) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503521126143666798638) (lf 7305577262904345001996) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29138736029715) (lf 98960878764043) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 1008923976355463220) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 134702523662358) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 891794094777696276) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 15034171527) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 1103496271471706186) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 7305676355290286866468) (lf 4630683653)) (node (lf 15369347237) (lf 8412679151501408124952) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1026938369496236104) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 7453250292487068925960) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433745) (lf 3187075) (lf 1071964475802632260) (lf 1433745)) (node (lf 24741897609229) (lf 123159933452332) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 1117024664016584816) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 792710503452639244) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830433718291) (lf 119858982346806) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 16175079633) (lf 1103486373316771876) (lf 16175079633) (lf 16175079633)) (node (lf 2105581) (lf 8781397857995132813332) (lf 2105581) (lf 2105581))) (node (node (lf 12684796045) (lf 125359358771211) (lf 12684796045) (lf 12684796045)) (node (lf 106115288703129) (lf 123157785149498) (lf 106115288703129) (lf 106115288703129)) (node (lf 136354476007576) (lf 630578720930889736) (lf 136354476007576) (lf 136354476007576)) (node (lf 3490073) (lf 1071957876451164182) (lf 3490073) (lf 3490073)))) (node (node (node (lf 581639) (lf 3342673) (lf 8781623046772594769956) (lf 581639)) (node (lf 10847144912193109417990) (lf 8855464059666025971736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620096901296) (lf 1053967664244621384) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1630361895557480490) (lf 972878683709308936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 837753102634795032) (lf 972885277960503364) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 9150620983040286703660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 134702523547656) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 7969786150348663422988) (lf 974947) (lf 974947))) (node (node (lf 7895918115861830975622) (lf 1053944574500093963) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347856916) (lf 7896071254737473241142) (lf 169328347856916) (lf 169328347856916)) (node (lf 729171) (lf 1103512761730449446) (lf 729171) (lf 729171)) (node (lf 2105585) (lf 7674737328758622568468) (lf 2105585) (lf 2105585))) (node (node (lf 6375858207) (lf 1080992560946429963) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559979) (lf 1035951072080609338) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589619408) (lf 6124994647185017716744) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 972870983906312224) (lf 286739)) (node (lf 11476967587) (lf 1008906382290108440) (lf 11476967587) (lf 11476967587)) (node (lf 1548469) (lf 981902379396546624) (lf 1548469) (lf 1548469)) (node (lf 1603336999258325028) (lf 855758700152094728) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3408231) (lf 972868785286086694) (lf 1155211)) (node (lf 1351817) (lf 8855256905078282829868) (lf 1351817) (lf 1351817)) (node (lf 6778560579) (lf 8486529212276024311894) (lf 6778560579) (lf 6778560579)) (node (lf 15906676909) (lf 972852292611670024) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570256915) (lf 94567060275244) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 8412580087702768582708) (lf 16040583343) (lf 16040583343)) (node (lf 129755929673868) (lf 1103500665357533196) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 131950724382792) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 8855401025763917086774) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 134706147819630) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 972859988789952534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3277119) (lf 909835981346619424) (lf 1597587)) (node (lf 55528894275589) (lf 8486367048604578218008) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691372703) (lf 1080987068757049408) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 385041) (lf 3359091) (lf 7453376415266868084784) (lf 385041)) (node (lf 102816082649251) (lf 123156845625388) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217821732469624815622) (lf 1117019166055792742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192090831) (lf 666609716973174796) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3556974613) (lf 1026919677798285323) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607919) (lf 8855401024664405458996) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 1103500666028621846) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 1071938082556870676) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 125358956437604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653868811560468630) (lf 8855473083357955145782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 5682227753418909384712) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 7231889371298733047830) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 936849888569327652) (lf 11074084997)) (node (lf 99517413499013) (lf 123159933288472) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222913568) (lf 1117010363385823304) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040039) (lf 7010555456314998652936) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 83571943604235) (lf 108863999950918) (lf 1695883)) (node (lf 1351104630041640972) (lf 1080983768879988780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792661942320) (lf 909804095509102604) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84022336846697872777953286) (lf 1026920777309929479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 9150620987438333214772) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069898670224) (lf 1103496268921569316) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941693) (lf 7305703368091958116372) (lf 1941693) (lf 1941693))) (node (node (lf 103364428988556) (lf 128657893703691) (lf 103364428988556) (lf 103364428988556)) (node (lf 136901614280857) (lf 1080966172667084858) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698496154) (lf 6493920521460625080328) (lf 14698496154) (lf 14698496154)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3539285) (lf 7305703377987562766374) (lf 1630343)) (node (lf 12282355879) (lf 9150666008041444212760) (lf 12282355879) (lf 12282355879)) (node (lf 5570601027) (lf 1080990361923141704) (lf 5570601027) (lf 5570601027)) (node (lf 131407411962059) (lf 7305766411889671651336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 963853892201398296) (lf 8781623065464292442182) (lf 3288604689)) (node (lf 4228259887) (lf 1008906384169156660) (lf 4228259887) (lf 4228259887)) (node (lf 15772377291) (lf 1103492968507588616) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 101164465766412) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 123158187737099) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8486367065097252634678) (lf 99517816152213) (lf 99517816152213)) (node (lf 729109) (lf 1103500667370799146) (lf 729109) (lf 729109)) (node (lf 17249018081) (lf 7969903248337021779988) (lf 17249018081) (lf 17249018081))) (node (node (lf 104464276209814) (lf 981879286967664664) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015911276715) (lf 8486529196882861523002) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 7231799291609604079624) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 972874282441244704) (lf 1106053)) (node (lf 12013854883) (lf 9150404799263056248856) (lf 12013854883) (lf 12013854883)) (node (lf 35738356244527) (lf 8634040102376557953088) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 936823494652723208) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3441003) (lf 792726999214194730) (lf 1155085)) (node (lf 1515657) (lf 8412553061706957799468) (lf 1515657) (lf 1515657)) (node (lf 15369543875) (lf 8855473100950141190230) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 666609712812425228) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 119858310512651) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 963869282075738164) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 1103473178103300116) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 675621314274443284) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007061) (lf 123159664713814) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 1053962171786805302) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 1103496271069052996) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3408193) (lf 936859778536783904) (lf 872488965)) (node (lf 11611185315) (lf 119856968564760) (lf 11611185315) (lf 11611185315)) (node (lf 105015911309487) (lf 8855464081656258527296) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 3252619) (lf 972874282844225584) (lf 385031)) (node (lf 6862972516324592599178) (lf 1080958476085690412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 1035953273654001764) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194287) (lf 6124994649384040972300) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 1053941278180196404) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 1053962171652587572) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 16443179040) (lf 1712209) (lf 1712209)) (node (lf 25233924184) (lf 7674584206371291693076) (lf 25233924184) (lf 25233924184))) (node (node (lf 14698111123) (lf 131956026171504) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 864793387868880954) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 6272523563778688778248) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 7453376408669798318116) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1117012564556840984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 128657491050568) (lf 141300197744817) (lf 141300197744817)) (node (lf 2040049) (lf 7674638242969750470664) (lf 2040049) (lf 2040049))) (node (node (lf 1433759) (lf 15033491467) (lf 118759604600920) (lf 1433759)) (node (lf 95119232770189) (lf 1053965469650599980) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 1103458883646619656) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194289) (lf 828753600296828940) (lf 16175194289) (lf 16175194289))) (node (node (lf 87421443301523) (lf 1080963973643681803) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 7084387493895012302902) (lf 12148170899) (lf 12148170899)) (node (lf 679955) (lf 1103478676869480486) (lf 679955) (lf 679955)) (node (lf 17248936127) (lf 891813891221798932) (lf 17248936127) (lf 17248936127))) (node (node (lf 2214846487) (lf 136354475335800) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 8486466146488078221370) (lf 16711622809) (lf 16711622809)) (node (lf 192420910841886) (lf 7453151213295266594824) (lf 192420910841886) (lf 192420910841886)) (node (lf 3211553) (lf 8781532967083465801750) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 891813892429758502) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1008905284120641580) (lf 12416508069) (lf 12416508069)) (node (lf 13356277955) (lf 1117024657037197384) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690218) (lf 7453367386077380771848) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 123155503054859) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 7084387492795500675124) (lf 7449468971) (lf 7449468971)) (node (lf 14027415749) (lf 1103512759717183496) (lf 14027415749) (lf 14027415749)) (node (lf 2007251) (lf 7969885229540465754124) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 117653516124171) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759972) (lf 119858981830710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1103490772168654896) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 7231817313704694988822) (lf 17248821441) (lf 17248821441))) (node (node (lf 1297054836638023696) (lf 8633850929201975492632) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 855787295844221098) (lf 8634112156672061128762) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772459235) (lf 7969669054559328321544) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 792723697592205344) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 792724797103849504) (lf 155653)) (node (lf 2617548835) (lf 7896017195049270280216) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 119859652919360) (lf 12685107381) (lf 12685107381)) (node (lf 15504007331) (lf 7305604282303086018568) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268844169) (lf 3514795) (lf 1071957877524906022) (lf 10268844169)) (node (lf 1515687) (lf 819749695013699628) (lf 1515687) (lf 1515687)) (node (lf 14161600707) (lf 1080983771698561110) (lf 14161600707) (lf 14161600707)) (node (lf 15906726117) (lf 7969885227341442498568) (lf 15906726117) (lf 15906726117))) (node (node (lf 936845489248239752) (lf 1035911486239457304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702695) (lf 8486340042399976734772) (lf 11879702695) (lf 11879702695)) (node (lf 15906513093) (lf 1103473177566429196) (lf 15906513093) (lf 15906513093)) (node (lf 1859795) (lf 675621310113693716) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 15033491528) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680279) (lf 1080963973643829302) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 134702926594110) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 747680004065984534) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3359035) (lf 12348801056) (lf 1204359)) (node (lf 1351717) (lf 8633913979596758794264) (lf 1351717) (lf 1351717)) (node (lf 96111964126363120197550110) (lf 1035947773948379200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219142) (lf 6493992579054663139336) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11611021453) (lf 3309935) (lf 7969903260431649685546) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 1008911881190506540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56629748359235) (lf 136354476015736) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833839) (lf 828743704692031500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 1053936877918584843) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 1053941275965325364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1103490770289606676) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 792714901499150356) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822186296669536392) (lf 1080981567642140758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 1053965470321688630) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 1103496271203270726) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 738672808569372694) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 828753601907441700) (lf 2483134469)) (node (lf 125906229436579) (lf 1116976278525247512) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819292335) (lf 8855491103254022799424) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 6494019600652427411464) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 3473785) (lf 936856486981271620) (lf 1187979)) (node (lf 1417261) (lf 8486466138791496826924) (lf 1417261) (lf 1417261)) (node (lf 1035945575865442438) (lf 1117019166458445926) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911023) (lf 8781325796003048243212) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 100064618414134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8855301943827497320592) (lf 1053965470187470900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226540187664) (lf 1103473179177041956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16711884985) (lf 7305658332095684329492) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094669) (lf 136354072715384) (lf 10403094669) (lf 10403094669)) (node (lf 16711622839) (lf 8855301948771138011194) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 7453115184498247565320) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3211601) (lf 7969930278730879074340) (lf 73735)) (node (lf 10846928735012479320070) (lf 1117015863091724312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 128657893703752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1630363545429098570) (lf 891813890416492552) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 774702707851493400) (lf 7969885260326791331908) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 8855464070661142249516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1486230763019452426) (lf 1103473177297993736) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17248952529) (lf 828755799320117260) (lf 17248952529) (lf 17248952529))) (node (node (lf 118209782161559) (lf 123157785698362) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 8633913996089433210934) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (node (lf 17181819070) (lf 882786897133862932) (lf 17181819070) (lf 17181819070))) (node (node (lf 6375596059) (lf 1117018060974129252) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629402) (lf 1080983769819512890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101264080) (lf 5682272789415183171592) (lf 15101264080) (lf 15101264080)) (node (lf 3195173) (lf 7969930271034297679894) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 936839987327189024) (lf 155659)) (node (lf 3422871587) (lf 8855247886883911794712) (lf 3422871587) (lf 3422871587)) (node (lf 12953559213) (lf 1053947873035092032) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 747672307484590088) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3457381) (lf 7674737338654227218470) (lf 221195)) (node (lf 1450149) (lf 8412535047308448284716) (lf 1450149) (lf 1450149)) (node (lf 8338874188302428700867) (lf 1053965472469172310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974509) (lf 909801897828368392) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 1116976279532273688) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 7896071253637961613364) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376260) (lf 1103489670241091596) (lf 129756332376260) (lf 129756332376260)) (node (lf 2040053) (lf 6493929535256949604372) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 126452897726536) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579116744491030) (lf 8412679167994082541622) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748119) (lf 134704134553680) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 882787994900365334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3522875) (lf 909834881834975264) (lf 1335435)) (node (lf 29140078338053) (lf 981890282084106264) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691405487) (lf 1026943873228505152) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007367) (lf 7453223270889304653832) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155205) (lf 3441009) (lf 7305793455477668479024) (lf 1155205)) (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687948871) (lf 1117018066544164964) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143398363182) (lf 7453151215494289850380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677893651) (lf 119858847449095) (lf 1677893651) (lf 1677893651)) (node (lf 106114751783085) (lf 8412679166894570913844) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 1103489670912180246) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 909808493555613716) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224882845061103626) (lf 15034171403) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 8634103147273783115830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1103500669920936016) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 7674593214670058078230) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 7969759141945038684196) (lf 4630814725)) (node (lf 12148056197) (lf 8634040080386325397528) (lf 12148056197) (lf 12148056197)) (node (lf 35738356162593) (lf 1035945568885194824) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 7674611221371986198536) (lf 1892581) (lf 1892581))) (node (node (lf 1695889) (lf 3219847) (lf 909835988728627270) (lf 1695889)) (node (lf 26941055082509) (lf 1026940573351444524) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 8634112179761805312100) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713616) (lf 101164465258508) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 30238650343447) (lf 119858981683211) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 8855464075059188760628) (lf 3959873587) (lf 3959873587)) (node (lf 15101206673) (lf 1103489671851704356) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 6494019607249497178132) (lf 2105533) (lf 2105533))) (node (node (lf 10335977612) (lf 126458870685798) (lf 10335977612) (lf 10335977612)) (node (lf 136902151184565) (lf 1026922976333332538) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410684874907) (lf 5534689829625983565832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7231979443291280621590) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3391829) (lf 828755801064947750) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 8634112137980363456536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 1080989262411497544) (lf 1597507) (lf 1597507)) (node (lf 13355938164155175485482) (lf 101164197330952) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731785) (lf 837753097467133963) (lf 8781623064364780814404) (lf 2214731785)) (node (lf 1433647) (lf 819754093060210740) (lf 1433647) (lf 1433647)) (node (lf 15772278987) (lf 1103486371437723656) (lf 15772278987) (lf 15772278987)) (node (lf 974899) (lf 792710506539778060) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 105562176553024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 981890284097372214) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 680005) (lf 1103478677137915946) (lf 680005) (lf 680005)) (node (lf 2105569) (lf 891794096388620308) (lf 2105569) (lf 2105569))) (node (node (lf 10671579287) (lf 1117024658043895920) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 1053965470590124090) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 891813891624452122) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 882802288551657504) (lf 548883)) (node (lf 12013838499) (lf 8412535036313332006936) (lf 12013838499) (lf 12013838499)) (node (lf 1548461) (lf 1008923977160769600) (lf 1548461) (lf 1548461)) (node (lf 195719848296484) (lf 882780298318970888) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 3457383) (lf 8781623047872106397734) (lf 1269899)) (node (lf 12416589961) (lf 837764093523214380) (lf 12416589961) (lf 12416589961)) (node (lf 6778593349) (lf 8634103164865969160278) (lf 6778593349) (lf 6778593349)) (node (lf 1941677) (lf 8781623031379431981064) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 963864887317676076) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 129756332327052) (lf 134699570413580) (lf 129756332327052) (lf 129756332327052)) (node (lf 8121147495) (lf 7453160227091591118868) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 136348502523976) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512784544503480342) (lf 123159933534262) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 1103489673596534846) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 82469680578582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3309887) (lf 936857579513495584) (lf 1597603)) (node (lf 10773132750418740527108) (lf 8633941001194523066392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 1117015865776078912) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 828753600028393480) (lf 16040911015) (lf 16040911015))) (node (node (lf 647185) (lf 3391859) (lf 7969885249331675054128) (lf 647185)) (node (lf 129204361715875) (lf 1026915279751938092) (lf 129204361715875) (lf 129204361715875)) (node (lf 98531217821735768159698950) (lf 1080992568060018794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090799) (lf 8781316788803793485836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941829) (lf 1053941275965161479) (lf 3556941829) (lf 3556941829)) (node (lf 12953460909) (lf 123159933517876) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 134701180551200) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 6125057704176870785044) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12550660251) (lf 126458468032614) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719541) (lf 9150620988537844842550) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901657) (lf 630578716770140168) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 7674611229068567592982) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 972878685588357156) (lf 13221568645)) (node (lf 125906229502117) (lf 1026940572009267224) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421881) (lf 15034171464) (lf 106115691421881) (lf 106115691421881)) (node (lf 16712081637) (lf 7231916385199915925512) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302663) (lf 105562176487435) (lf 1071965575314260038) (lf 1302663)) (node (lf 97318390292645) (lf 1117012565899018284) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 9150666049822886068324) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723467824) (lf 936825693675978764) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 8855491096656953032756) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1103500666968145956) (lf 1728595) (lf 1728595)) (node (lf 140753864851644) (lf 7453277320681902964756) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12617678988) (lf 131956428636167) (lf 12617678988) (lf 12617678988)) (node (lf 12953526425) (lf 1116994970222919738) (lf 12953526425) (lf 12953526425)) (node (lf 120410617757850) (lf 828743704423596040) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 7674728322658879438870) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3359063) (lf 7969786164642314584102) (lf 1122313)) (node (lf 15503646887) (lf 810742495758942252) (lf 15503646887) (lf 15503646887)) (node (lf 5033746499) (lf 1117019159478976584) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 7453340364479616499720) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 119856969080856) (lf 972888576495386698) (lf 5436088337)) (node (lf 7449485359) (lf 8412535051706494795828) (lf 7449485359) (lf 7449485359)) (node (lf 120410416439491) (lf 1103496267042521096) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 1071957875780075532) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 8633941017687197483062) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973254165) (lf 134702523875376) (lf 5973254165) (lf 5973254165)) (node (lf 17249018049) (lf 8781559987581718446100) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342749209) (lf 1008900884731887640) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276699) (lf 8634103149472806371386) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181459523) (lf 7305586267904576503816) (lf 7181459523) (lf 7181459523)) (node (lf 3326247) (lf 7969885237237047148570) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 107764488110112) (lf 1138821)) (node (lf 15235080355) (lf 7896044216647034552344) (lf 15235080355) (lf 15235080355)) (node (lf 35738356244511) (lf 8855401031261475225664) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 972852292208558088) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 891813892698193962) (lf 9887652990688889487364)) (node (lf 828759099600830600) (lf 8633913990591875072044) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369543813) (lf 125359359737956) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 123156846141484) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 119858847612980) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 1103478675661520916) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 8781325800401094754324) (lf 7986798647) (lf 7986798647))) (node (node (lf 119309428007049) (lf 1026938371845161046) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091735) (lf 1080983769551077430) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 1103500669115629636) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 7231862349700968775702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 972888576092618784) (lf 1409359877)) (node (lf 12148056227) (lf 123155503448088) (lf 12148056227) (lf 12148056227)) (node (lf 105015911309471) (lf 9150611986836148224064) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 3375481) (lf 8781623053369664536624) (lf 385055)) (node (lf 8633859947400709554314) (lf 1116987273641525292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023109831) (lf 1053967672163516516) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943847) (lf 7231799293808627335180) (lf 16040943847) (lf 16040943847))) (node (node (lf 10268876933) (lf 1080962874132037639) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833297) (lf 1080983769416859700) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434569) (lf 134703328296992) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905775325369) (lf 6272640663966070390804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 131956025982987) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 981890284365807674) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043033) (lf 6493884492663606050824) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 7674737337554715590692) (lf 11074183301)) (node (lf 1368103) (lf 1026943870544150552) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 131956025983048) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355549855972) (lf 7969786148149640167432) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695903) (lf 125353386082315) (lf 1071975470918910040) (lf 1695903)) (node (lf 103915460059277) (lf 1080987067414872108) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101460473106039095364) (lf 1103463281693196296) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 141303419363537) (lf 7305658327697637818380) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615582834835) (lf 1116992772206690358) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 837769591081353270) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 134702523793446) (lf 5839151171) (lf 5839151171)) (node (lf 16577847487) (lf 972878684514615316) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228128799) (lf 1035953265466703883) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 8634040099078023069754) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1576312102153994270) (lf 7674512142180183867400) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244321) (lf 7674737329858134196246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760533807327459983364) (lf 3244383) (lf 909828290939273254) (lf 79791760533807327459983364)) (node (lf 1368229) (lf 8412526040109193527340) (lf 1368229) (lf 1368229)) (node (lf 13624713411) (lf 123159933796438) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458493610) (lf 7969876220142187741192) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 123155503996952) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 837768491569725492) (lf 4228243495) (lf 4228243495)) (node (lf 15906513099) (lf 1103463281961631756) (lf 15906513099) (lf 15906513099)) (node (lf 2007219) (lf 7969903243938975268876) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233367) (lf 117657073008712) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857885867424759956) (lf 123157516714038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1103496269726875696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7674539171474529533974) (lf 3162371) (lf 3162371))) (node (node (lf 1297071879269629968) (lf 9150359763266782461976) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 855787295844221082) (lf 8855473085556978401338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789635) (lf 675614717204676616) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 882795691481792544) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 101166210138144) (lf 286725)) (node (lf 2885984291) (lf 1008905282778464280) (lf 2885984291) (lf 2885984291)) (node (lf 12685107373) (lf 123158187802688) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 7453178234893030866952) (lf 15772442819) (lf 15772442819))) (node (node (lf 684626317392527492) (lf 3375461) (lf 7969876236634862157862) (lf 684626317392527492)) (node (lf 1368201) (lf 7896026213243641315372) (lf 1368201) (lf 1368201)) (node (lf 15235342531) (lf 1117012568717590614) (lf 15235342531) (lf 15235342531)) (node (lf 1941739) (lf 891787499318853640) (lf 1941739) (lf 1941739))) (node (node (lf 1204243) (lf 1035911486507892760) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 8633913994989921583156) (lf 12819243183) (lf 12819243183)) (node (lf 14027366541) (lf 1103478675124649996) (lf 14027366541) (lf 14027366541)) (node (lf 1859763) (lf 6051207677487115059220) (lf 1859763) (lf 1859763))) (node (node (lf 10330573015638421454868) (lf 125353386082376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 30239992635415) (lf 1116992771199664182) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 134703329247300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 792716001010778134) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3391803) (lf 130854232637472) (lf 1335431)) (node (lf 29140078338083) (lf 9150422813661565763608) (lf 29140078338083) (lf 29140078338083)) (node (lf 11732417495893667069982) (lf 1053962172457893952) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 7010501413119470108680) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187981) (lf 3342703) (lf 882806693846089776) (lf 1187981)) (node (lf 90068884478223274941366282) (lf 8486367059599694495788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834058006599) (lf 1035953273251348580) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143666995246) (lf 7010429357724455305228) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 1116987274648551468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 1080962874132201524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 1103472078725873686) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 101165002129428) (lf 2023655) (lf 2023655))) (node (node (lf 972878684850667656) (lf 1117010364392734806) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802505322647) (lf 1080987068085960758) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 1103500669249847366) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 12148121765) (lf 981902376712192024) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 119861129429064) (lf 12819292319) (lf 12819292319)) (node (lf 135805189808295) (lf 7231889363602151653384) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 3506553) (lf 972885284000301124) (lf 1187975)) (node (lf 26941055131685) (lf 8634040091381441675308) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489704943750) (lf 1080992568462671978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 738667307118886924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1080987067951743028) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1103478676735262756) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812229816) (lf 7453232284685629177876) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684845205) (lf 125359358771207) (lf 12684845205) (lf 12684845205)) (node (lf 136901614297241) (lf 963872580610621498) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354006220952) (lf 7674476113383164837896) (lf 136354006220952) (lf 136354006220952)) (node (lf 3293463) (lf 972878684648833046) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3244369) (lf 936838888755429412) (lf 188423)) (node (lf 10847144907794593103878) (lf 8486529178191163850776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151792) (lf 131956428636232) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1630363545429098538) (lf 909828288926007304) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 774702701744422923) (lf 7969930296323065118788) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 9150611975841031946284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156383641610) (lf 1103475376321282056) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16174948529) (lf 7969759128750899150860) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782210711) (lf 1026922976333217803) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1103500667102363686) (lf 14698569875) (lf 14698569875)) (node (lf 16510730430) (lf 8781532965983954173972) (lf 16510730430) (lf 16510730430))) (node (node (lf 4228112407) (lf 1053968763756265483) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814563866) (lf 1117012566838542394) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17181712600) (lf 675614713043927048) (lf 17181712600) (lf 17181712600)) (node (lf 3227941) (lf 936831192174034966) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 972868784883023904) (lf 286731)) (node (lf 6644097059) (lf 819738699897421848) (lf 6644097059) (lf 6644097059)) (node (lf 1581245) (lf 1080969471201968192) (lf 1581245) (lf 1581245)) (node (lf 195719848542276) (lf 792708304429383688) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 3506533) (lf 7969885243834116915238) (lf 352267)) (node (lf 12416491657) (lf 8486322023603420708908) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 1080987070233444438) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7969930263337716285448) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 810742494416699403) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 981890283963154484) (lf 16040452267) (lf 16040452267)) (node (lf 114362766885004) (lf 1103490769752735756) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 128651921014856) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578662) (lf 8486466144289054965814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 134704671424600) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 891795194289324054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3211583) (lf 936856480001851424) (lf 1597579)) (node (lf 55528894341157) (lf 1008911879848329240) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691405471) (lf 1035951072483262528) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007335) (lf 7969732104954111623176) (lf 15504007335) (lf 15504007335))) (node (node (lf 1417357) (lf 3457393) (lf 7969876242132420296752) (lf 1417357)) (node (lf 129204227498147) (lf 963864884029227052) (lf 129204227498147) (lf 129204227498147)) (node (lf 98530627489893313900199942) (lf 1053968771272491110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 7674512144379207122956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3556941843) (lf 119858847449099) (lf 3556941843) (lf 3556941843)) (node (lf 132503030849709) (lf 8486466143189543338036) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 1103490770423824406) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 972858889278324756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270031589404983306) (lf 15034171531) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076626847213796245654) (lf 8855464076158700388406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 5460866824533992112136) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7969741119849947774998) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 7969786163542802956324) (lf 9463472261)) (node (lf 15369412773) (lf 8855401009271242670104) (lf 15369412773) (lf 15369412773)) (node (lf 175926223028272) (lf 1053959967663112264) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712081639) (lf 765686709752250376) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302667) (lf 3416479) (lf 936857586492899398) (lf 1302667)) (node (lf 1351106279510458404) (lf 1035947772606201900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852103) (lf 9150621013826612281444) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713584) (lf 882782497342226444) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47830836387863) (lf 123157516566535) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 8634112153373526245428) (lf 3691405347) (lf 3691405347)) (node (lf 16174948497) (lf 1103490771363348516) (lf 16174948497) (lf 16174948497)) (node (lf 2007277) (lf 7231889370199221420052) (lf 2007277) (lf 2007277))) (node (node (lf 12617728148) (lf 126458870415371) (lf 12617728148) (lf 12617728148)) (node (lf 12416622745) (lf 1035930175722291258) (lf 12416622745) (lf 12416622745)) (node (lf 14698561738) (lf 666607513789169672) (lf 14698561738) (lf 14698561738)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3473749) (lf 7969759143044550311974) (lf 1237127)) (node (lf 12282290339) (lf 8855491081263790243864) (lf 12282290339) (lf 12282290339)) (node (lf 4765294659) (lf 1117018059967332424) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245323) (lf 1071957875511640072) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 864774695634010123) (lf 7969903275824812474438) (lf 3288473609)) (node (lf 3288719403) (lf 7896026217641687826484) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 1103489669972656136) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 891813890684928012) (lf 811091) (lf 811091))) (node (node (lf 7896026205551489900678) (lf 119859652853771) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347742228) (lf 1008911881861595190) (lf 169328347742228) (lf 169328347742228)) (node (lf 679957) (lf 134702523826218) (lf 679957) (lf 679957)) (node (lf 2105537) (lf 8781541973183208931348) (lf 2105537) (lf 2105537))) (node (node (lf 12819095707) (lf 774702703623634968) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648939) (lf 1080987068354396218) (lf 103916399648939) (lf 103916399648939)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 891809487940616224) (lf 548899)) (node (lf 15235063971) (lf 8633895965198249279512) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 8412679173491640680512) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 891787497707929608) (lf 15906676933) (lf 15906676933))) (node (node (lf 1400971) (lf 3359083) (lf 7305703380186586021930) (lf 1400971)) (node (lf 1515697) (lf 981886984891351084) (lf 1515697) (lf 1515697)) (node (lf 4899512325) (lf 8855464093750886432854) (lf 4899512325) (lf 4899512325)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 119858310512647) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 8633941016587685855284) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1103464382010146836) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7674521155976508391444) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007063) (lf 136348770959432) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957927) (lf 1026940574022533174) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1103490773108179006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 972886377069330464) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 9150449835259330035736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 8486529200181396406336) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 7010510420318724866056) (lf 16577781959) (lf 16577781959))) (node (node (lf 253963) (lf 3424627) (lf 7969903263730184568880) (lf 253963)) (node (lf 129205167055019) (lf 1035922479140896812) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211393151171) (lf 1117021365079048298) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175194343) (lf 675616912067182604) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 1053941277911760948) (lf 10268876947) (lf 10268876947)) (node (lf 11879686289) (lf 1026940573888315444) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 134701314785312) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 6493992585651732906004) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698143899) (lf 126458467762187) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 8855491097756464660534) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 6051162634893771505672) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7969759134248457289750) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 7674728330355460833316) (lf 10000375941)) (node (lf 125905692565637) (lf 1035947771264024600) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421873) (lf 125358956118088) (lf 106115691421873) (lf 106115691421873)) (node (lf 1974501) (lf 7305703361494888349704) (lf 1974501) (lf 1974501))) (node (node (lf 1433735) (lf 9060286475) (lf 972888582535184458) (lf 1433735)) (node (lf 97318390292621) (lf 1026943871886327852) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 9150639029324633423974) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952559) (lf 972854491231813644) (lf 17248952559) (lf 17248952559))) (node (node (lf 84023517546408279848181766) (lf 1053942377423388726) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 9150639001836842729524) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 134701181026340) (lf 712787) (lf 712787)) (node (lf 17249001711) (lf 7674638249566820237332) (lf 17249001711) (lf 17249001711))) (node (node (lf 1302559) (lf 131956428824688) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 1008923976758116410) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102153994270) (lf 7231790284410349322248) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326235) (lf 7969876227838769135638) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 855785095410728998) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 7896017206044386557996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5570617411) (lf 1080992560946430024) (lf 5570617411) (lf 5570617411)) (node (lf 131407411765419) (lf 7674701293364533772296) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 123155503054855) (lf 972891875030270032) (lf 5436219409)) (node (lf 3154468903) (lf 8633895980591412068404) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 1103500665089097736) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 882782499087351820) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 117653516124167) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 8855301946572114755638) (lf 103916265447573) (lf 103916265447573)) (node (lf 565269) (lf 1103486374122078256) (lf 565269) (lf 565269)) (node (lf 17248952545) (lf 936830092662407188) (lf 17248952545) (lf 17248952545))) (node (node (lf 35736342700049) (lf 8412490000317058220056) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015911211163) (lf 8855464078357723643962) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459491) (lf 7453160220494521352200) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 7969903251635556663322) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 108863999754272) (lf 1204357)) (node (lf 12013887651) (lf 981886983549173784) (lf 12013887651) (lf 12013887651)) (node (lf 35738356211759) (lf 9150548936441364922432) (lf 35738356211759) (lf 35738356211759)) (node (lf 56631493189671) (lf 74773099184136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1206973497100812292) (lf 3539307) (lf 972878685991010346) (lf 1206973497100812292)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 125357547602052) (lf 126458871365734) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 1026915282100977708) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 123157382496308) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 134702523645972) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 738671705165398036) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 1035945571099918422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 1117012566570106934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270018969750) (lf 134703328510020) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 972891874627551264) (lf 2483101701)) (node (lf 15369281699) (lf 1026904284635660312) (lf 15369281699) (lf 15369281699)) (node (lf 12819325111) (lf 8634112159970596012096) (lf 12819325111) (lf 12819325111)) (node (lf 127008828350631) (lf 7674593206973476683784) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 3408249) (lf 891817192172601406) (lf 647199)) (node (lf 8633913991695816810634) (lf 981902378054369324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 963883583311200390) (lf 1080989269927788644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 7305586270103599759372) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147957909) (lf 1080962874132037643) (lf 12147957909) (lf 12147957909)) (node (lf 12953460881) (lf 1117012566435889204) (lf 12953460881) (lf 12953460881)) (node (lf 62127843385361) (lf 134703462531104) (lf 62127843385361) (lf 62127843385361)) (node (lf 17249018073) (lf 6494001592850987663380) (lf 17249018073) (lf 17249018073))) (node (node (lf 120409073901723) (lf 131956026204272) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719513) (lf 1008911882130030650) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904298930329) (lf 828739306377019400) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 7969786155846221561878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 30239724199971) (lf 1035951069798907928) (lf 30239724199971) (lf 30239724199971)) (node (lf 141300197695665) (lf 136354072559688) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 792708307516522504) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 126452897726475) (lf 7453376422963449479230) (lf 1695919)) (node (lf 103915728511117) (lf 1117015864433901612) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101460473106039095304) (lf 1103464381204840456) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 141303419363505) (lf 7453232280287582666764) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118207768879251) (lf 102263641669690) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 981886985562439734) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1103486373450989606) (lf 14698602707) (lf 14698602707)) (node (lf 17181884654) (lf 7305793440084505690132) (lf 17181884654) (lf 17181884654))) (node (node (lf 6375612447) (lf 1053967664244621323) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 123159933567034) (lf 1531963) (lf 1531963)) (node (lf 1576312102153994270) (lf 7969660047360073564168) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 936849888703545382) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 8486313016404165951532) (lf 12416589991) (lf 12416589991)) (node (lf 14161584323) (lf 1026940576170016854) (lf 14161584323) (lf 14161584323)) (node (lf 1062978719843958954) (lf 882780300064096264) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1026904286984699928) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 981886985428222004) (lf 7449468967) (lf 7449468967)) (node (lf 14027415693) (lf 1103464381473275916) (lf 14027415693) (lf 14027415693)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 14630322183) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 1026920777310076982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1103500667773452336) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7969687076654419230742) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808763408) (lf 6862999526919656341528) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 855787295844155546) (lf 9150620990736868098106) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789603) (lf 8781325793804024987656) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 891802890870751264) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc8de517b85e603cc22683248ff346a43fc48358ef610348854833906610a2263c073098d20c635887ef8ed61d92234c8811069109617e806903c610948bd87ef117620c2230c4690e9a1182430c83710c11f3646587cca40b0bc4074917b059248128f2c08b01d20b34022809c8fe700648f287f2a3a304240ba8152a24311ec24f42a9a3a20aa288ac09722291ee602a91208bb7228c43f85da84cf01a4133408780da021a061c7b9018506b608581ac8fd7039c3f5523180d20e248d0522f820614bc070522d852e1192915c8450f3548a63e78846a4270f0c1d551a380e2484a0d8c08d0361224e31288b511251ed623a80c323461ed2906c475241946868d080c2a44f0bdc8bd5225830a07ea911c103243921664668858a43b025c18180e08f67019406187b311961e6c03f800722fd0cf619e80e0a347233442c84e4a31b038404981d08f7f46343df48498186468c0aa47b781861ecc3db88cb11761e6c424921d095d13e604c84f8a443026c288521f89ae150290ec00900fd486e1c487c6a43303ec28a521780ca134425852158f1e0272909c63909891ef63de80c2a423030c3d988cb0f3601fa907c06502f60552906c66309d1482e8e48866a4131ecc061520789a215028bfd17f04cd20ce41980c2916b233c45a86f4a40b02743d7c7af0fe547fe03291fe884b0f842125203a392202a900c0ed0103019404051ff807e01ea8fec03b013947ee0bd80ed05e21f1a8d7c06522ed462e22683288f8f01943e388810fe60994009800723151f1e03287a30f8e46ba8d0d1a104d520ce3dc88a310651e0e00c80c30f061e023fec8810ff947e608a91d4909f20dc427478f8f1e030a8fbc7b501851e261f080c30f1206b2894c0c30a8244a43d951f5a3ce114a8f9d1cb03f147c68e487aa854b0f8415251ef811e0a92413c8cf104d47b63e187dca3d721ac41b87b0a3d31ff43d7c8810f5d479e460883c8f1b1e3443551e591021e2a3cac79510e1230646188c08f771eec061486d919e21b28f1c34b06d5209614b83aa8f33113c3cc882484f309e41d551e1a2ce0da28efc34b06d147761a591db87ca476641288d1117a1cda8ebc53101c1475603781f1073a05a210ec34b0439474e15391d181861e0c3fc47f791961fda8e7c0c3234245ea8e6c8bb0fdd472e3ee91c991761e7a8dec0692379471e0bd81f8a38b019c06191a302b108761b4821d07c9470e46888248143022c16680a0a3830da48dfd1670e6d46f601e807aa2d345a439b47a9919a1ea28bcd179064d46ee30891858dea461444351b3811e01a410591b3054e1fb446687f8a34346843f7519d80d246ca3f5c1d90186027c3c7c7b311961e9a3c6c0c30f1e1ef23bfc7eb0fe61dfc3c6879b109a46728dcc7b7018546768ce807ea36f22ec42451b58fe6220442651b38416099a8d8c4750b0612d28d7c07b000a054a8d6c09d064a46ae3d491a9919a20228d3c0990a5a03828d2d1a30185467e8cf80c28f8722ec3e151a38f86468645d87b6a33f1ee489c8152901f1e34407519d801212c28cdc8cb0f7d4666033918ea32f019c01f80ed02f645de03d80c322ee1e6a3e9c8a30fa5461e8c387eaa32b232c3f547cf919a1f3a422c8cb10891e263e78783919a1ed2005c1af0f9e1f4c3c187890f6a2174061800b09c9464e3e988a310b946463f588cb0fb1463e06187b3231b1dfc3ec81fa8f8b1f1445187f0a317054c03d91898f7e461e465879aa20f0d2c88388bd230b2344459517d812e45f28c1c093012a07428c0c78d0fe522664678898a2ff1fcc061878d0f7545f618682be838702540e1517b841609920e1c11d038545e6061880722ef232c3d948af851a11aa3c9c793115d456e04a81c290471dac35b87608f2f1e5c411421da2b6209210dc21b043a1c2a8bac40f22991e563ca88c6a2e705941d75171814e14528b7c7150e69454e8a98824a2db0d2c8b5c73922d30dac8b3c8bf1027233c40951618e2245823c8c8c10f2220f4227516588261d528b1c71b0956161a8b0c35506f9457e392870d0eea0f043a34839842a00da3ccc7991071457622883911072206e468881aa2b72344408515986920daa8abc151072122de45b86f4a2ab1c843b047cb8f2a1f2a8a9c8d1117921d64688874902b0ff41ff836305790d0e461881486670d0c19980e0a2a300c4019860aa29f088418782bca29b029c0e8514b8df2445a8a4c30d05750c8e19181f708a5451e18582bca28b1a1c279850ca2870ff4200809704260c3415e42d984260b6415d51418e220f24205837aa27f101c200513d8ede10343aa513b909644e645187c4a26f130489ac62d0c6e1c2a899c40506ae0dea10bc0d301b200da10ac215042e1c2a2cdc72d0b3601cc29984c0a26301cc29984bea25f046c2b4512d8a32150a43cc8cb10f144ae38687210e8d44a64658862a24f1c84393865c8b3f167c380859aa24b14bc891c07308f61302890c06d0202021a88fc52f097d091612c8245006d447634a86fb223710543aa51198df6445e2078754a22b0c3c15f511384320aea888c7370c22443e45f8889919e2222886c6fb22171a543aa5109823604940e751078be21bd2882c7170b5e1ce2647c5a7191d440e38c8738a2030c7c36a50ff869a10641f150fd84320c2c13b50fb863e0b3a87cc4ab09b9) (ReplayFast.packedGroup 6 0x4c461e58380a61f0594986c7310b414c2e3bb8754a613102c3aa530788160df2982c4f30ba94c0e414834323c54c062fd8678a5ff13cc2e752fd837a174297dc779068211aa97cc70f2469273e2ff85fd006d0226044876d139d4bde38085ce867b02440478668865f0cbc19e52f5880e1d52044c9cf01124bce2a585e8a3cf1aec35c80e113d315442f449b78d7603824b4d1e708a102264e788df011225a44f489b6a5df0c7c16849e989e6174c97785ce92d325a44f487010b9e26da4f4c9cf0ec61d7c18989e78d8e14c42f4496993ce25a43b1875f0a6a268618986c692d31c0437b87130e521c844d089e90b4e26dc39c85d1117e209c44c8968a5e3201416952ef8e021d8c0f7875f06261afc970c0e113bb15342f449698122023c334866b25ca1a5c37889dd0eca1a443aa92e107da25a2976c2b10cf54bae1a583e8a5d30c3c973c21305794b96048808f25bd4b8e460889aa5c3023404783e8a5bf17c433552dd8e521d9a426c069109a46dc8c092dba372003c133518d8122149442b5175a2ea103c8c652d988f612fa214c3e108514b5e3d488469dd303c407280ef1dd14b5625892d3a45601fa89dc0670b0622ec89d8158a5a3180433c52cfa45601f2856d2cf216a136485652cf899a134c85752cda59a38640728ed2a59b03b40738dc4a5970c2437085310d8d4b2634a8512a58f11340ee91f2a58b0f0c0b852c383ce0e240a952c18abe173a95fc0eb008e027293fc68524fd1fce3f98266a57316440b692b9223d4af605781d0a37b00fc03f46418c1246f231dc63b0c821c2a95dc30706894ae61cc83a3256f121c242870a8f13023c17c8788a56b104c1bd42a9811e0be41f082a8a567461c13352b18a5e1302957c6b90ebd4ab610291ff230e0992955c35506f54aa628e8856a54f164488f52a580de07c4070445d88ba1d52951c72925431db43b1529fa3ba01f236fc309068a1a3436f8754a53b1a1c33f529b88b2112294cc7e304694a5e34186b10cf94a5601d927aa527039401d807aa5231a34947c76b0ea94a363a285caa5171a343aa520f840e0a9c9078238a51311bc25746b38d66038291cc1f100de48e2943c61d09814a160fd9283813e1ea43ed528188fe127a1d3c3a7074a1c2a93fc5fb0cfd49f630c9120a4f7477403d527986960f8a93bc55724b149d61b488131076113a939c15522721e1a938c6e50dc61d52937c7df03f549b63a285c6a4d715fc8f6c1fb23da0552934c58302b11bd641686f4a4cf00c412d5255a4aa1122932c67f0bf6182412d526387be1122930c21504b5497e8e4807ea4bb14dc891525b8e221c341ee52598f16204292bc4490e524956189875ea4a711bc258525183e2493e08a816885cb14dc07042e185ca1d4c170524d8d0e1d52925c031023e0df412d52498c32127a923c3df08961122922d1c900f5490e0ec803d23e51e5e3cb86f4a4831a24173522fa31201ea23fc48108fe1c2a90fc1e510ad44ae3b4912aa42f1db490ac7290ebd483e3f387faa41b0bc4904c0e9008a0b348d652058f5202828fec37923f701740a251dd8f3a47463d4809ea36b164426251b38f5202721d8d1cd04c90ea61d48703076146c68da84b0a33307948cc400b8122002a8d6c08b235946860459204a32f022c90a517f80d245fa8c5c069234144de38c91dc91a301cc89b477f80d61dfa467c1db232d166e2cd859c854b023c15248cd81e2487a465c2f32315230e048920c9177148c8d848b983b6474245bc073245d22ce0ed920e9163076c8fd48a78a36485a452c08b23f9228e17b91b280ff019403f407b80ca01ea03ec06500f909960348264854f023c15341af811a06ba0d9c08d036512ce03584b2896301ac258409d81160272257c06b095d12d603584b484d301a4134426d80d209b2135c06904d50566033815882ab019c0aa415780ce055a0a9c06702a5139604884e489cf0244273409f8116027a051c08b014513a604884e89117230c45b481f9186207a442c8c311151ffe46787fe8f0b22ec3c247e791761f9a42bc8cb24111df6465877c9087232c42b484190862102416c843105920664218818900b210c4024877910a21da438c88510e121564428854913b22c444e489591622252429c8b110a52236458888c8f1723443c5489791a2225a41bc837114d220e41b888290d720dc4354881910222923f4c8810fd121fe451887e8fbf228c3ef4781919a1e023f2c8cd0fc91bd645c86f48f1722cc37a40198f1600623c3c78700311e163c280188f031e0400c477d8efa00628f9c0ed00ca47ca91fc06503b203bc0c0803d23e5489e0349226835b07640d651a38a5e468a8a7c097229d451e04b9146a293025c8a442d9812e0b6288fc073223d0dfe388837e84ef01c413b42c3812e0b0a15dc09705750af604b82bc857f025c15f5113812e444a160c0970581130603984c082d301bc0b4416f80de05ba0b8c06f02e105b6037816c82d701bc0b5461b8e1e186a1bec71106f90e06388838086f71c441bd47478e1a1d1a261c0730985131603984c4897f01cc25f51f9831e47e2899c711226544c62419130a1fb01c487e523d8a121d5291dc76d0ea948e618991d68f3f1e7c45d92378fba07ea91ac6910ea948ce08a8144a3e747cc03d41ad811a06b28dec607006d200e4588802a353)) (q (ReplayFast.packedGroup 6 0x2614039806d0052006c32c88f928ce3a14264849f1cf9519e039806f09a23f7c0bd9036a8cb47fc3cd826310ad515ea2b946387b644aaa30c725077650d293ac34924e9517e039807100da133c26d8e3aa87b49641b45433a8660f6ca1e545da63e4ceaa2dc07300da3a543108e84a87b50f4a1980d9018e01cc038806f00da0a5c14886530cb6154ca2b8e8f1fca42448789065207e42e40bd898505e2234c48284a9119d515ea2b88f8a0073e8c717817b2005516647c899b0b5a2612a2bc5b31309193e06c80c70c9e154aa2ac6870d8d514e7e3817b20455146735817d1be15136793944d1baa01bc036944f82ea37c2a26c06f1e4e512e0368e10a893009400d841302893c9e793817b03023c3a793cf2702ee3e22a23c26d0f8a0562a22c17b20494f5e06c80c727ad510e9388552a88305dc0bd8f30a67b105499e543f881206f40e7543d8e8a50caa1dc81306d523ae0bd81811e2d23a647491df11d550e6039806f00da3f0c732817b203d50de48288f1095623ca98ed31d06f550d6038806f06aa0ebaa19c0290036196c32c849f01b2031c2a9807300da433c73490c5099a2612a18c06f00da3f14734817b204150be32c849ea7b3036406393d8a85b01c40378435075100263d0884b09a212bc004807ca85746240ab542985e22132a13c2f122fd1dfe3bf8266a2bb07840f1915ca84b1c143848222a847048c08c81cea843101c1fe541f83da50762c8819502d5506e102941985fe099a92fc54124be219a027c04f01f2021a10bc2170981505e29b84c0a82b180434052af8ed64abaa09c10b035d50463958760a6d30bd407491b890bf13a4354888110bd1ff61f082c90ffa06cc002801326d11ff63ea87d30ffa1eb415280070139393620487549c13023c0468e4d07ee38229b4c2ef26d1503e0f0810d02b1503603381e90f75502e245870aa8130bdc136540783ce05629ffc4eb2581326e31080910cc6082c8bf826711461fd419088370d5126fe22392e0937710540e881d5022e456a4d2c9a5242e4a8c3b687150e3226ec2f489a50e26410c2af932d242e4b0429a92a303de0c4c64d85a100e626fa64dc9a5242e14d495183130a9a4a924dfc54d01c126ee189876d173a32c44dd89bf27fd26963b687150e2e1c643898b931346269464d87630ebe11149ffc44727fd501637686eb0ba2173c0d584e307ca4ecc33254038356138c2e95401877a119299fc403267d4ffe36192e0a7fb1ddc2a585eaa7f722fc444860ea7f31adc9fbc7270ebd4c86398870a8c27125499085790dde1bcc30993c906d54c864378873111a206499053f58de20db29f9c49527e317c430753ef87724d129dcc72b086a4ee29f6c55f0b9e4c942d053eba7d6223430886eb0de21cdc8b3836ca7d7205c462836d0dda1cda9f4c4f30a254f9e3988598a7cb1a642f9866485cf105434a80af05cd432e8658e6f099a43529f1ce3520f2133483d53e1910a22b29efc5f10c224c7e98f8890a7bb024c04b869304aa0ba2959d2b300fd208e3938822a7b7105c3b053d98db2154a9eac0d3018a0264049802f003a4f5424f850f0a264f5e3718552a7ab034c062809901261a4432a93aaa7a716e49ce53cb8132025c93f8093005e007434393caa7a31a5c3b253cf917e204c8f153cd8b6a04cc8b553cb893e144a9e4c88d102d4f1e45f8736a78b024c04a81d2a787103c8c153c18a4a4efe35688810f754ef61a191dea087026404a85d29f333e641c49042a7770a8433351578e3e455a9dcc76f0ec54ede315870aa75b10449d653b1881a024c04b93b0a76b0a841f486672767227441553b1866a0b9a9d7c5f10c214eb612382e8a6131c4498453ab8aa614429d4c099012a157c2ea53a7819e0344049809508924e9620781d0a747103c23253a18ea607429cfc71122c94e763918746a7371ac437453998e4616f43ba8746a72f087c110870aa72b023c17787baa72701a4102877ca7230434424538fa65a13e29c6c0910a46215a9c5c2fd03d646e29c4c0e901e636d211ac20504694e1e0a08380a70b197c15e5383a18e135c86c53818a6e13129bfc2130575014e0298086a6fb18549bdd10f0e6d0e560378394a6f3157c97e53778be2184a9bad35f01c202542005373a5c6199a9b8c6cf26df1e4c462496992d2440a9b6c6910cb94b3e96784ae872b01cc2cf438d871a1bb41ca536b85e20bd47a55369859202748f491eea6cf198c274536588f6143a9b1c1e1021a06ca8d5c0eb0d9601148d55361a45e05529afc097061a03829aec6870cf54d6e084810d1d314d66091915aa6af1e043ce535580f61e743d488a49093019c424535380c200da9a8c76d0ebd4d3e301872f0e154d3605482e68ff30bbc19287f923dd4d2e348861aa6930bbc10382c7054d46ae166809d064f46ac193534783da04740b853258a664c928d2c1db234a055a9a2c35508260df29a1c1ef07ee0c34224534187ee452299fc42b06ba0fea99ec0af03a94cee2f78610a67317bc3c551bb8bde46ea99bc5bf0bcd4cd61e99333827e0df2998c24706f54cbe3ba8754a65b157c2e8532b8e1a1dc494553298d061d52993c3d90e8d4c9624184c0a6471dc43aa532186da1bc4309531f90320da298ec7070c354c6e24a860ea63313cc960531786ae100298ac08b011e4bba989c35706fd) (q (ReplayFast.packedGroup 6 0x417473f8f77222d0dde3a2819b00da01c47218cf901ae018c013905d1cfe3ddc3aa837707ba10540e584090706372c15d80472342393a7bbc06d00e2390c17880731d0e035c031802709fa1a5434385091d1a0af46e585211c9e011c16491969d2327344988de100da3ddc7488e6d0992066c73f86170eda188a82ec6170c454166012801b0e22051282bd4490ea941060de835d07f940e60cd86229eef01b44e680731d0d3cce2bd85c6939b24c46f089cd099a135c247807300de3ddc2f090d31fc240e46d4819b02f651243aa84951e653dde039806f004a006ca428fdd0336051481a837901da05ec0ed8f7720b9273649889cd1bc13fb6076807300de13447e181db24923ddc8284f338d2223fa796c0ed00de3f5482b81db1eed3c6e81084d1203d3a4e81584d1205d273603980290036273474990311e363bcc24f4f1b83364092749c5e11d253bce3488622939b2734039806f004a006c0768ef321a63f840cd81db028a0de47bb90609de727342688f1b0bc23bca77bc29721613bce06b80250036009c7798d9f2192066ca2481450eaa0de428486950d0e416477b88e5057a0a5c16682cb21353bce07680290036127c34885070c46066c94a8ef29e3703b403790e91fce076c9248f7720cd2736039806f0052009400d8173139a127c0a2870f0d2245942f08e9302f63f842688fe69d2741042689038939b01bc7ec817b206124c66f0942f13b63fb474985a31e36273438a8735117e204c4368f2d099a172c2d185790de60dac09f89309e5b50bc7498de128e601b47364f1b9d263fb4a178de100da3c6ca398e6c9e4703640638f2c9e3700a400d8f3109a2036406380730ca2154c79194849d2750bc4ed85b100da3a4ca1789db0b623fb42688f1b0052006c24f80d9018e01c432b855313ae424439d88c50c9a1e4c4e686210d993c6e26684d101b2031c03890e7210e3ccc78d85529fdb50bc4ed8de101b2031c039806d215e16c47f68e8521ca135c24a90f1259a27227f6d42f00e601b42e085cb02e6066c73294691fd94da620a891ca15f3784857853b285e276c46d807300de01b4014801b093e16c49b4903f1d0a43447ef82911eda195c14b89d7216a14f417888cf206d4da6014801b093e236c039807100de01b403194730b823994a1c907b1f8615ec80f80f103b6492482891ff0f36195c326919b13ae27340ab853d28c942be6f080290036127c06c80c7285e42bc966c6570aa543b645f881322b142be4ed8073219e51cc2d890f0a07f01cc038908f28be42327b6d05f09b641726f0c0731bc23db278dc6210ca227326f0cde1099a134478d4f778f3e47fa7b2c50703a93cc6326849e9e3701bc7bb8f1b1eca3cc4a2080ed0a0e4a547594f75a31222ca6f0c06d1bc13d9e04580911b5e14046ed447980da01c46e882f108ef0a5c6e9420f841e08343c5438b8c420bfc8dc91b7096a005423c8477238a0e2c1c38f618e6a3d663c588bc9e9f05f42c088f29e9b1c9c3244de380de01b46e681db01b2031c2a980711ba201cc6ec80630dce4f646e98de326d603cc29486211e9a12d4008801510913d3642591b7227246e4006815490ab0b348cb4623804a006c9cf81448c3f1cec2708855118d043e178806323ee1eeca1387812302188c30f810f022209943c58149117a1cd44864f4b811a1faa7a3c07100de41d485790bd1f7e413c27d852905fe42dc04888ce9e7b0bf490d4f3b80de3f940bd903e9e67439c9ec90ec9e5b19442a94f23a85e51ca78ec81306dd3c2e27f8eaa9a470a4479d49238052006c387849f1a45217e06c80c70aa64f649eb892310be2296204927090bf01c47a18f670c420bfc29486c901ae009c4528f6108ea217c32f866305863d3a452c0711e861b9c7a880ef1ece0bfc06b802709fe49c4754841505763d3c164919d0f5e2292491c6e70d9213ec28392710812248c20a8f0a924701c479f8e9f082a01c47a58f4701ae009c15d867d1e7a0b2433189229e1701bc0318f0b1e3a3d647998f751d6a03bc178817b03b602442908f15807645da785c06f00da018c2948f0b259a3cb478a8f551d5a05ec0ed808b00764da2785c62105fe14a406b806f00c6009c048847510be197c33182bd1e163a847a68f23007603940bd81db26d301ec8e49368a9133f040bd901ca90f50bc2e0518d80e601c40378063099a010483d8fc3203e0bfc07681db00f61e6c3ce918d0f52433427f809f1ddd52168679483899a4312924c02900364922a14d429002212d27f6c57b00e601bc8678fc3203e03b4a418fed021a22cc89c87a100f600ec0208eef0a0e430aa41c1c701b2031c2a980731b1249c2a40d09d059242a2a3fc5f127f551f6039806f1f1e05dc795547b89e619e28d2c38905fa4692a3cc57b0b8151de34a80af0a2951d61029426a8e7066c2e5547188ea13929c8c1e1272151b62f7860ea79f4f3c39d54578712467aa19c22f0c29399e036808b012236fc2808e66a85f50cca2b8745130a01cc0368029003651b4732942f28d151b6036802900361344264946ca8df51a473252d5802e001c96a546da85e398aa35c07328d6134426b8f5ea8d701cc0368dd90992375aa26c06f00da51320a4c14d02921e0aa34c4d109ae430aa33d2d7013d185e014801b0c2e127aa31c6930ea9515ea3194572866) (ReplayFast.packedGroup 6 0x3bce779865c9a47066c03780711f52152c36c8fdb0c423c8c48249998e8a1974148934a8e7f1344266845f00de3f548628025003605141bc902f02f63cb222fc73f0c9e266422f499f80de01b40ef81e91bcd11e6038806d1c7e03d4706447783d2418222fc377133e1cfc23b845f0b06149c03684791bba3d9c2838daf1b9e039c7a744798c9e1cfc3a28377133e11dc22f858303d2149c2d18071052e11e469185070a023d247ab8f71012211d41304d2380e2018c7578e9f1d4613ec7568e9b012205ec8b244798a4e117c0f482970b0601c4031808b01ca11e427d82911e0a3cfc7928f371a4605ec8ff946528553c16072803b011601c40318f0502f6459403d8f35240a1e72782c07100c63c848308f1e9a47018c7928f551e6e05ec45d922b23fd11e623c8f5688bf01bc78b85071d2e3c140ef845f052e3c3222fc06f00da3734072803b00e23c24031906105223c1a130c2f101de018c8b291b902e601dc8db810f096a004c13091c488bb117c22e447981ca00ec0388f4900c64184691447786ee267c293873f00de01b42688dcd0b0601b47b3847900de37340f480631eda1e3407b84768f1b1e342a14f6d8a7e3d3e036847900de37340f480631e7339bc3de499f8e7e193c1bb8073133e3d3c7b5807300da37647a9874500de3c4c0f4851d01e201c47a280631eda46e43de91cd10d63f742a186c90cba18741488267040a3ce27eec6191e72233c7954fcf919e3ce27e2c20504c93d4e03880731e8a0bc414b8f529edb01cc04580911d5614047b44f4f8e7e193c4ccc19b20ba1db44cc4f47854243fa3cac7950e753c3e039806f0e0a1bfc2d0499f8e7e193c1bb899f0bc23c3c0cd905c9e1f01cc795806d00e637640378f1302f603b40f485071d5600ec942499f80e61cfc327837700de13ec4cc8f131ed207a429180731332141c755874500da01cc6ec808b00de3c4c0388f4501b2031c2a980630b9617040b9857b22ca1b9c7a94999833651cc3a1905c8e7f01cc39f85071332267c7774e6790e620641b7499f80da01cc73280e528724a524ccc99f0e7e00a400d84fb093e14144e6864f1cce17844cc87550956071c2e9864d1369399e06c80c72599266627d8505139a17843aa905d038e16ec2e98998933f1cfc27d806d06ee01bc7878583033e513447988f5a58223d239fc06d06ee01c40378063133e149c39f8e691f8a41fc0f485832492414ca189021007e03b403d879b108a466c0ab88b3001a0054a3284b48e7f0ddc4cf806d0c9e13446ea8e1101ea1cfc700c76d0bd11cfe0368e1100de37c42c181e91cce149c30b89cd0e7e1d5482e81c702e638040868f3b82aa3a563e48e6f9106177239fc06d00de37c40388e350b46018c39f85cb13b605cc1c591a51cde1d6c730499f80e6433c03680731cca50e47f6901e9337266c73284d92185266e26984cb1cc51ff638b87388c9f0ddc7a7864f0ffa267c4cd909b1f9d266e4cf83950afa266a4cfc07300da0e540378e851d2a37d23fed067072a01cc03787fd133e136c7ee8e958afe266e2f2899a933f01cc81f806f21e242d47ef851d05e20a447b685e5206e236c46747fd872a01c403784d309a242447f290b91e764682327c64f06ee3d3c4cf90bb072a036406b80d5018e01cc038806f0aa63a549ec87fd216a369c7ef908f21e603bc178927103d214ac81b817b1162486c1c190e108aa11241f583ed21463fd404791988ffb4f641ca8e9501b2031c2a980d700de009c26690e524e2217c7a380ef201e4dac03b84150396102415d90130ffa3e4a809c3950b0605ec48a8ed70592404a807c527072a01c40378faf212a403c2c1829105ea23644679048a6d703bc266839500de018c8d08f931fae077c14885071f463b0c01f9060a343149c03181e90b0623648b24f47899a406c1488f46a2cb03bc178885710921e6c002807a9d2b51644cd85ab07b6276a4cfc64f00e60ddc4cf916521a1267e0398377072a01bc03684d32341193e7a78377072a42ec327899f0afa266a4cfc07300de01b49b5464f872a01cc037806d1cba3a146fd852703d2160c46c806d00e239040378dfb00e63a1403193d91d2a516c70e899f01e6193c1c589a6a8831dec2f3536b9bea15fc4cd4f4f86ee0e54039806f00da0a5c9b58e651be239ac0d38f4f1c214dae1ca807300de01b48b290d123433f0c2bf817f034e23ca8b2c39500de01b42698fc70b06069ca2988f2a0cf01cc833916509a6134486c5165a1a2136c86750e99b4a135c6cc4fcf872a01bc0368dfb0b06266a7dbc62128353dfe105917e8ffb01bc0e58ec300e23ebc17880d701aa018c01381c705763dfc7db81d923421ff41c18fcf081e11223cfc79f00f5439e9e48614a1cb27346ce493185ee46721bbc93106ee42ea4bac9ed063e25d2869c0ef00e601c48238edd007e43261669354a1771db42f350b1a1b60a5c85d50af83ce486a84dc76d0bd5419e039806d1cca39ac2678e6890131f94404506185e208141669197013a12a43d58f77a39a099a727c07100da0bc41778e309b6f035c0368027058a0aec7278db7058e36ea748c7191cbf46fc8ac4e4f85920b347114de1859639124e6c02900361c3c24f43779262378403689cd1d2217847368e1f00da0ddc14b8e5e86ef01bc0368dfd03b6066c67c80f306ee)))) (q (q (ReplayFast.packedGroup 6 0x39542648e5a821f01dc22f864f06ee01cc036855b021e348c70b806d1c2a01b431182971c1d188e036806f1ba2379c2c18dcf0e8a178447c88e10eaa0a440e5862310a92386178806d00de379c4cf852700c61d4c28488e109fa4e2430e8e19109a22ea6e8c4c900da386a6dbc08b05e203a43de4d23821e01dca25410f80ee117c327837700e601b40ef810f19d637547328e63099239a44918d231b7e072c3f54d238f62039c023809e924701b40398e6500de37c42c185271cdd043e2ad807708be193c1bb807300da23e40878dd903365124039806d1cf2248c6e1804701ce077c69185e107161d52691c5e90e961452491c1cb1c021fae2f0923c8717035c039806d00c6009c34a868709fa0af47408e490a460bdc8cb82c90596395c1448e2a821f01dc491874b0bd201b41c58509021e36ba1c5c64f03360e2c2bd926c8717117c03b89230e9617a4036838b0a12043c6e0438b8c9e066c22f807706ee156c3f587450b8e009400d814506e2248c3a585e90a4e077c2d180d701aa031c013846f0a961a5434886870a1213f41c582bd03a24b048ad83fb1346239422c834491cb01b403188e50f7a4e240738dbc91cb0bc447249a38a4e213c25a861d11c12666037806d1be613246fc492388be01dc32788f906ee1fac91d491f80da51ac6ee48f980da009400d871119ba066c0a248e3a6de1b32087c64f0e8a039c045864f08be01dc2ad837703be217c29385a300da238c6eb819b05220a5c7148e55040a0114a1384a5021d238e1bb864f08be01dc2ad82910992039c04581df0fd6217c2c1852701ae01b4013829711c633a472d8e250bc208143aa88e10d2a1a1c30e82bd22fe239617b8e4491c7039c045852703be018c1788f3891c31d2c3a785e924e24db242fc06f00da018c6f98db1008e039c14882971bd241846f747eb80de01b43f5885f1b991fae14885830e9a17a429387eb052e13fc0e5806d1ba6376c07980911e9d1fae47082970ea6035c03680271caa38946de841508121fac15d8de091c301b431188551bae217e0cd944890ab1d4c20a87eb922a3c3c30d8495123d188e2048db68ab701dc22f864f06ee01cc038806f00da38ec71a8deb1ba238e429381e90336132471f85e11c1a5124130c06d00e2339406b8063004e1d5414882970d2a1a1c2848e211c660af46dc804d01e6393c42a40778c9e01cc038806f00ee098426b855b20f63d147d5908d1ac6066c94685e1201605ec311875505220a5c28490d320e5188e0cd807100e6105414881cb052e23948238edd059a41ca2adc261008201dc32783770ab61fac31185e110be077c470806f00e63f0c371c0ed0dc5238607685e100e601bc81c86e31e25217e0398f2b203e34fc0cd90568c4701dc327862310be01cc79588dd83364a3242fc07700e6407a311c7eb0ab6098402080770c9e0ddc039862328724f648c690d48c47077c076807300de018c3118f1302f63d4c9ec8f6f0a5601ec3cd938d10ae3da40458f0a8c47066ca3987430c451fae13084d700ee193c03990cf1ed6066c3a28e010b951cfe1c488b08dc705ec3cf455b84c2135c03b83770dc61cfc2ad820b040a035c039802705221a5434382bd20951cfe039806f1e263dac27e8f531ed23cac048852305223f3a371c2610082135c03b845f06ee035c039806f00c6009ca428fc309fa07a48669439203e1a5434380910a4603b415e909d05ee45da369c79b00f5156e32787450336098402080770b460ddc06b807300de009c14882970ab61b8c27e86950d221a1c28482bd0cba0e2c30e86d31f76405c84b90b303d203b417b852322fd1b4e039806f01de0bc413387ed232a46043d4879b00f61b4c7cf80a11d7d1b4ea06817b0a4640ca2adc74b09bb17a42e5438b91c6237439d88bf0d0e226497288e084c301dc22f864f00e6430c7af82611c0201cc0cd806f1fa63a4c0bd88f884c3117c03b807300de3f4c327902b02f614ec8618f5f0336168c26e874510a6243403cc8c50e7501de22f806f099a0e2ca44838b02e61344266845f0e7e0e2c266845f00de01dc788817b1e5101de327855b0bc20e2c03c807702e6133422f83770da6188c32784cd08be0e2c0bd874500e240241bb858303d2149c2d184fd205a024423a829704c24052369c52700e201bc0318fa91f1a077c36985091d7a0a4414b8f9d20c23ee2369c06f00e23ea482c80630eaa072c14b81c71d7a3ee47bd808b05e21faa2adc38b02e6133422f864f251a01bca44438b89a213341bb852708be193c06c80c700e601c403680631a4607a42c1885f290a41e41c5855327b21b9c86590a70c4203bca149164871701c483c858303d2149c2d180630a96156c80e85bb0b7e03b44d188d92342269c1c5873b26de1b4a42fc3770c9e117c26684d11a4601c4491819b1e86217c2dd829723423d42491c64f08be13342688999251a152c39fc73f1ec5217e491885f1ec526661bb864f08be13342688d230b06149c06c80c70ab6154c7b1845f099a13441bb864f1a46160c4798f0f1de626622adc8f303d2168c2dc890d0e7622fc43685790ab63cea779d0590b461d1478287951219348e2d180d9018e01bc7e08d2d1faa3c443a2819b121a348c2a9873b0bc222fc4368ef31e0b066c2d18025003605142e383711e1e1cb42bc85550e15) (ReplayFast.packedGroup 6 0x13346ee8e291b9e141c6eb82972029375e0388507201204248d4879b2336374c8184dcf9c5201dc01e825f02e601c46e78ec9052203947fc8297219240126e7c25f052e38a46ee825f021e01dc7158dcf01ca03bc7654dcf89f605cc6e7803d0212018c7658dd705223fea6e7c03d021246a43cd8dcf1da60a44048847527263b1a6e7d1a91b9e1e72715ce29021e133403b803d04be05cc08480631d9e03946eb82911ff938a66ee810f099a01dc0b9825f00c638a46f08e2a9c8b50bca3c4e2b83b603b401e8173021239149428e2b1ba60a5c7764e3b83b604243df8e3a9c8b03b4283922f1c77374c77b4e2981da377408784cd00ee00f40b9810900e238a47158dd30a0e4222715c0ed245d38a60ed80770212043c0388e2921121efc6e94e2983b601dc084810f00e213ec9428edf1dc6148423a8dd31c0b1f046fac85909c9378e17a88569bbb043c03b817904be05cc7008ddd1bb537860ed80ed021246a4178879b2392466c8ca88b30956129c96d4ddd8e8a03b401e810900f61e6c8cd94791165375e0458dd69bb71334268803d021201cc03880631d2640346ed8ed50116039414890011baf08146eb91ff09464d5a6edcddb052240026edc071201a00f403182050a020a5c81d9019012211d49ab91a89baf081404580e523fe1e6c8cd91952726055425280bd04cd248e2b4870a82f301dc084825f021e01c40bc84d309a205dc4919091052e42e48d4879b2336374c87b492380ee05e40bb810f021204a4037806d0342375c08784d3099a43ac27d85071245375e2c18dd69247043c03b803d09a6097c03890931e0243d4858808b08ea46a43cd9393052241a2479c1a111e505e603b892302f2043a6ecd42f0b62276a0bcc1790b0204a4037806d0342375e03780730b3e23ca491c0770212043c03689231c3a076c6eb851b094e148474781551d161f0427d87a91cfa012c1bb84ff1b91375e491806d00ee04a403781a111a6387412f81db00e201b47208063052e397417880f3231d374614b825e924701b403b81751c39097e03b8129289a01b40378dd11be2097c3e48e1103b6248c736425f80da374403b806f1be2042470881db02aa15ec6eb41538086022c08481db06ee039c3d587a70f861e1442b825f02a5375e036806f1ba237c408780770252067c47985831cd937466e880ed01ca043c2668dd71d9a141c80e4dd79ba203b40398f1a9ba301dc01e807b0f421f7c0378dd11f123f240ef81fa9ba301b403b812900de067c469879b2336043c0848dd1204a374e0f4858302a9374603b81090f36466c3ce803d021e01c403188b31172076c2518583094e1e04841825f10ad373e01e91d09b9b0b3410282f12412028422587ab0fce473411a826506ce0e0c1ee4dc388124c4a6dfc2f101de42ba0d6c31f08a5043e03981ad203e043c14b90169b6f079c79e410f80ee01cc0d6901f021e01cc0378f8f021204a4a3e8071201646a43cd919b258640a43ce87e50f5203bc01e8db7206a36fc8158491013e3b441488fff2726024427f90329b7f01cc283809f1da136de03880732016035c014801b004e14ec26b8e932492127c7ff860d040a08e416282c720220aec9a08d238812073a3cfc18101da00f43cf497583b647ca48fc1db0dc506b6039806f035a076c0ef8fe091f30364063944291bb0ddc452d1f12351117609481d4835b043c03b818101da00f40d682dfa48a1f720d6c10f00ee060407681fa821f01cc036807701ae031c0378cf11cca37d4084810f035a3a1470b817503b605543e187dd114a237474188f901ce03cc6e18e570fd6142422e82df0a960d1247cc06d00e601bc6fa81db02ea07ea46ec06d00e601bc6fa81db021205d40aa87c30fba2372452c06d00e601bc6fa8077021e385c0ed810902ea05543e187dd0f82229474188dd81ea07ea452c0d9018e154c3d4806d00e601bc6fa8e17021201c471d8cf10252035c0318027267a0e2c6e1850709fe39e4740804b08e2193c72488a50575193e047820b0f010e2e021837781ce027a0d6c07300da15d473c806f1bea05e4084837700da01cc6e181291c2e075407381ac86ef01c4039806d1c7601bc6fa85010a0e3a0474180910a320a5c72b82f101ee21240ed8e16821f0ddc3b6810e86ef043c1bb85e8835b01b4039806f1bea076c08480711c76035c06a806303f61f743ed87c30f9e22e496183831ce6115422483df07da06b4702437780da01cc0878e1706ee0e2c2d28e84871701dc036807300de37d40ba853b1cca168c3a284df10a6231439d890d078601b40398e870e8a17840378df503b601c471d8cf112ba0e2473982971cae03cc32787eb0eaa370c021838a8c9f035c06a8455089225d4203892686ef152c087c06d00e6399408783db00da01cc1bb94791d09117e148861a86ef16aca1789da821f15ec039806d28b2170c742407780e601b41bb864f00ee043c47c845f123e23746ec491f80de01b43a288dd1b9a373c2c18de302e6172a22fc0d9021e031c47c855300ee117c1bb807300e201bc036806319d637547328e351be2398c29381e90b0611bc9ec86e72196394431084b5109e36dc6df81cb24e123e603b845f00e601b447c8e651cc6132473448f988be01dc48f810f11ba193a42ac07300da385470d84c91c2d188e2648e3e8ab7)) (q (ReplayFast.packedGroup 6 0x3cc40bc825f0e8a052424781530b46043c03b83b1121a50dc48287150e6a231442984e11bb613ec47a43b180e201b403181771c1a386c28382971b6a383c021938907610dd62e884f884c3089412f8375081223a20a4c17904be1d140a98077029205d407a81db0212171c2bd91ec8293054c0bc825f251a0984087815302f2097c03b84d100da05240248dc0829301b42688db50a02386423a80910a1601c470689cd0e8a0a5c70782f101ee146c084806308f218642e38e0b0af6081446f878102921fb41324479812201b40388e0d052e383c17880f705b61b243bb85430eaa21941488dba85b701b40388e0d00c6197430e829105b6382a23bc7ed04cd0986087807704c2097a1d8cdc1040a0bc405090610f5605341d8426181d6010c268807100da018c9248e0d1c160a5c70f84771c1d054e03b810f04be373c251826102a611e404d853b0c2e144223cc10f00ee097c6e782610946054c29d858508f201b40388e0d03b605cc08491ed00da01c42c18e428b0b01dc087825f1b9e0984251815302e6042403680630b0a386446f809108ea492414b84ab1c16383c024820505e21fca2c2c26102f2188c03b810f04be373c25181530b7e16ec28d81730b46042403688d90b0616143f080911d191f8607a81db0212018c7154585821e01dc08481790b4605cc12f8dcf04c2128c0a9851b0c4616ec2df88d90b0a03d40ed82f105fe0bdc46d87e103f5236e08780f50a3601dc435854311b604a436788ab0ffe0b4499e892691b74dc439a48d981ea076c03188d9134e268c0aa4623821e01dc12f81791b9e098425181530a3605cc2d1810900c6188c2bd85bd11be076c07a815511b6276c4d1c7c3234a21243ee82f103fe23963c8873a91bf146c084806d1c32024414b8e0f01ee0bc447288488c47521c0bc42db840a1fca0a9c8df02e60a5c021807100da054c70681db05b5054e04d806d00c6054c707938905e223940318043011604248e8862282a7010c045810903b6039c0a9837691bf05cc084807100da237c2838dc51b6a36e40488521052e375c6de48df80da386c46f82971cb5237e0ed806d1d1202440388e3f02e6042403180f31b95128e6e888de82a71eac3d487c30c46055406084a302a5237e1308179021e00a400d89a311b616ec24f88d90956193446f49a384c2140427d8dcf04be043c03b806d1346386c7078db50a3603dc472804300da01c470682f100c6465c1668dc09347098428084fb1b9e05cc03b8109021e01c4036806303b6268c6e38db91b7a03d46e5c2f11c55268e0ed817300ee156e02182db81ce4a12130cdcf02f201dc0878dd10ab60b6c13046e58b42170216dc1730dca0b6c08489a308de012c0ed806d09fe377405a8527250a372a6eec07100da018c6ee8e3302a636f26eec1db021201c403680f3250a36e46ebcdd71b95268e0ed807100da38e472a8e7f05e203cc2c1852710910b6e084807100da383470782f11c3e07a42938583109213fc9c44261821e05e46e7855b0dca374412f817300ee0424038806d00c6098416d852108ea268c71c8e151caa39c417881db01e6515a4d1c10900e201b4031804b1346383470992c30f821e041028dc18522382a4d1c04b021201c403680631346394c71992c30f821e0410282911c49268e0ed804b021201c4036806301e6268c71b844d05e637724d1c0f303b60424036806305e246e48cf8785071208141488e2685b701c403680631c3238f472c8e7503b603cc178844d1bb9098608781791b9e156c3728dd102e601dc08480d700e201b4031802704c2386471e8e7b1cb2076c237804b01e60bc431187cf0f521e0432782051c9638b416d93410576381c1ef936285b70b1416d809d1b890b661f582d884c3097c06b80d504c211544d18e289b7701c4036806310b21e04274865f1b76370410582071c413706038806d1c6208147114dbb81ae009c16e82bc93471d443a687531c990986087825f02f2373c2ad86e51ba205cc03b8dbb04c24f5c28942618dca05cc03685e10b7e09840ed88e583d2387a130ce030eaa11d429080d700e201b401392c90d0e0af46e082611c1a383c4708e1e84c3148413084750a4201b4031815311ca372c2c189a29b8301c403680631c7238540a98dc09c071d3c2894dbb8a420424038806d1b761fac67c8ce119ca33a46ebc1e90b0603cc17888489b770364063806d0aa6375c0ed8e031b7603cc67492709c0701c4036927119ca0bc46744dd780da33849384dbb8a42391442446e59b76235404880d9018e01b427f850919e61d543f586e50aa536ee46a809101160364063806d19b6371493884fd0aa636ce2f0875491ab0234045808f01ae01b401388d51b6636ec1f8841505752356046809100da072427f8e068c471f046eb91f68ab7043c6e7806d1ba2156c12f80771c06188c178885501e621540b983d503b6042403188d51bbb37740fc4e0380da373c6e8810f0ab6097c42a844d0896188c17880f303b605cc03b8e09099239c40fd81db021201b403187dd1bba1f0c047808d1172391c7018e4987064d0a704c855089a188c17880f303b605cc084806d00c639dc7048e2b9bba07ea704c44b01ae03540368e091c530f0c2244ddd8fba1f643e188571baf129c0aa462380e201b43118e389b9f097c0b9810f00ee) (q (ReplayFast.packedGroup 6 0x2456046808f25d5243618780e0920b1c0c1fd48ff845e0b4a44fd2e5045e4bc444f48f986ba0eaa47ac92b0d221a1c499893925ca226c442c88527e523ce21a941091d7105ca0848e9880a0fea470c01f0066127a46fd2b725612376971873891b705ec79e48d98daa4dbc39d48d581de1dfa469c709075d232e8c4807c914b060401e92c690bf0d5c20283fc90ab11bc25947f3858e45ea3f3c535061e19dc363477fa5aa1dfa3f0c20b28111ebe2d385570b111e7e7938df11e4e05f4708462388020b548a1437780760dda30fc6150c2f4f843674585840a0bf413244e18e1611fc252c605006d128e23d911e88bf18cca0b445d8cee4e3a22ac219228d0dde0729354864f04748ea42db8d0e181c278867884c30d540a2425f881e05e63b7846482a7015404341498e2a17bc9fd8736821f17bc058cf590e6d0286310941880ef036406b868d28a9018e038806f00ee043c12f814900c602c4269803d099a13447d78fd71fca141c14b8ec31f7e03940a993d91fd218841488fa301421ebca0d415380c60524087807704be01bc05884d3099a3f5c2688fe50a0e04a42f380bd8e9a0752058c06f00da04a466f8dfb099e132c6fc8df30a0a141c14b8db11bde37641ca8dfd0afa02c44d387730eaa0a446f482cd082a2452058c06f00da37ec2db88f280c701bc0368149021e02c40bc80631bce133405e80d9018e510c268806f1f21018e0bc80b100de052412f810f00ee01c4130803d099a13440c080bd00c623e47d68ec1052e0ddc4528fbc80c7133405e80d9018e510c0c080ed09a201bc038806302a63eb428082971fc63ef4048852105e246a43cd885703be3f9a130c07704c205e422e426180da05240378cdf04be043c058817904c2054c14b8def0a1602bc3aa891d0ed6275c18f876f12e10986036806f19be23e20bcc0b10292097c087807701b2031c038806f00da018c0bc848f099a012c4cc8deb1bce0b6c2a9829727b21b246f78dff01e60bc4294862104c2072427f8de51bee07649e0426180da01bc14b8def1bce03cc16d8db10946267c6fe417984be02c4037806d0292043c03b81791bce37cc1308df90a0e13ec6d88df70086148423a837705bb1e9c42184e484c301b40a4806f00e237ac12f810f00ee146c07a82911bd2012410282971bde0bc413082dd1b610986166936882f301bc094803d09a209841488fa11f2223ac07691ff0f361e743d48179232a01bc0388fad040a0bc413384a501423b040e48f7d011a042c9c94261807a01bc06c80c700e2154c36482610a0e11547c28eb7052e0a440728f871f060b34178832701411156283829705224f6422a818101da00f4038806f00f61e6c3ce91950f520ddc75d8fb71d8911560c0803d00e201bc75c8f9711ba3e6a130c0d9018e154c364806f01ae01c47c68fa901da060414b93d91f723f6c17891a90c421e6c3d19195101e4674a0d88cb1f663e7416c8fcc8163052412f810f00ee098422f84cd016202f401e85e100de1d543f585051f1a3f6475e80ed03020fb60ef9284817b01bc4e68d2c8163133401e80d701aa01c403784e1017a02c42c2818103b207740ef8f811fa23ec414883ed08aa11247d283832559161605880bd00de035c06a80711f1a3e147ca85070e8a0a5c14881e503d63adc7c38f831ef23e2c1f6845508920e0c95681731b991386266803d00de01c4031879f1f1a3e147ca8507052e149c75b8f870116039417891f70f520a440508f8288bf0984037806d0292097c087807719be37f44cf845f1b66161446a84e11b611616293806f00da141c0e48df309fe37942378df7021613948c981ae89c301bc0368149021e097c6fe899f0a4e379c03b804301ce128e036806f00e237ac03182971bde0bc48fb87a901420a446f4445f80de01b46fe899f1bce01c46f585050a12217a130c149021e054c30b814904c2043c0a989cd00de01b46fc825f00ee0a5c6f780711bd60a446f482050eda1d5402480f705e2146c014801b05ba36c4166849f014218341d8c7ab0fce08e216ec2db00de01b403181c91bca14040858df71bce11d40ec878285b7035c037806d004e023c045808d1bda36c46f282dd07e20aea130c10f0292054c037825f00ee04a406b80710052006c013803d09a23eb47c888eb01da127c924860d1f4208148ff879b0f3a210c3d487e506ee08e476082c5052e14047de8fe3058e148423a84e9270a3ed20bcc2971f79054e0378999099a13447ea414982a601dc0bc817711a6043c266814904be01c4031826103b603b416d90891bc238ea16dc07702f205dc08781090a4e160c1d8426180e2018c818900903d2149c2c1829722ca40520bcc14902a605e403b810904be043c038806d04c205d43a2928d24da128c2f08e1f19c2385414b8e0d1e1e11bc0258e0f11c20bc43aa88d50a96117c16d44a380ee0524130817510a911e637d86f70b4109860a9817904be4a340a9817904be09843a2890c84c3054c0bc87330b8e052403b8109021e0984264851b0af601b473f81e907633a546e9426182f2168c39d88c510a622fc40984e102a6125447f86910e1e05243b687551e1e098430d414982a605e42d1825f00ee123c0a48745076205d4486861f076203b403b803d02f2097c3a2815302ea076c08485c70af64d821d8c0290036) (ReplayFast.packedGroup 6 0x385663485a51921326e7e390811cd63d74860838902ee284a3cfcf63006605b42fe85c11d9a10247aa86910e1e11043ac875b1c2a073c1fa870b256e1224289850d014e154c28b879f21b643747e390d1210242ac84f90d703d2326a72cc0c71cb13cfe20486911e7e3e4401780330bfa186c14882931f2a069c7cdd34702e2036c40a4f958066110c0b881a69f233b3434884091d063e4404980ad0e061d647ca83fa9f231a447418f91012602b47a18f8a9cb3036472c85530a193e5e2ff823f0c353e5670a80d705663e2a7c8c4090e0a1c242b4861b0372450a7c7c5f30d32199a577c7190e2e2bba1ffc3fd07fe025c7c24f8d812a025c1ff4f8b88123e1401b8f8783723c927b1c4091ea206e47b145ab8b5616bc2db8c488b5728f42d58a489ec710247a88f63036a05aa79fc4091e7d3e161b18365006d3e0e0ea80f903413cfe1ae843f0e563cfc1fd4f818e723df638c871716d53db61ff83fd012e1c0c7b64f7b88621192741ce830a253de62898f7181fa154a7b7c30305793db63b78431102a0ffc7b5c30f0ec13d9e38b871917153d8e1ae843f0e563ca41d94f618e961d827afc3fb13b61c2a7abc76f08621d8a7aac70f0d164a3a7a1c70f06c617fc3854f0d8a6e12fa766c70f0d223932400c409100220f4227841707f6075414f809b05a138f671e88009bfb10ac99f87311d991aee7a186bb1bfa3c327a9d14d01c13d461ae843f07f93d3e14f8f4986ba10fc1fd4f0d95b63c3465e8f3d845e3cf42bb93ea9e8b1a5c3674f4399421a4476e44e18e4e1382786ccc715b6332465e8c310ed237e4117831f1d1e105c93a8ba49d931da47644dfd880637f43b78f0c9d0b0c7c117927486df3a141b74f3f88aa484a79ec22f26fa50cc79dc6ed263d3cde3ff88be9e6b2b547628b9e9e5b1cbc795c6050e153ca622a83fa9e4b10041fe830d05793c8e20b83fe9e43168c39d4f1fa21e1cd278ec5f31e093c6e396870a9d170f0c75c4e339dbe4dda716c4ab02a23f0a712c0f328e9385670a82bc8f231e4439b4905a6f64fc23f7c557190d1aee7808e251c66396427c803508fa1fbc35d82bd0d1a1dac2048e4d120a1bf471693750a9e45c23f7c4f908fa1a343b58e5901321fbc220844301c2153c90c86e89c671a343b592af1c631bdc7264e258d1a1dac7808e590132101c97a8e331c4a38b437b84411c623a2a78bc1331c7538562ff8e149e27018424f4f1186923d8275cc2751d713c3e391870a9e031a347804f0d88622412785c35d267e10ac39283c108aa0eaa784c72507820eaa782c4ab0b563c120dfc1bf0886174438087629e0f0d2493b4f058e72231444a86249e031dac75e4ef7845e3bce2f7871522213bb61a4871d0f153b8e45f881306d21bc48884edfa7920dba76ec409037a174438287092286186c28081d09dab1cbc1d74ed3845e3a3674691029da31ce445f888910264ddc2bb836e9d7b10240de8ebc9d9b11547664ecf8abe1cc40b2859c9d9b0ef447c4ecb8b62440a764c7210ebd3b1e38a87369d8b08bc760c34906d124ae204892a9d7f1224a054c898b4e322275ec5d10df61d5275dc40306ba10ac1fe4eb98e5e23e275bc06f0b413a5618a82e29d27122c3054e8f887e1cac3b14905920a1d8a4c2c06313093a361a491e09d170cbc9a680e09d131ca43854e138a5a154a5b1d1e306d60d245b1440d881a384a743c73b117e204c8f1836b06922d9271dce3b0e713a168b3873a9d0713e429685149d03103470d4e7f8ed237e273ec063132925b6031896c9cf7018c4c74e31880e0aac72c92af0ec613e41f9844308fa4dd40548e309c8f036c06e8e469cf300cc01181449cef51dc18a8e758a76236272cc0291cb139ce38687730ea939c62b080369cdf47d439a4e6586720baa454c8971151396e38c87369cb3036427c4e558eda4fda729c53b0d99393e3b7875e816317cc38a80b09c97454c93c48eb8d2e23aa723c2c3006a13e246ec71511ba4f92722c5b118cd390e38286ff0b3138fe8f0873a9bfb10c46fe4e3d86860dba71dcf1d117d38e601b83651c6f158c3854e33a55e1dac7104e318a9e1452716c4431c4938ae9c18e6a9c531c349914e278eee17a2712c76b1c471d8c710c6f70ea9387e01380d7058537f63b78dfc9c371c349974e198956189270ac2130c35384e19a82ea9c1f1c6c99c4e0d80c21452705d0ed2205382624e82570c35381e24e85148f3f1e7c51e85a51491380e41390fe9bff018c494421984320c2c1614dfd8eca1d8c39387e69bf31c843b14df7866e0baa6f9c89d27c937c6379836a9bdb03c492f4c9b85de326a6f5c1df24d537a60cb92b88f13078c3c442a983c60aa26f3c1152495379607491ac88bb14d422e400981e200226f0c0692715377607692249bb714742ee4dd983d244ea214c2f908511ebe38b87ae8c9f01a43274dd783ca06ca11ac03f04693746075809e9b9f060492142a585f20a92461c521118522ee03588ba9b9b104c9994dcb823a507a6e3c0ef2711371620993349173019c45c48f38ede23ca474c35711d13706342930085b30c3416c4dbd88224f726ddc77327a536e609f93ee9b6b1dac9fc4db187b24e624edc675229d275e3b49154939b0c2c88949a380b2096a4cfc91512cd2666310877e92e306f42e9492b837a24762e887090801))))) (q (q (q (ReplayFast.packedGroup 6 0x3284474829f06ae1c447f68ca31f9a08948999009076e3f341148231063e26a44d685f1172a1c648008737120a107c21088bf119215c4249856d113222d442088d906464b7c1a885190f05402e9bc8fe3087e105c38890011fda328a804cfb714a5400618f8b950e321e427f1d37918413f367f190fa9f4b16ac9bc90089edb210c3d34079911a01e2783cfed19713b467d2873a8b5710242d58f6d037a31f42d58f0708123db40de90090b4e155c7688b951e2217c46504ed18b5610247b681bd1da22cd2788c7191e213c1e21884090e563d8c1df8f289da316ac691c43106ae23a47e68213228116ae2d584091a463c1c8058ed115b632345d2822f0b4e3a32768cf670be238cc1178ac11516169c2ab8f109c673b442b885731c653c1e2d584091e0e3d440de8b349e0f16ac59585571a46169c38b8b450be229ec5799103117e3c1c80088b49a470d8c2048cc915be32445a4822f1a462ea4805c43f0e563d8c1e18f28a0030d1c7a9c1bd1ea53fa639a8fa5a21e4eba2d5c7111fda0d5c7db840906c63e948058c210b8a3d8c7f485ab159631f45ca8a531946054418f9000a0173e94804c363194940067e382971f7d3fb63b58fdf8d1a39327d2c409037a0d5c79280271e17100442f84431faa45349af4d23869217c42ab900086c706941b18fdf19390d8e1b18f0b1fda348c5a28adb174a0d24117945d1e47194c66143639fda32847f68c311fda2b6c204932b198e0c7c0de8d23168a08bc7d28f53174a0d8c79192749a473fb46918ca09e530d7479488f89fdb3fb47ef8fa515962cd47ed8b949fdb10247f6932b1fbe30845658ca3063e3f049f98c549f83224444488411156113c7e086cea00b0d24a1e4f87881200c47c350018e3e49647604fff8f16221c9d74f07966a08bc63e8b951d821c7c7834ffd8e3e0d2492c4ffb815a07527fcc34902660daa7fac7850a4a216c2724fed8eea10241ab83cd115e0dea7f4d34702da00c41b28f249fcf01749334fe58be2199a71ec22f1c7a0b4a7f1d3af100a22427f0c3d708c93f7e3b4870d1c9a10240de8f530e123f762ea850303a13f6e1a48fd9845e4f7a7ebc31f220237ce10b844e86c70d8c1f98df28f3f06f43cf4d2386ae10240de8d229ea73f54204802d1e4a10041fe8027061a110c7a94fd589d6174a3cfc79f06ca21ba3cfc4090f3e3c927e9c44113ae0c3c4744fb1826608bc3094f439e4a10040188f429f434adc2634f43806a15a49cb4df393ae0c3c15e4d23a2860f44899486f839e07443a0c057028906967d08409034a06f41ab914306fe04fc3a0932d13551d060d281bd08120d5c8a18d230d22186c24791331d9a1d041bf81291eaa174c2e8864d09c615547e985791992332c6628df310dd26ae7d88c490b5228f210bc793107d06967668769194a3d0c3878ecd0ed206941ab8409005a3b744d582171fae32943488fd51fa53f5e2aa85571d1231f27eacecd0ed2093c0d24fd386ae0dfc30d8f9b82523e6a7e6c43111d23f3415e4fd18d2e3b227e7c56104893f36187876f0ec93f0e090816c9f831a5c20b89d69f7b15847444fbb80c626427dcc3571f6f0f3c6e64fb58ac21c2a7d9c4e3091e14327d8c5a50b6629227d6c3d725f53eae02d81d29f530c7c367479f804200c43cf4fa58ed23a3a7d0c65903493e6e24787949edb10c47b64f95a2d604a40e74f8b8356073a72cc3d50351085e2ff85fd1f1506960d28217265a2cd40d282171cb24cb46524e59834a085c3268e589f230c7c3c84e59a65a3b742048f511a461a447aa8f830e1e396430d849b1f2939661129143068e3e4222ac49b0c35085e34884091eaa3e0c0d281bd1dba396424d821708aa2cd4652864d0e1e3e567ca8f9b0aaa3a247c28f9f80c626027cdcca10162327a22ac1a50d2210247aa8f83037a3b7472c849b042e123c394870f06ba11541e1870b0aaa3e6c6524eb79d6e29927cdcb351f363e762d885b514793e6e3ca813314a517e69b98736842f1ca438285f9042d3e561a48b949cb306f476e869108123d547c181a50e1e39647cb8f8b0bfa158430d8e89068e32941128f9116693d6638a85f31eb245ba7c8ce3f1e8716c462a4e078d2202b47034edd8d22008c056849d1d053ade2d98c688f2b1e542bc4d238e0e17fc792479f828a348a35dcb490b622c7a270c5b116f9085e0dc80951e86085c75b8f8a834b06943488edd12e10696766869108121c3c3cf849b093a3d543b781a5225e3e0c4c28f851f1600c47c884e10eb20ff40e28b350d763e742884f838126026406280d3275506964c281a508124f14766876f1eaa1e7c2e0849d09363e2c7ca80311f220acc39587270eb21d5c40a83dd09863e6c0da8f8301c22cd435d85391f3b14ec70a8ca519463084565831f11b11aee27186bb1c2a329439d88bf1132328c9f28c9e9f2b10247c28f8b07f61d647c841a58f3e17047ca806d00de51340d288f180c623c27cac409093612749e28ecd1f0a3e2c7c887270eb21d5c26183ff07f606d415981d5014e1404283853901c1115621f872b08aa23e27c8c0310ad23d0a22ac07108aa3cfe7c283fa9c2b385464dc5a70b623122016c095005a3c923cfcecd0ede10247aa86910b8239647c88f3f0066008c2fe8f63028a186c1ee827d051a0a4c7b1803302da17043cf8c9b0b56) (ReplayFast.packedGroup 6 0x3844a278dd4a12b102498550938a7643e2846c2c7089d42261639278a09f025404b84009c3b026470e504d882604fc0ea4ee7882606e409d81d29db33b6484c8eeb0596413a76cced9058e0b347734ed99db20b248264ffd83763ff2839c55f2641405680a93e6a0d30c0c15d506783da05aa6e8c0471ba1418610982c0a0bb0d5c1be4f2f83da04740b44f1983de456a70ec47d006d377e70e8f2f1bbe05ec78c4f938212055270ece1d1bf606047c94e1d82ea05dc70e5059875e0eac0f8816a9f9f1c3c829870f1c6e3f3a823c413208d415e2c19390a0a70d54990504b836e1742823c245206204ec1be503f807a01f281dc3af207304843854e378e6238da81bc67f0d6a0aea81ac13b006d40c61ac835b006d40ae1af902aa05f0e64385415f82be067c0b1915aa05b164c2c6870a82bf057c0cf502b86c200da7eec06922c9307e7ee8c1ea0531cc48b95025815e14421d4c1650751408673583771de1406609f8380a02b172c98785c0a02730d42d88c068233046408d870aa0230d2c1a48b608553082c15440a581c202944dd4ffd8ace174228ac5530a293f762d385b514553d4e9168466948b169c2da8a4c8b5329142d985a918a5307e60f85a9146d3c1e2b889049da716c42da89ee9c6716c42da8a4293e3169c2da89f09bfb16c42d38c4e9a4700a40d28a518b4642ea522ca450b4a294259dc29106fd2b2656485a913f9252e873836892332dd451a8151183506262668188922f018c489442d853e10b2332c6cb0f1910b6271866a870b2bac1178b5286a311ec26142e58be21992016c2e5034900a60168919122e0694016877b005210241c2842d0e121bf43aa8fdd06a110b62168350922f0694016877b122e1bf47ef81a5005a1dec20489170dfa1d5438183470e1200a47ee85f10ef626b421884670ec20c5434b873b117e23143c986cf134a22d42ab8c84923306943bd84090856500248bc1a5005a1dec014840908620fec14f873b117e22649e88fe4870b348c016c029005a0d5c1ae83851e0e0d421c2c02d06ba0d5c1a38029070a245c7ec85f115121c64788856d1209245e2f88af10e32440c400c9050b5722fc2b688b4870b3c1c016423182a23f1a016c23100523d4c1c28801005a0d467698b3a805b20041c2900d1ea6102401685f1034a16ac53c891906a237f22d5c91715e2252c11783510b5638ca48bd103117e222440993f31d8a2c72400c1a50eee3a3a1c2c1a50eee1c447ef43518e524022118cf53046200a41a88b3b1e7a2b421a8c3510e7622fc44493f315610d462f88351034a1db47478b1d15e20d9624a871912090d461178078846300a47a98230869f0d8c1bd4231834a1db41188cb515a2309c18f8f3511b108c61b281a5081200b48088231173a440c45f888927e63172118c5f106ce08c448b891b15121c648818fe9117e241424c84930ada22d41a783510efa4a62118d00d0eda1024118894b1ff908c618f85f10e32440c7f488bf118a231c46488c11002241446c82310f261f2c4208129027e12542b686cf089e22d434b869b0d32105c1c28ded0ec206243938a56a0232db438c8735117e22249f98c049f3f155c6094f63a2023cd629d85e887eb123c0a44365834a10fc9518f6285cb1ddc7ef402980523e7c0d28f3506ba0d5c1b287030e12102490b92a30882110c1fa914d05ca3f862dd90ba85cb3f840b485a11cfa0b927eec409037a3f72805c19b03a93cd61ae83570e124bf465b8b3f0be2321c2ab8f349fc300740a293c49f3f06947cf8f878ee63e1a7cfcf9f0dfa06943b98fdf08120d5c38492fd201610c47f0500b9676309c5688cb518b64016117831f092a3f0430a4f9f86ba0d5c1a3870925fa17c48028abf15123e7c55850059fb217c45948af1163a3e7e2ab871f230a4fca70cc6991c313c1e38492fc935b10c49514617a3d6150a014c6170051184e09986128c2f06943b693791f0e32dc0d2876d1d1e3e1c9bc861715aa2cfc5cf8c5f045e0d2424a89ac8c2f06943b692a31f0e10c490b869726f21c447838c2b15aa317c18f861727e53e1e2dc85e69ebf0f342324f43887610f44e0442f8ee616fc993442d881206f41fe842d085e2706204802d037a3c948a6802701c213ac4b8402980523d4c4e0900d034a1024016900480533d4c0d28f87081200b438687211e8600a47cf8409034a1db438687211ebe1104805500fa30a4cea806c409088606d41fe50058eda10247fed0051f493cd65cf8ffd1e69402e0da8409005a3f8c0d250098eda479c3af500588820fec18787649ebf3d7c3b04f639b723d8a014c1b50eda10243808569005240067f18f6b88823dac1fd4fe38eda3e962f48f958a9a151c0704f3b8be6199a769cb9b1da62b42794cf3b0c213c2e396870b094b180c252407980f218426feca89157e155c78849c9845e17c480249ada63e4dda4d4c43f0e563ca22d5c7170e322e221b1c23d049a00da114c561269d069611481a5193a0d8c11481a513522d0420481bd26f23d446448f670b562e824d4c1a5193a0d5c4e48409037a3c2a2d5c3491f290d8e1148363034a3302114c5ab26f23e941148d231bfa2b2c4d48ca0845316ac9bc8acb04523e942d5937919422cd41178e330dda4f7a4d4cb35172a08bc38c8e32845316ac9bc8acb1f4a16ac9bc900b1fc6)) (q (ReplayFast.packedGroup 6 0xa7c39b88bf0ffe209c87f8a21056244cc4fa822521f511de0898a610d7a18041b2867b053e193452e8f3d13ea0ac451090c5082e49e4414834308ed431635e89aa9d7328f42b888bf100316c439d457191124c6a089c1131002281a089c57113ea439c08948018226193452e8eb90be2284c99b871906922002524c9050ada1e2a089c64d14ba044c9f98a3c88ef230423b49ab8e4e1d9a089c113140e2884448888d1032231423bd1e308e715cc39d41138ae227d40898a1306aa43da089c57113ea10443888a210c9a29742f883650c3a26ac44693f10c220894026837b022644f45174113869a1c6420c8737117e22f44648827116a206c42090ff259611cc1c790c505de082c089847693571c6446287368ae326ac3268a5d0be24d3c51082a10ae24d8437687190e2e284c524934d110e1844112822f140e4d8e20992aaa69b470c9a65361891e193452e85f10ca2298c1b287351fd222fc462822f11321e4c503866b09c6143429d910126af28bc9aac76f26114d3e162865f03493ae621f8eb8a69b0a841f481ab265a294a4d5c64d14ba4fc444688c5110e225c2f8865f269a2884150866b09c6294c9608a4913561ff29a6c2c503494cfe18f86cf089e1a5c9ed43658c9a29743298a650d2a27d43438a610ea628f42d8933f044a08bc503932106ca284a99fc64d14ba1a1c7688a60a67303bc8ff53379cb6284a862c35506ae284c8628a20a193432401b53358d7a3b224b8c4f312e14cce3948762a6632a9c61f82a11781482622682f32411480e90191fea65f4fcc2d88f1ea64f1b6c3f353238fda1ea48f25321876e4aaa98fc2fd04d526662948998a627039403f530f83ba03d43de5301861e0b0a97dc52f09894bc687f84190f314bb63b790e10ec546768ce86d48763011416683b123c920363ef880ca5bf51440c2817b1f8d37be6f7818502f63efa6f7cdef02fa397296dc10d02a90b7e9cb82ba84030b7c10052d590d61502967d3972291480e9018324a59b00ec03e52cb869a0f92964c7cf0fb51fe610382c70ff14ae60ba8ea4a53318741028266a52b1dcc2f55067823a419a947c05102894a360b7816d01924a1600f8086a4ef14cc24184c6a4db0044935c01722fd47ae34291eaa4d314ac357464f80ce01a41c944778c9e11da933c04f0539497e3e187850aba3e4a92cc11502d9492e0f8816e9e5304cca1d4ee39dc61bac7944ee39dc61cda924d031006e04e41be52459e5e1682921c7090e06167291ec5b513e92b264f88ac890f7175c0d787cf10f548be3438e1aa45b1b349f0860ea433102c90c5225845a477a90dc3b522c148661da92aaa2f717c4446889d22f61842908c0611c39235617888d4856f0adc15581a4a40b019490851f58a4211d425751f1821607640d742bf857e0aec11086789bbb077c6ee51ed83d249a28f5c5fb0cf5479e1df942ca3c31ac433d51d18b8a377a860d081071243028e5c0ef00fd46c638b916ca2e718048b951ad8e024bf2131c2630c4d39b67e494451cd90ff60de840907f9446e29482052235036606c80d70d121a3c36351a98aae161a0fcc0ed03f2472c03e51a587aa069a8d0c2252675467e394807300de157c2d0519da6de1cda8ccc07100de1c1c37f83aea3270d2c3c5518d8b0600228c4c76b28210e3e1a68419071d45ee7f28225053e0b8a8b9c68925d910a60f18428a1d705d48754f7b8ede3dea8b3c0af259140662099018a2cb1dec2f44e098d2a38228aec68727d145563b9933692af1da44ab505d880a41723a3c7250ee60f1c3a3514f80d251928a6c067233d451e0ec915ca23718848d880a0a1d7076c7c9509589ae010403e4fd78fe21e846fcc07b000e099a004c17b0012134489c88b3002a00149674bb9811a4e425bac1911e5d256684a81a4865b0cec19680e08b5b16b470049578e421d7c1898df88b5b1db42a58bb70b5a255c5ba8df9082e14ec7eb8a910d2a105473949578b5a15342a3895912ae438473f45ada1d6446c5c8854b176e15342a3853b0eda25644ab8bb9220a23143c986d5062a16b487090f3881e119a2d6cbb9176e2e0c5c89105118a1e4c45f88130b5a05cc5ba90f322020d9c54883dd0d2a44ec8f18b6525ea45062e38d8ea27704a499e511b92b2255c951921706263e540f7932d1735444e0288086906f1ef441b86aea1ef104499850f58e4e1b143b050eba1d62dd485d8a170b7e43d45dc50eba1d60f5450b50eba1d63804889895912ae446c87b51138eda25644ab9113223710e421b8f94a2271184885d2cb0ec943de39392a0a1d7285c8758bb916ea42ec87ace010a76285c3b685a30b762e4438b8735118a1e4c2a58bb722022a4434a90f5082a36ca87ac6f70ebe1a5c36650f3976e2bdc38891011522104488550eb8eda43aa876c4110ea943ae39087478b7e1d1a873c247226526de34a911a8d731ae44db50e589d6173a870c439086e03827bdc4031ef5436e33d89cd0c91434e04980990a25432e04a80990ba90eb61d6827b076543268158e36a18b1064227426f8bfe08fc1378222a1871f3c3ce46438c861c2a858c40f03a913862708ba8a15f07540e8811723f5427602f814483a706ec09b81d287ff00dc0dc83fea08f15842464fb58e623ed212cc259208d42662f993ba859f0a8416750978b4e16c46014dd59e4e) (q (ReplayFast.packedGroup 6 0x1cfc74b8e9b01da07b474c808d1d664fec74f82fd00d2075c0b991b51d4a1d14a468eab0a4e030c3ef82971d4611340fe473f8e7e528e0bd8e9a8e7f4fec74f838905fa3a6c076873f255a528aa52c28d1d39528e74e94a1851a3a8aa4fc6e10aa552760f8949b9d3605ec74b5499a72e0b0a46dc8db1d35525e2919495a64a3ab2a49c0ef291d50c6a188ea690ab21547545491a36a523e9db8dae9e673ccc8daceb1030a3a6a799ce9b1d4a3ccc8b0c2851d3d3cce06e817328d605ec74b8ea50e8a523475580ed03ae01940f88ea7060207b474c808d237247348db91b51e66458425a548d8b22171a8dac61d0c4246d4755547d81de51f2a45c2f528f9522613f8ea4a90f14dc263548583e205c2a40c03f28b151f61408ea285070a0c75254799d461ab614b8ea484db3ad436580df0d59004e0f380670712511c8dc91c5239a004c1365447801a003ca2346ad89761ab2a13c08f0416509aa07c26d0f8a503aa39ceb528d714ac7595039823e40e2a33c1031d5e519628e8eb2a48f05cc0bd920382d23a5a8f7c2ef058e480c92391eea89715ec2c1944aa8bf0614040545b85861a2489e529ba5363a92a2ccea504f63a72a2bc65f05850a3e1478e9ca8ab004c133532780da03fc070522383ba0bcc42b51878fce4c9c36c810482c3023c17c91b882bb05740b08f89832e3a920aec19502b9068617882f71d46488c750415d8342057475741a182ca06820b0c1a9073e058474f41a18a36146428f8eab1d5a3ad4319927682c336bc0b28173070602d428b8eb119fa06a41d18399073a3a9c0ae8eaf0a36136c75580811f421e6c30e945482bb05940ae81611f1204040d04f8982ca0584037817307063ac467e8f891b5e06a41cf83a307323a7c8c38eab256e447aa2ad195263d461e05a80c10a2e134c29085291d5a3ad404c80e1061e3a841058265230e0202a29c483223d5146752839f1d3d4d4e23f93529f9b0bc428d806b01ee033429a8eb31d5a024474d81df10ae218c7e684c9099e3aa4758819d02a5513e0ca8eb0a89705c474b54458a4e3acaa21c0f100fd50f675182951d4950ee1cf8ea4a8673e84755543187363a92a16c0690f7a45fc430801709d11a9e1f980cd05b20c3416a8623068a197c35f86c90d4e3ad27bfc08f1efd50ae7509429a6863a62369c26b2316465400186d2a83f5054a045419802e02820cec19d1d49505607b82ff09a22662a05c4fb1d514d06178806922fe1eeca3a91790406082c4408e9d058a3a8435482d92682452432f83f31e4950266d7828f851e3a92959c003001e4acaa00c27b1d494fee1428ea4a7f33a940c9c193032e36bc2698eb0a7df3a6c0ef8eb2a7d7028475553b785363a92356c3010a3e12fc260857b0c3a3acc0f586ad1bb621fc4504f8983263a922eec57b1d6614ac0f585dc9d6f03dc28f86cb0a8518c631893b68b1f3e7475b458b8b1e162c385417fa04638440bf8f88a38f03b48e353e9a47a2b7a9f3c5970e154f863b59332a6db4db46d653dd83c24f6e3e981ae91fb016c47e53d988fa127a9ebc015095d4f4e5798a8b045e2e829e0c10122254b1602f9232834306a496281a0a7770a849d6c31f25e1454e881915321fd4eae04980972759241e2da8906920716d448153998d2a4bd2915c03b24564c4a9c9c099012e50529c8c2a125e14c5e3488f82a27f025c04a835d227d4c26a408eee8ef31de49845229812e02542029316917722ec9148dd6a7174c949588510a43b091c80c4f2b8e4e3caa70fc2e905d6387c90e4f1f9e3e4fc29c4c097013249fa9c2c411048e0b8a9c1c70f0df21bdc386865d050219229bec4d11a9d4dee2768678a6ef1c3c38682750cb94dce324865ca6df04240f48154a6db13446d3536b81e203bc6be51bf8e3246fc76053698de20da275dc1bd1d754d8691591f4a30b46143075357845e51729a7c28108c54d3626c84db1b354cde17f82f11b054766102917385e2099a8b0c01704cd439e3ce90958f520e2a7e6c51b0a813e2e1488cea9d73519c8fa4e4b81e24252701c6fd0ea20344827844894c71ae490b4a4b8dee1d243af48fd8e1e448247dc5b514c523de05381d4906f16d452545f986960a841f4441f8d12180433d43658be61a642fc41138e4e23f453086bd022628bc41b874d0ebd044e53086bd0c3a193452e865114c6044c3298a6506ca180433d829f083e27d48b98a210e4e1dbc1de83c90ec2281c20b8e4b266d20de47e8a610d7a18743268a5d0ca2298c089865314ca0d94300867b053e107c4fa9173144223dc1db88371426380c41d48f78c9a29743298a65140e23dc45f87370dd63ae247bc8fd14c21af430e864d14ba194453181130ca629941b286010cf60a7c20f89f522e628841a58813104e478c1f481291f1520de1db824714263a5438c91d8883f23dc47d8f3d140e0edc1e48a13145e1c6418f8737118a23243c98841035a4404367844f03ba03d428f841f106d3a5620c90ff089e0a7c74a48fd8c9a29742f8864d14ba194c75c8a6489130c7c7e041138226194c532447785423f32089c3650e4e23f44c2811314c2180435e867b25a211dc503871121ce284c1aa870b091245843a690faa2c31c44955916100ba084c08c8036a1f71c9c35e875ea1cf11dc50383650226298435e86010cf6194453193570e32) (ReplayFast.packedGroup 6 0x145c27346238a2e041c01885370a6a3aac7598ead1bae11d431142a981823a7c034811d1d32023408f80b9020e00c420b81e30c7a190c32387d30552145c29b85350f7a3aac7598ead10c2375c23a83e10c7e13a2154c6470fa618f4321811d1d32078c20b80c11d3e0234090811f017200c467e82a90c3a18ec75586751d4218bc32f86771d663ab4293942c8ceb078c08383e103650aa631e8643023a3a6404680b903c6030474f80690066047c090872d0f7a218432387d3082e041c0188cfd1d660aa47568dd707c23a8431786750cbe1c2c27484751d56165ca4342a99d320dd4034865f0cee0aa4750472d99fa3acc29385231d563ab4a4388cb27cd191e31e8643023a3a640f180c11d3e01a40468121023e02e401980c31d6633f42938eab0c76505a321c02500560024071920701c214c4757463d823a3a640f1841701823a7c08f80b9020e0094015803100123ad431e80e3240e0384757852f0a5a3aac7598ead0c424f6c450885d24d2230c31fc65f0c5e3a8231eceb5023a3a640f180c11d3e01a404680b90c7e51ac06191b910fe46dc31e857b0c863aac310926b0969190e2bd811d1d32078c0198eb31bb64ac4757463d823a3a6404680b903c6030474f806928d61eec44080331d6618f431084c31d5518f605c92690cbe18f231fc7270c7d18f608e8e9903c6105c0608e9f023e02e4018863c8c7f187475a811d1d32078c20b80c11d3e048408f80b9006233f438586010c7b18bc750946b1efd18be161942105790306a1d8121023e00c467e827701823aac141c63f0c8e1c2a060c121023e00c413b811d1d3202e41418daf28fa0fdc060462389d20cbe1ef9456818333f406082831b5e3ad4294806b011a0cbca40917687ef076474d432f99fa00240b9816f0e5a18bc38540b985da0cbc75a803101720fdc31a827687ef02e4a448ea305e650c2197d48b01710b5634392d083431344a4740c18c7a190a05cc0b305da041c019801f004a00ac01880091d3e0bfc17e82f105ee3ad47538ea31d42068475780b9264e3a6c6d782d507be3e141fb83eb1d321e1415e8623065e3a74363803f1d6603040908e9702f647fc8618dd68183030467e863b1d5613446f647859d663a7c17b8ea105fe3ad433b8ead0cbe0bf475382d507ee3a641ef80c1020e375c3eb886109cd0b5674f82f11d46002401582ed01724c9c6d782fd1d4e009474d80e103423abc17b8ea105fe3ad406080b3006600c467e82c3229219d419d844906c238dc42586bd1d660484a438e97231a3aaa05cce9f05fe3ad429a8ead0a6e3aac23a8eb305ee3a841788ea305fa3a9c05d80b905da041c01886bf057a0b0c16a83df07ee3a7474c82051bae1f443c2803f291d068617f8eb5001214c40d0484b8eba19d4385445d8a3a002467e839d23aa05bc08f85630af616442c98eab0e16134422e8ead23ea212c43f85de88bb47540198009073a05bc193845d1d46232c75a82ff04fe3a7a465c5350ce64e3a22ec2f505de3ad422e8ea08e7f0bfc2c18621281d067618491d68013523c0ce873f1d5e481c0048eab27f63a7c06e84db09ae3ac4754912325b21874319857b0b223acc75a8e97292e3ccc17f801317723a9c0f78e98833b1cfc75794650e7e3abc9038fdd1d36232c6d792311d4e07c40f78e9726b63acca48819d1bd63ac20cec8cb1b5e06744658daf0e7e3abc9038fdd26ca4fec74f81d70192014c74e9475287952469b2873f1d5e481c9fd8e9f03ae03240b992b900a60a5474e94751d4548c639f8eaf240e3f744658daf26ca3a6c0048eab27f63a7c03481d701ba032417e80c30fbe48c474b949d03fe05cca488591097e008c043549d889a50f2918d3fb1d3e1cfc757920726ca075c17e9230a6cb1cfc757920700123aac9fd8e9f01ba024404680b91d5a3a6424181ed03de3a5c7538013258715ec25f48cb9d361cfc757920727f63a7c9b2808d0006003474c81ed03de3a5c753817b11964b0a9b2c73f1d5e481c7ee93fb1d3e075c3d982fd1d4e07c40f7949d1d2e3a649ad808127ba1e82903c0f1291d3f7630e80091d561cfc06e84c1264a4d920b1d1231d51002639f8eaf00123a5c74d80f50a3607b474c808d03ae4fec74f806903e23a9c17e885710c6058c9038dae82c74fec74f80690e7e3abc0048e971d3603d428d81ed1d3202340eb81f11d4e0bf48dc91cd236e03240b181951fba021c1c18055251a3aa42bd94a789924a220b1c73f1d5e002474b8eb31d621794a4884cf0afa28f40b18c4880130024a50c5831d653f769fd8e9f0192014c7ee40098e7e3abc74d851b01ea0024a4754978a4e52847554fdd8b0a3a7239fd48f27f63a7c03481d70e7e3a9c0f881ef293a3a6c74b8e9926b63acc076808d1fba3aaca509497227222cc752857b052e128c7518ea905e201048bb54978e7e3a9c759949d03de3a6c0768fdd1d56528474c808d27f63a7c03481d70f4247fc74e94970185528629585231d6a46d47565497a7f63a7c17894a09fbb1cfc75381ef1d32023474d80ed1d6607c474b935b293a4fec74f81d70a4e160c6e98fdd22723a8c3d091ff29491cfe39f9478a36b120c22f473fa36a3a6c07681d7089a07fc8da873f1d2e3a6c07681ed1d32023475993fb1d3e0bf403481d70fb21f7c42b8fd70a4e1874a4b8eaaa36b)))) (q (q (ReplayFast.packedGroup 6 0x3c75580b9004a00ac00483090c86049c0709327020636bc74d8eaf02f6146c82b8eb2824f048c75a80c11d2e0784046800f1d56019c05c85170a6a14c43de8ead1d663abc42784750b0606842574125801e3aac0608e971d463acc2c1949303c202e404680671e72003ca228eaa82474fec74f80c11d2e07840078eab017218842948123024e3a8ca4981250712177c75341278246003c75593fb1d3e030474b8303060e3a84753820b07121cfc7594123801e3aac9fd8e9f0c42030474b8107004a00ac0048123024e038c9039493016a03847578ea3071214b47538ea51d663ab422c92631175049e0078eab0a524fec74f862101823a5c0f0808d00ce02e43dd87bd2302213c09281271d460ccc0508daf002e001c25a815122ed049e0608e9727f63a7c752800f1d5614a40f080b9011a019c3dd91810c420a24a0d8e9c824b003c755852901823a5c0f080b9011a4fec74f86212315048e0078eab0a524fec74f862101823a5c0f0808d01720e0c8c580b5801e3aac0608e97020e0094015800901c6481c0708eaf0a5a3acc6ec8eac801f049426380c11d2e0a3c019802b004a007c0608e9702460e2475380b9024a187405a85df07060024752800f1d4611642248f85116e3abc90380671efe3a849a18e99024e02342b1917f0f7608144408e9d0d4e12fa007c0c11d2e4edc6d781250c3a02e408380332926003c29b8e9b02f63f5c89c8282801f02e4a4980b5024a18747bf8ea101823a5c09183891d4e177c1c18eb506524d04007808d089650a2194c1250c6e18b475a8123070600cc00f8025005600c40048cfd0d963abc88f85631c721124a2d92ce801f524c9a08329001e3ddc40545df860e0c347518ea129263dfa05ad48f01823a5ca5180b5017e145c092861d01823a5c05c8107006612fc2bd85df02a90a0e961815484d73a9c9af8ea0824b00cc26080c11d2e02e4083801f019a145c299852f1d663ab475781e90122481c092884902e6021c0acd4a31b5d0496019857b0985048e0608e970172041c01981230a2e14cc2978eb31d5a3abc0f48091240e47142bd84c302463acc0608e970a2e07a42978eaf240e02e42998ead0122019c3dd91810c3a18e41358e9e8247523c0928ea3006612fc2b1857b0982030474b81071d6607a40ac91392946524c30e80c11d2e02e467e8fd71d3e0a0c32281231d6a3a642958bb88bbf44e47eb84c78c723a7a092c4c71d5e00940158009024a040c0ce9472898f3acc90380330982187425f85630af6030474b80b9020e33f40f4851d238a0234a238e991d3e048c14143f780fe001c132432fa566462a092c0c11d2e041c0198125060a0c1c1818e9f1d4e3a8425f84c10af61874a03830b8f8a1f82092c0c11d2e02e40838033004a00ac0048cfd01c24c9c0718daf1d3605ec0ed914d011a3a64091812511a10aa674b828f83b63a6a0d9d4891d3d030606081b31d6a0c3c75083091d460c4c7538ea5023a3a641f0949305223a743fc844d1d3506ce060828f1d460c0c1828ea11d3e06cc3f682a90c3a24c2154c1b30fda03041478ea3060a3a7c1818ea104164fac06080df006613020d9c11d1d3203041478ea3060e3a9c1818ea107c20aa408387cf03650a3e1478e9f276e36bc032811d1d3203041888ea706163a84a49810728d61e22147d4930552030406f811d1d3202340198eb30a560cbc6d783331d564a1ca49828e8667524c310828fa8ea0a3a197c2a900d2047474c808d017246e48db87bb230200241978eab0c4202848c58017000e0e0c25a91770af605cc0b7432f8182037c090811f006633f446841638f66481430e804102c50aa608e80c387ee3a62060ce9b05523ad4a35811d1d32076419782a91d6a00ac01280090c46038407180c11d3e01a404680b9020e00c4061432f865e3aac3118033250d0cbe1978ead05523ad401580250012188c07080e301823a7c034811d1d32023409080b9006618842948e9b03b21eec44083750cbe1aba197c2a91d6a00ac01280090c46038407180c11d3e01a408e8e99011a02e408380310a4a0ccc75586211d360764061c0c30f763dfc3e988811d663a846eb832f0d5d0cce3118121023e00cc67e8333226a131a199c2a91d6a149401580250012188c07080e301823a7c034811d1d32023405c857b1d66079479c42a980560094004862301c2038c1548ea701823a7c034811d1d320234090811f0172041c019803119fa1d743858eb303ca18f47568523271a030c3dd87bd100e1f4c43f918110c2375c2ef83df0af618fc1618ea11efe489c30e83830d8e1124364844b06660ca4751463f8cbe1804274948708ea3aaa31ec67306e918ee1ce8ea48c47030474f863d0c463a8428b8069023a3a6404680b90c7e3aac29985371d663ab475a81e50cc61ef4430863a8c7f030474f863d0c463a8428b8069023a3a6404680b90c7e3ad429a8eb31d5a07943da463f8a2e047474c80b91d6618840f28f7e8c7b4edc6d780ef28f1188e9f7851701823a7c034811d1d32023405c801f01861eec8dc87bd0fa646048db88610c463ad431e85330a5a3aac75786212832145c06684b1114e133c6d7944f010d18f608e8e99011a02e428b80c11d3e01a406187d3020e00c431e82c307be375c759463d9d5a145c04680b900d21ef4430865f0c77) (ReplayFast.packedGroup 6 0x3a7c1789493276e36bc032812501863aac2998ead01221ef4441800d1d5e376c75941c1801a3abc09280c31d5651e49fd8e9f05e24edc6d7949300ca023c7bf93952372187444091c902c63aa423d9325282e3ab475a86630d961aaa0b1c04109ae510a006c00d01863aac2978073276e36bca3c93fb1d3e524c004816305524d7c750826b0c3a449475480410382216c8e491cd00f60a3c91341c181863aac297826b0c3a130423681c11d5a3ad4004807302c60aa49af8ea10cc60494274426b83823ab475a80c31d5614bc004807302c60aa49af8ea10cc64fec74f812512621fb442c84e682c70704756809101863aac297812500e651e49fd8e9f05e2524c00481631efe001c1354163a8f24fec74f82f1292607047568091276e36bc032812501863aac29781630c3a449497d81071d523ac40208591293645da003c12528f24fec74f82f1276e36bca498065001e00248bf918b000e0e0c1c4917707ee3a5a154c3a11d4d07060618eab264a187475a81c11d4e030c7559131024a51e4a4993fb1d3e0bc42bd80131d2e1654241852f276e36bc67e88d105523f5c43f85dc8553003c004817302d20e6475241c181863aac241852f024a01cc9db8daf28f24fec74f949300124d7c750911f264a187427d8931284e3aa48ca80410f36472c26c8eb10b220aa20d0c6332701030e0078009018602fc0d081c10af605ac0ae8170851f0e0c007800902e6053490140c3a7de4fec74f80c31d5e082ca3c82f1276e36bca49800f001206840e0857b02e205ac1c181730da5082e310820a83830704290828f1d5907060618eaf28f24fec74f82f129260704105428f81863abc9db8daf051e1334a05428f81863abca3c93fb1d3e0bc49db8daf2926266410541a181863abc0d0820b801a3ad20d0d47927f63a7c74b82f1292614a4a5081c081871284a3c93fb1d3e0bc49db8daf29260024a0a81a109a2146c75a80c31d42025c18780e100de3a5c14788d700ca215c8dc92050f6e1e6c8e680070102054413240c3a7f63a7c9db8daf28f2505475a84a10342188c753831304160a3c74b92a5012a030a105d3fb1d3e082c047851b276e36bc268947905e2524c032800f0012215c8dc87b70f3647342bd808104ca05cc0a885de8c474fec74f820b011e146c9db8daf09a251e4178949300ca003c00493ef10ae46e43db879b239a15ec040826502e60e242efc16b1d2d151641a8552898f1344a214487a48e3a6a1fbc17302d10e6e28d84c924a506867558e9f03423a741cd8eb5282a523a0d0c2f100d6481c28b800f0012507c75a85351d5a3acc048847503420e5c3dd8857237246043cd91b7095e512c1c183f728110e6e17885351d5a3acc0d08091240e145c7e68daf007e48141cbc1df1d350c2e13d8e9d0f46203c3cd87f706163a9c1cb8e97073e0e6a1d0c1dd1d350e5e3cd87f706163a9c13d8e9d0f46203c8cd80cd19fa079c1cd838307420e5c0ab857b0b0250ca1cdd0fd1d421fcc74d430b819609ec74e80e300120e6c13b90fd040647bc750429581c601fa0cec47b29261514365845f1d69041e26984d91d56449475440698bf6186a006c5310db21ab475194931d4a3a6c03480cb020236bc03282851d3e0bc41488e9d001a3ac40c28295033a0204363879b0cbe1fdc9a48ea1230e3ab40838eb2801b04046d78e9d007e0bc40658e9b29261b64298800f001233f43a2812506663aac185800d0c3a01fc363865d0f36197c2fd87f706524d2474b8ea1119e461c0488eac866718cc891845f0d8e197424386850c3500363a282f12926003c0048cfd0616187425586c70cba17ec1948e9702f6233c8ff800d1ee90ca60cb816b02d216342c9902e861708141789493001e002413391950f3647fc0b9817b248e3a5c1ce816b1d4e15ec0ee8122833b18cc755861d00d204046d786ad1d4614c475282851d3e0a5446a8125a92e3aca034cea522c21ab47518ea51d36524c36c800900d20bc414d82911b5e3a7410281251d62061495691ff07061e6c3d087f7232a1f7c13383290616187475391ef1d663a8408387e71d59049601f82f11d36524c75981df024a1b8c74b41258db214c4034800f001233f4037819702d205ac0ce83990b1a3a84318830f02490c2e0c2830a8653524c1898ea706170774060429589b2134c7548eab0c66448a144c61d09f621520cec08f001e00240b48eb30706525c0ef91ce824f11ec22f41258d8e4f2c070410783be4e32060c44d03fd00ae081819c801f003c755944500563aca05cd3430ede4fda015c02b016b4fec74f402b824a3a8c0078eab024e3ad4310810701823a5c004802b017202d41c1838925363a9a083c00f1d56030474b810706060c1c7508ea707120c2c8f6402b805606e474c40b9801e3aac0938eb50c42030474b81e90b0602e40914127824a3a8c184812705123a6a093c02b1d3200cc018808f01223a840938eac8513049475183090c86030474b81e9001e3aac2c180b9020e21240bd92b9052a36ba092c125291d0a0e33b9300838318840914125a926030474b81e9001e3aac2c1802b1d3202e401980310246188475a8125011e02447508ead061e049e29a86770586070427c412581823a5c05c81e9001e3aac2c1810729462122091c84d24da12d2015c12502463ad40608e97011a)) (q (ReplayFast.packedGroup 6 0x5745658715193e1c645ca864d193a1c5c63e8c5504ea1bac79e8b3506aa0edc13f8a530b6e01e411292b482bb0a3c38a8c9f02ba1c645ca864d193a315421f8bdf082e1bb415483e3053e107c650830b107622249f9430b851e057438c8b9511e630841c48b350e2a327c3268c9d087e2f7c77182250dda105c15483e3053e113c18a80af05c10aa61478719172a0e2459a843f17be20a41a1913b23c50a3e0ae871326a10a2620a81ce84ff0d541dc902882bb1a5c144828f0d8a1b0c35b827f0552328462a830b065e1d2c3a6876f184205744628800861726bc38c8b95130a1bb43758447086a038461083a1062a0c7c565864d193a02a41c48b3527be0894170829f0cce227418543a18e322e5421a8c21082e37cc36743978d2a06721c4c411048e4c82197c28f0d6e09fc1548717266631f213cc40b06aa48641da827908c50c2e462881708e60daa129c2531b8505763c986cf062a0c7c565917b02b90aa634b8e010a761b3445688c11e4242ea147c2890e2e1c5464f8c810eda4a8c18989e70e2a1c645cc871719021db49518447136a26e44f48a6285131c5c38a87190d7a1b0435f89b91732327c4da8c810eda26fc951427f934a328a13dc74b0ea6118a136c77b274509ae30085fb0cb9086e3ba934f1e11082e3038fb4839b022c17782c922f107062f7922c83670bdc7bf417fa5be05fa0cec71121d9064e34c86cc82e31a4c30d415d8c9a32720acc48f09c6459a0abc3491e5222fc882412589e64a72083c6870d2a0692061c695204902fe28e81eb10ad02de1c488b90f8a4c7a05ac6911ce5005e0f781cc80230c243708344801f03d495440098816486a003c47126cd000e05a8ea500060bc414b8ea2800700449db800f1d5a3a6ca228eab00063a5c6d780091d3e001c3cd919b232a44c4992857b0c3a5154459400f8a463aca003ce9b00123a7c0018e97276e36bc0bd80bf000e041405b8011288a3aac071807b001e00147549125094618742bd8fd7227222ca004d45900063a5c9db8daf02f602fc75180b7000e038c065800923fe1e6c3d187f7101e030c75087f3002e3a9a061c0b700225114755863921f902fe0089467000d02de0088383016e3a7ca3280031d2e001c9db8daf1d5e040c74d88b11d4502de1c194451d5602fc0018e97000e038c9db8daf28023a74a328eaf1d3605ec8ff879b2336055c2bd91a28023004405a4017840e47ba008c0031d2e4edc6d781250f421f7c008844b1d36076c8e34011a76e36bc00481071d3a081400380e30196005c092879b232a09941c180110fee030c75191ef1d42099c0018e97016e4d0c8a781e11d3104960838e9d276e36bc01f80031d2e001c07194a300f5041e1488ea4816f000c74b800701c64edc6d7808f011a02dc7508e991c921f1a061c01700063a5c00380e3276e36bc74d81db0f8e3a941c184590186023c046942a8187000c74b80071d36076c0818eaf01c603349db8daf00ca215c8bb879b000a010404088491d5213442bd92d91d55003e9db8daf0082001c07193b71b5e003c004848700f5005e05a80031d2e3a9c0f3800701c64edc46d8dae8023000c74b93b702b1000e00b8002801b077c6ed4003802206cc3cd800700223a6c0818eaf001a15ec07193b71b5e030c75885911d563acc268851b03be0204001817305fa3a9422e8ea68187136ca2f4011801a4edc6d78ea300223aac2c885950b2e3ac475980170f36218c0618eaf0a3a136c0b1819d1d51030e00380e3018e03149db8daf001e33f474d8185010247fc03d81071d3a00e425d8838802f21e40068eb30af63a6c0ef85d880233a8c0618e9f05e200342bd81250f3621148ca801102ba082c1338017096505769db8105000d0046092879b1d46030c74f82f1001a15ec9db8daf09a23abc10580111d65049675180c31d3e00342bd8eb305e2149c1cb8003800e038c9db8daf00ca048c1058eaf09a2000a061c00f0012030ca1d816880071edc00184c68187003400380cb19fa05940618eab0b2a165c10d863904ed030e0b9800701c64edc6d780c30f3647fca2c40c3801a05cc751857b000e038c9db8daf108a3a940c9819704f604148fa8eb11d3a3ab48ff8289061500462938845000e038c9db8daf00ca12d4008839710ad0036007800902e25144061800d1d56001c9db812504160412092c0c31d460bc49db8daf001a3aac007800902e205ac0ae800701c64fe43bf40c3801e00240b880c30c763a9a061c007001e00240b8816b02e60e0c07193b71b5e030c74f82fd255a5292061c00f001250ec0b8400d801e00240b58f89001e00240b8816b02ba05cc1c1800701c603349db8daf19fa003475781031d3606a4751839f073a0e8c1cc8e9f1d4e3e8417881dd0c3a1b4a006ceb1001e00240b8816b02ba0e0c00380e3019a4edc6d78cfd09b600347518e9b035209fc1ce83a307323a7c7538fa105fa077430e832e801b4edc29d8007062a0412003d3ef001a3abc09280c31d5651e49fd8e9f05e24edc6d79493000e3aa402084d7240a4acc048861d2929001e0618eab08f607047508097001a3abc0618eab00e651e4004800709824d7c07084bf1d4e0c3c1364007801a3abc09280c31d5651e49fd8e9f292614dc2998eb51d5a1b2c048826b0986187400393411d4d09ae2bd947927f6) (q (ReplayFast.packedGroup 6 0x260499693790abe06ac4af930d11b625126f5c063220637ac4a240d7827e1122013c4490252031c73e806301ae01c4037806d004a006c0138dff028a069c2d18985130216ec4bc8717236245ac4af8347069210240de894503a2100440380af260a0af2701c5bb130937568cf8980889301bc036819f1baa23c2063c0c728c21c940378071075e0d1c03187690e1a1964329898712522634a2e822f136e244a06ac5ef0aae1c6c24a9184818f194c32c865b0ed21c344b680d7018e01c403680631f7625144c689871c060a741a293990cb6031c06b806d00e225b47dd8063128a194c4c68659130e380c14e834522560354039806f0892257c4eb841901b250bc85f8e610b7e36ec6f68f27286d380e112933b112220647608dff048e122448b4deda89239ca6f5c72b2869379e347819c9bb701cc03886010d7a3d326ecc13323c5375e3848567057210026d7c05f1f5533f638583f905bd251e38b8719128d320638f8c5298fb43840bc4bb987aa1a9a5abc27d26e507de18688d2831707dc73780ef03152d5634d853d0d992d3e1d3930c900b32f41508be88bc71d242f142cf900a0b3a417ce4519951f3e7278448800f21640034429a1e21b2c85a43e19f6a43220d8c1e308520f8441787cf03612d163b690f496631c2c2b3c5670aca00da592d1b3108d2c5e39b88bf11320e34163866686cb1c541b24b078e2a0e3257bd1f1218625d2304c6890c120abc33d4a63880e0ac49204a3982ee1ef2505c8b925ae4afa4f4c08d243d2776077806505ea14a48bb49bf81ca26624dcc0c901ba154a4dad16f25c63e3a4d7c5b1156525d601e80ed030201ea4a5c08f05de46e249dc1030aa5028686e905521b24344050908092730ac48f54937876e4d1249ac53b1c0124c639592a0921b1af496848e380c249f2406c0f3064a20340ff48db88324b2a46bc34b27bd0be617e82f920d92356177920e91a71c0c37e87092931232e08f948491871af49ae48159f1a2052263c1d9098d179e36985e691771484a3847bb82061eea45cc51b294d0cbe3b5832e91670664889401182060042458c3cf2439229e0678e0291430394966488380764c4a43fc68323c121de3b6863e838707b40e143ff88120ffa1b0c3612075216e341903690ab1c5c782410f8e2a043a426c01f1bcd1ece38890528b531ecc2d4484b86be3cb241cc77b13b920d689884a30a21208633c867f0a6e2432310c05d1071131e07381fa83c3078496d439b88121054834420b80de025c109811500ba00dc186914903e24b9c1f9924f041605aa050c0a107363bc2050c205014246543cd8045098e39ac991829921550e6e10280a10fea213c310839b218e208428090d69043081405087f510d611d44108eb721552086310941b0fea213c45382991cd520767208e2f1b92483472e445b83de4d7a22bc45708b61d52407c30f0cee4b9a403c70111a520060f593be8ff351bc86747f786361a8436747f3862a14ec36a47a38832129a2f3d3990349162620b91568b0f103c35344df84264c02108c2111689129e1a69156892f09cc13a86c6871b4dc439b42118eda08420a7c1730c45052e0a7814b0f050c8e38794628423179c2d1877716aa24d449b893b071a2d5c2df8e7f12ae16e45928a0b082e2cc42ab85e91f2a075c223843908862bdc58b8b070e3e05441a68391103a208440f8827116a21dc41e90ff04221624191844f05de129c18f87a2871b3cd42f3838d15ee1cac3af86970eee2d542d188e30e750e362f3838d0d2e1c643bb8b550b46238c39a438d8e321ddc5aa85e70b4624d449c8765242e4fdc5988b4f22de231445e88530f26206c43a838d164a12ac87c855709be161c3d7849703d21b3436a82f50d3e03bc8bb438d9662105c38c83830e6605cc0a8924b071a455c379834d0b122c1c310843107ba3f2a118c5af04611f860d5932c8eef1ddc97943fb8bde4c6a13bc27721fa0fea3e3c49f00b6144239fc61127921cfa3e2c69109de126c28947bd811601940728f148f7714c4a4f47b789e61d2c33f87050b9d1ed639590588f6716c42da85a714711e8e04791d28f0b017c24f477f8572088a39fc34b06d91cb676f933a8623401c7d3817b1c6909de18882768ddb0eec9554279886a09e2371c3551f9d1b863c98f448da71a1c72646b7886205e235ac4170ecd01a634280688d670d3445a43b9845e0ee2357c22f1112204c9b486108d5b049438293048d573f949de889a878f0f1c2de939c8d4f0cfc235417d82f605f46e4467583b607ea331c17b12e9191e1a5894a8c8b43849f046438eea102c7af463f8e4e18ee361875e800f14940034631882639ca311c05f1cf2127a2efd2b7097d17760a1813b0949176639387628b2f49543b144e58a4613922b8c2a11f1d046e08d8e708a67199c9d983e289cf0f4487b44c1939e09540b844b38e2240c438544a18d0e51ea243c6f7106911ce01a82bb05820c3c16d446389e64a5a22ec1992781107e1e7901887ef1a24158840705d10ee6444881327ea18421d4c68d2615094e0a1825284931a3c1248e648743050c6e1432f8d621d82185c6b50d650aa6208903106fd09fe205931082bb057438a828f193e1c645ca871718fa09d462a827f0b6e044c1e183a884ff0a3c38a8c9f0c9a327462a86eb0e7615c445f415d851e) (ReplayFast.packedGroup 6 0x26163298c589307067408789818d2a3a02396c27d0f6906760878bc9033a244c62b8c5d180a2c74558834b045e0c7c3968b7b122f106493a472d98aa08bc3a38a3b02663f64396891718b525b6343890c92271c343b489b6833b1da40ce8c5718ba3014558831f12262dec9c88c5b12bf1a1c9cf4913863e1da41aa83bb273e4ad4343822518b60b3e16793ae833b1a543b4819c9117205c44e8fe4821f043c62f4487869a0f8c29988290d2e222c90b8c80821f043c62b895f163a260c79e8c551562121c057891292bf006c4c183c918aa25763d2826d0662251e21c8f9522c9244e00d8912928b1cac13c4943844a107a493c9b71509244e4dd80c901ba4bb2087c10f1792315c62e8c5f180a316c4898b7b02ba24ac58e84131b7228ec2da89271fd124ae1a589050aee45a2494c695015e0ba2493c2252641043e3438c571792317c087891798b21af472a8c54821f043c2b5c56d0ad651b4887916e821f31543b6939f163a0d2c087491388321c6439b88bf1192209c42090ff089e0a7c18a831f05ce2ac2167c2cf112123c63b68e550d2e394c2f4473f845e04cc39f48af8aae383a43ec7270d7a3d8448647c78f8e4512419c7050dfe173c3399350900f10fc74547b38e16190600d8640872b094c1ca434f80360d3a1b1c01b047a0d8c3038b308ddf3ea418f8df2842f085c7d446d58b8e1ca49968f2f27d91566343911925fd097e21a825e88931c843b483b5a096165a1cac01b12564bf41568566854b1c9c2ec875f082e1a5c1f186f10ccd053630088c280ef1d2c9fb407383ba0e348ce83010a3e03d44194071808a0b2c103809d23d20a92037c01b028640d2031c11502d5009e81c816a8037006c3298027003601bc1e6840b00c60e044c285591bda01dc764406f8036009c1eb806e80c7009c00d83d700c601be224801b0ab22612036c5f31c31018e013801b0eea102c45740258bde45bc45f88890d6615b4a36401b80e623c473e887d00e601bc0368025003651340bf8129028a168c2e380710af6018ca1c8945220622fc463886d0f9605341ca40d785fe26fa039c985122e035c4938943122e257c2d183b5100e1ecc0948072876b009c8f383b480e7009c20783410ef622fc462888910da1e4c36a85790dde155c307899d00e648d236ac8c50f2622fc01383350daa125449483b912251b56013840f06821dec18a80730eaa1a444f089350da901ce18a80730e1e4e0c7a289e09287009c037806d130a16ec8d2492792da380c4c289a70aae01b40378807052e009c0cf8129066a249c4a3894312da168c1a089ed051a0c548f3895d06921c7c700853b0daa22ac43683b9116a15e44f285ed12f3123c9a5496d804e01bc03691a4928f009c1ea80d6922f0f540134071a33201c2403ce7d100e21f6013806307aa0ef41e488f1128a24a40ab8dd4900f26143d280268f6701bc036819e8f4b1dec207846a8baf04cc8b645af8aae1aca1dac9470e6901c6013807100de0ed440387b2830f1a343bc414d829a3f240ef8186872b01bc0368e6d0a4e0e522acc5bf12bd1126012801b028a1122214c6991f510fd620490408753146c25743958bae21f48db9289095e15642bc41598522370a06cc4fd0b9d009e013842907a21c440ac841301b2263c1d485ca81b30564013806307ea10a420983d1132a168c4b683b7128a440c46287930e22263c4c883950b96485c91d869701b23ea448b4395804e0f441ca44b18e52171a214c3f5004e018c0ac8429131e0f7403785c70e624fb44c044298e8a009a1fac063096218740ac85a3004e018c4b68651052e10a44c8873b118a1e4c6ed83f50d2e3ea40318e7b130e244c20a869522f50fd603183f512f2485c4c243f582b215ec3998395931e171a0acc02700c625b41fa8e39052e26444c682910962056429d839512f21c5c8ce831f1d3112c6329899482b3018c1fa842902b20e544bc44298c9a26320acc7331c72056432e8ddb1cf5056601387170e6e22fc444829707ea263c031807300e201b447889870b5e4ebc48281590d3610a423784b12236213c72090910f4a058a0acc027052e1cdc4648841131e23c47328737117e22640318987122624140ac82e49c730fd40318651131937fe14b8e3687eb38e41fa802700c639f44c383d1078a0a5c1488dff128a0d24a2e822f1d3338dc4894e3987ea196473e43f587ea3eec01380630e2a1cdc4648841131e23c414b8e651c72244a732c96d00de01b418f8def03590fd61fa80630cae261a1fac0631cca0fd473889909d2f106484690fe9ce31dac346939e87eb0fd403189911bfe3cf448994770a9626126eacdd512f13996364860d0e66187432e498f804e0f0c4c74deb8e2a39c24c7c02700c6263c1ed8994931f009c732898f00c6251432b8063130e46fc79e822512260ce471b498f80c6251438c8deb1bfe0d244c789871e7a45a489d89129ce31a641c6498f804e018c4a28deb1bfe0d244b6873313221c6414b82910c9a1cdc4c688c50f2626048cf89790aae02c44c7826b1c6e128448b86971f5139961e78dfe9cc31cdc45f88131c9344ec8ac4e39852238de20a80af0d2a0baa368c7930a761b426f5c3cf004d257e037806d034d031e8608fc6804f031c4b680271cfa018c039806f00da035c478817f0b6a171c6f588bf104e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc21a8b7d076a0d3462483e30aae1c7c37a43b58e421da42af93ff1b62485499686c70c664912144c225275d08ee8218946843b0874633821d180e043c012821d047631243b4870d0abe4c649ff92150892255c73f86c70c6618ac5a7423b8da2009410e8c610ed21c344db857b0aae08ec89585c315660c7c1448b1f07721a5c4eb841707690eee2f7871b201d0ed622786af10750a269cf8db91b8a40643438b7d068e0894632871f0be23ffa11dcab3063e08ec20b841913ae2df434b83bb1f522c7c35788aa8477113c41d883d0d5e207c58f83d3077628f42538b7c843b1b44012810f04760ed4012810f0e424a8420b89570ed21c3436889b705122aec593834b045e3f6410e8c770c3f06ac2a2c4f30ba50ed608786d1004a08ec39089570ed20a243b4870d1d921a5c39090bb0b7e4a8420b89b7076a28a454f8545161617bc39f43b5876a280c4f783b9845e0c7c7d4861f115615dc1dc43b5882e0ed2144d2a1273e0a2400d92a1208626722a2ca9f1616302c1a59335181a17c41508532876b1bbc53a834b1e5222ac4c542898b2e07bc2f484fd0ba508ee00d87212542105c85d85bf0b723b2434b895720861da43868c6d1812312c51f89b7156a3ea44568e01103e3e54253844716fd0096368810f0512009411d83b518d1121e34a913c876b006c9dc8b87069a1dbc4cb8839137e258463a8e010bde151c87092ed0a8a1d943808abd0d2e174497f81ab276a31e211dcc6900361db44cb89bb18222e1c1a6841904762af42438c790be20a841da85330aae1a5c90b8c52890f13cc41992ff0ba60494380934325410ed62f882a1090d08ee3b689b7223a1bdc1da40258476009414486d1021e319c00d93b9170a0d343b78993107226fc4b08c731c0217bc2a392ed21c2151438087651576174497f869703564ed463b423b8da2009408782890476319a2b6c44f0ad70a7c18a82e68477294400d8c0f132608ec4c48b848477269488188bf104e236c87f81ab053e1744356855518ee17c4359402585121b4408789270476006c3b780251c2a163c4ae872927524ffc996876325da06ac20b80a7209a44dc35d4025a7721dbc5be8719004a1cd463188bf21f631942f88f1f0ada1aca11dc927021e1b4411d90131c2a2574996834d0e3210640d591da8477043c3688289124e08ec3a6874b132a301c2b5871718924c6463289e1163e4f3c39d857728fd27864f0873a8ad7249c14486d1021e1cd42b589e1163e24ac63284f3121927864648841118a1e4c39589e10d9e1ad622786970d69278618f8389156515ae39a88bf1112318c2f7856b267622d4112834b26422c7a4cacc0716fa440c45f88c9104e21044ca423b8476168c70a858f0abe1ca476783b4847708ec38987150e2e1d7c3b18697082e318c62490fb0abe5014632423b80361cd445f88c51192301c413879310823ff44ca8b7d0e561d7c34b86cd0d9e3ea429d8315156651dc71b80c3047648424cac41921fe113c14f8315063e0b9c559492780360a24087876d2086249c41c8e010a8e265497690e1115622b438087130e521d9444c88c125fe173c34b873509c60b946fe4995803620e43b6853b0a8e1b3487093d0924f294408786d10512265449390ba932b006c3b690430e261c6438b935125420c4c4ca876d0b2e2de44b4c55f2095249e39a88bf118a1e4c4d38927004a23c44b4498b926a1b324b4c34d0e6a232442088bd103623143c988bf104e1db436a8c0b131602240b990ff11b610644b485e9071e0a7c0d59147089e03cc29d82f10ba21ab48c7831f0d9a447434d8ae8934f006c82189898e56269a493c76d16d223c45c085ef0ad617a445a853b069644045768711124d25762d18e150b1e3b3c2704289821e0a246308989137e4ee441c8961081e45944ae94412476142480586d492c3006c393887725d90a26630801b0da2258459089890eda0a244ddc72b254211144cac4471f490a266378c0918da2dfc20c8719069645a489b8791025206ac18f828915692586630801b0e2230240878c6d13121b443b68397156a0c7c209924d18d60a849788b7f0e5636e49a890bb2542171c189844727fe4b82368c6d1132a2f2c3b492f28da326544b086d11796251e00d8957128e39fa368cbd3132a2f2c5dd870d0ed23b2473f8697082e26dc54a831f1776113c2f486d1107d26564ca8777179526565ea8bcd132a26ec9dc8b5c93771c644dd8afd06923cf454a8695015e4704206c225081926fe00d86f70df6439441c90e1254126ee1e48bcb12c2257600d895c932b006c5e68bd512c2043c4ca8afd1e7a3b8c54a8bcb044a1a54057876d082a0bac88e83370656439482580e0932b2eec5e98bd5132a2d745e5801b0e5625844d3d35125420c4c4cec4471fc5265638c8737118a1e4c5e5876d072e3d8c54a4991881e4caa4c7c817111a4cea087c10f18a9261e3b589b70dee0ce471b82e70426261c4c6c2c326020c343b049878ed626dc37b89858d621d7a4c1c76b1bcd043e3bb810e84f3180486d410f821e31720cec40f245d043e0ce810f0e4209e42178c5484f3260c0878bc904f2315c58e8ab114760d2c099822f06da205c446933b130909e6087819d13062f2462b83cd08161c843b4827902f2105c5588b7b069a261c9178c5a930f17c415085330d32) (ReplayFast.packedGroup 6 0x2e847b3932e8b3b1c6439a88bf11124fcc61684a595ae37545f442d3a2a62fa208dc11b05a648a425242d382363f8408d83cf004a16c4209813f083e4f14112880105a60dc627792c085a724740ea8b951596026c38c82d31e6e1cd208dc11b08160f2435b876f02f218ec35384348237046c0d2840506ae1db440292290e4e3dac4f6411b8e22046c3b692a324ae104c4f2875482371c9c39985cb0826460c08d88010976387208dc41323061c9c148828506e200d425d811a86e3104c8c1872706e21c14384837f00de1d9c11143718826460c3938e0306e2280c2ce4e0388261c447958e029ae716dc0894a6b918a1e4c47849cb986232343d18bec923b2b2c65082a117bd110e18f8ada848b110c2208244900b110c2ec47d3879e20f448e415782ae2d323c3c27114d51e066b98b4c825704ac1c9477d8e322d044e389cb197a3a347058739009215bc09788bf1e22209c2fb85f50f0e1df43e987e304720b140d28be9100a17e493c81e3035d15765a08bcb14b90e4e40d815122ae0e4c10282fd04ce1fb43c085f50aba1e2a48ec91d00620d3a73dc76d0792375e43b8dd6992f05443d748e9834e23a4a42427f849a050413f4a6b855a088a527c5a70b6a293a0abcbaf14d6055c64b4b2b8b4e2caa736d10b08cd399629887ce93434a8c4d0921691d306a408a81a6856f217c47481b5056e03825c5c7190e2a2eaa2d7cb4b15ea2cb458185f30b5d09262d38b8a81571054055824899a31c546684e538b6a284a71cc5b514b92006707824d047a200270ec5610b31046e2098e1906fe050c08d85989c331c242cc4e0f88264ad41c081431079380e037837e9003104c037883d06f914ae29588009bfb195c0124cd18e2e1c645c74c71849638da55bcc71156e2f3c6ea8c0a97ef08445408b191baa2c22572ccd1175e2b945fb8dd5187537ce127841e9bdf10246f6c70f0d2248ea6f3cabd036e165a6edc1a5198e30cc5d38add1baa2fba6ebc6a71375375615091529b8b2bd450a813316c535ce1a48719227645aa640c76d076b4de41da4bcb8e320d249e644a5879e1c441ab913320ba08f41268139094a2f2a1d6d067075931f620a832298f3016402e81d4905f1ccc2d190bb105d19a615085f9280619a263ac77b222d09461279320847f094411f803698df01bc49b4c6d8b4e3052371ce6b1eba0604811410f821e17f43714c658a9e15240704c638e56111c3b148378b4e20da630c69723112f565ea8b40857f0afc33e443d98b60eba21dc43b087a038262dc355073a05ac08a837c98af11ec7864c118b4e312a604c5a70b6a28121dfc3bf04bd2f565f485d714b92f3621f83f486c30d8482c40618a9638dc061947700c24f625e5c11b1e35265e2b08996970f091c71b459ba65a157c2cd92c096ff13dc33c4b7b827e0f3c0d1459b8b963cbc2cf859b09764c922ebc5b50bad2d7698c8210969f16d45074b45839e070c0d14b31848e37fa590c1f301c1247e01f891e8d771aec96842c1a72e0b0258fc2a11fc92bf63d190ff155e0a846274aed910e225c7f2433786560cdc0704ae986963f62082c105124d10d621a93a7124d2af678c92a08c771ca431d4ab59e324cca3f9c7f328ed2ace117864691530a8434c8f8f11523ea24f0c7210ed23b244ab89e10b2d2a7e6f7901a947f11145a2496d89e625b23b3d11522fa1d9a51eced1042124a620a8928802f02f42cb80170ec528ee18f838c94073cbc0e749ed8ef217a24f2c1ef0bd214249d049e181ba1b1a4e7c3d71ef50eee2ab83ba937f1dac994401b8036375a4ddc01b18f9267600d8b308acf006c2b343e180360f82310c01b0c41208600d882088b7006c22d42a980360aa2260c01b0981046e00d811a894b006c252499780363c2a2eec01b0bb912ce00d84b28617006c18549958036469a4c5c01b26a500ae00d802a9313006c4e7495d80364bb24a3c01b1e7d0cb600d832c924f006c870491d8036492235cc01b0d710ffe00d83fe915b006c70e425980360962371c01b0dc520f600d90308ef3006c7ca473f803640aa052c01b01491bd600d8f84848b006c9ba421d803645d2087c01b0489038600d80e0806f006c01b4025821e08743b580250d1a3af462a46ef851a1ba2368c70d0ed2179a322c0af037a0742231c4431cfd0f4e3038fbc843b043c6308025081231540de8fd5043a4af4691421d843a4c146d78565093d043e00d810f0eda009420481bf0dfa1bdc827900d20010cbe00d8fe2837f4e643698d22821f1db4012840918ae06fc8d681bd25fa25c448e875f0e12447418789c0804b009432d801b065e0094346810f0ed6103c88c875521961bdc95783d325821914277854f014e45c43c281d487a700943b5832f0d1a103c3aa862b130e1de43bb86d11c2a17046308c6515662c7c150822f1ae641846aa432f821e1b44012876b0d1a261c9cf8777061a31841e9832f18d10f4e3b5855f0e524b048258db5264a0f4a197ce151892319458f832f0aae1c5c883432f8ffa3122186c68d0d6213cc23184a1057e1bfc186832e8d7744c4324462b881e1dac35893290dee393a224d2f726a10f4e80a85968773006c39592a1088e40221dac55f2546412c92b421d8d0e13cc7bc9144804b009410e819d081e043c11d89810da231845598c6507ae05e42f882a1082e)) (q (ReplayFast.packedGroup 6 0x55c6e28955171a254c54683df0e2e06b418f80730f2100b6055812b0e7622fc40988890e66171c1ee8d8f004a4fcc0168dc482571cec45f889911121ccc2e383dd015600949f98af5142a2e340998f290e2e38ec7ae86f1044a188c21640ab825a440c46280ab0256046c160824f0aba16bc1d085c90d22299c388879308522b04209923a8b9317242098dec8743440c45e8875118a225445f886d0262189c20983a10c49189e88188bd103637543d189f88743155c91483a11b8604a409d8579131225e2312cded17d504c62ab8719026116be88188c50f2627bc20985af1bda06922d7ca95179d157609582c105d30ba41278dfe85d3093c89982e8858304ac08d80ab046f1ccc32e412b8e66171c09682370c9a02ac160812b094e1ccc1ee91030aba29dc597455da206231444a862704622b12253d103117e204c1a491591ff215bc7ac90bb14bd04ae88188c50f2622fc4098719025617cc53a8f110ade4562160c7330b8e04b41ee82372206232442082c5049602bc71b933d062a0a6492c845325be408211bc7330b8e1c64012932f21761572055c657046e02ac08d8711025a440c45e88751036231444a88bf104e1c643468dfd12b24cbc50282c1158508de4c180ab825a440c45f87190e66171c1ee8d8f0cae1944055868d12b2009499785af17961dac11b40ab8e66171c1ee86571b1e02ac20a927128ee4f64061416f82da05bc9a3924b023e00c406d862e87272e4c5c78429150d0e1e7f485f1176e3c7a131c15920b908de88188bf104e27dc7a38fdf144504b67be8735117e22240968b6927e62dc43268b6916d63df439a88c5112a2dcc036865716ed04b63998f7d0e6a22fc2e38889025a046c1ee864d004a08dc11893f3182d08de9f98a30825b1ccc7be8735117e171c4628793112a22240968c0318324fcc2f98c1704c60d9c1278657183a064c34c82370c4a4154268829b1c5d04b67be8735117a21d44628895025a28cc51482c18aae04c62f980b1095618a41c387ae825b3df439a88bd117e1a8c38887330b8e231c3e58875103621b40a88231052e0a1414886e30cba18342ab87af00d620240448c0b082638dc0c48129025a04c46e1837f17824cc438483470e060d6c2538393058205b47cc4189831215e2404c3671efa1cd44628793112a22fc2f984ab0d66303c5dd82371b8649647d146e38cae054439a88bd10ea22fc44487af0dc6302c9f98c368dc712ac01246a38e66171c1ee8231146628042ab86a284631b8c946823084c728ac5e58b0c846f17cc13183650d3237ac0c98207162e03dc1928809046d1b8e11892590dc52f66647873495872b0c7a38bd895c7380c57146a38be63bb2256c5f30d4612b431242638be61a941314bdb84ba2e125d5cb8d1e7a2a1a591cbb727e12bf639a88c50f26440429d8e01174527be45e881b117e209c6ea8afd13dd2a5654a842917a529d653a8429164d2b163c98895166610a41704a77917a206c50487a3160a37bc5a14a67917e209c5628f4717b637bc0d24a41928a00a46e1824f199904ae0448b23148204ac626456b86ca15ac6f5412b917e204c45e8ec102564562502ca6719261e8c5f942e385c60bac87e9266933339241084945993229b43d18bfa8c4f28340368a0485c329dc0368a8084bb17cc1b286991bd60a7c313831505c2097493348cb975e2eac5d6806d17191c1661d806d182d10d62188434872b410c1ca448b8e0a122a0fec0f503f921ee3b7894487e71db463141f787e607da29bc3a51195052e033814a8223044492f421b8782086a0e6c0e903990cce29b83328c7b04349ee420181da08020f2c1e510f50bf60799222801f077c007401385fa004a245c48b0c790bfe17f899883fb077c0fe49af935e2b7a260cdbd0981251e7c6894680db1c6c036425984b2383a70ecf291469380e74b8bf486df1cec45e881b1e7a0dbc5544df7a4b2280a6b9c73b191f22fc44c888918b717c49f88bb9a75e2ede247822508592a465d68f3d152104ae024881b0692193c095442d925210b48b3436f93f600a45488ac70f462a721b5c2110e7622fc409888917720dbc705836b044a2eb45db86f10052183c2478e771c6d2ee674382109643084470585ac957b49640b6835b260d28762da85b1145120162d385b51439046e08d8247100a29266ff913281531a540548df6939709c4111480582360cae1238dff05d3091c87b835906550b0e17582c305d10cae4948e3705870cac16146b78eb62c8208dc64d023517266478dda8b3b0a343d244b98be22922144c6031f7909fe144841e823709fc08d83b704ea36e41aa84478e4e0ebe1d58447075e104c62d427f8e22046c1aa8229076e104c8c1880082371c9c2ce840b07924f0c3b7811b04fe2ee43e989bb0c061b0c25c864904fa107a08dc11b0b3a0f249e1840b0e6639ec2e480251ae61adc40084ef0aca173a35bc3c908161adc0bc917d1cf6247484f459d8b3a0d5c7db811b0b3a06941ab8727080a1db47b59229100a1ccc3bc85c70bd51676393859d13961db455e92a10b2e07bc2e887091f6d2af62098fb7027e073c1ad8abc9397167408d83cf0e6606a62e0813f083e0a4c0d4459d82361ccc2ce87678b8e42ea353c8c9108223143c9933e8b3b00946b9859d174a1c6439a88bd1036272c089459d8b3a) (q (ReplayFast.packedGroup 6 0x22fc4448813004a4fcc0954073882a01cc096870f0d2648ea096c02d00da1cec45f88131ae604ae57a8a1502662d8c9bc8b9680e701b4039873b117e1054162873307ba04ac306824b0d26193417185cb062a415414c82811cd6420401f820504721f8c8ca82690b0a1c543c8412b9132222462d8ba080e71054036873b117e22245b7876d16d20c8c9f98b7080db05bc096806d005a01cc095811b05821c6439a88c9108206946638bed0832110c227412b80e605bc096806d0e321cd44648841117e209c409802d04223b041068ec51d2e04ac12e82e98c9a0b0212ec1a517d901ce039811b005a05bc096806d0582091c20a87190e6a232442088bf104e1a5474a8bed046b091c5244073825a01ca107d1511d1105be036812d146a00b40b7811b058230c20b7cbcb042101b6738806d0e3204b439a88c9108222fc413881304220d241b4816f041a3b1474b812b0e1e1a2c4ac8ff9144908367fc89fa82df08447fc8a3480db0ce45c384150e3204b439a88bf10261ccc1088ec1044a1944036412d805a04b4106816f04ba046c10784130e321cd44628793117e209c16081a51bb608d46ea88db0fc22b2a11ac2350c490976096864d04ba05bc106802d0582069439985cb094e09965808dd514f50976106812d005a1ccc1ee84150d26092c32682e3062a1c6439a82c5118a1e4c44a870f0c1a48ec2e5905505320a047359081007e081411c87e30b36465438c8ca304ba506c367416f8e32083439a88bf025a00b40b7811b041e0994160d217134214c47004265913206946ed8aa5185e15c45df420f8e661a4c9d5824f08261c3c394923b0b96083c14b931d04b20dec23d8e18841f093c71b416f8e321cd445f8813005a05bc3b683b5161e3fe4516416f82de2c42106c657025905be7fc8a2e825b04b4107802d041a05bc38c87351192210413281a509490996951876d082e0ed42278cab063e2b320b7cc3b02de046c61b88dd09c64b04611423588522a62118c34d15f5089e15089b4841f39c438c812d041a1ddc0d28bd4841b1c6439a8151917e22249f98024825b0544096818b823608da0c4c76d136d05464c1812d825a062420a81510f02440c4628793117e204c11b8e4911e22d020a8c3390e660f74328806102a2172c6c74157a20622f438c8156831304b40b7811b186e15ac4c18c3a82df1c6439a88bf102628c47fc8b1280db0f740364157869212e20a8c7190e6a22fc413833900da0b9c112829f237e43fc7f68b02825b1c645ec406d86721a3c171402d80da00b4055c5ad174901b6036802d015604b42098ded191904b6096806d0156046c668802d0e6a22f443a815702a2104c6f68a6082a3155c1278cd10e6a231c3e588bd10ea206c45f886d0e6605443d187af0b8e08c432b829702de12ac0c48129148105be55c8bd118ee370c18f92591f7d055e08d8919187e1ebc2558c0c825b01b4055824f0236334401687351192210445f882708221a4c0968c1b1d2a2f741ca8c82825b00b4036811b19a202ac127869308221c4439985c7025a155c1628735117a21d41b381510f5e08c414b829b050a4e140b78dfb1f463efc7d780ef007e0bc410782350fc61f948ca879d04ce12ac03f40ab80da046c668802d0156055c0c58cd10e6a22fc4648841041a22f443a881b02a21ebc1138029199a12ac6354227804a12ac4a2420d904e32645638c950bde01e474b802917b9055e39a88bf187e306c61c85ef0aae1acc0148bc2815701b408d802d015632646278157192902ae016806d023602ac0c5ca4314da29a40abc495029102ae03687330b8e0544055412da4762982055c247125238dc0b782971f8d01b6016821100da02ac0968a17172204cc38b8557173645ac8b687950d220d1c5b2848f081206f47cb8f24825b00b410880ab00da1c641a48735117e231445e88c9102638743c9881b10ea210432786570c9a3fe45218909149a29b453789fb09561fdc0d691011f5246a40ef851f0a7e463a055c02d042202ac50b813316422e92036c02d042201b454882110e321cd445f881306de04ae7fc8a6880db00b4108806d0156285c099836a815700b4039c73b117e204c4cc406d805a08443288cd10e6a22fc436806d1706285c5c88bad0266155c24a857880db1ccc1ee86510d1e0ce40168211069238fc1128156805b04b4055802d0236334439a88c50f2601b403986570256334439a88c50f260e4c0a584131bda2e8a0a5c5570e6a22f443a88c5112a17cc2568855095602c48b186a50c521ebc10681e904ca176c3f8407380da0ba4016406d805a046c6688735118a225445f888901561ccc2e3806d004a4fcc9fe8ba080db3344012932f119500b60558733025a0f7439d88c50f2600b4326865719a201cc1c9812b00da2be450c814b1e2d01b639d88c5112a01b457e8a8e8297155c39d88c70f9622f443a88c5112a22fc4368af91432256c5d98a93026617cc25688550956089c116818b0af21a943d78491029504ae5c08a8508522e12039c64d19a2195c306873b118a2254125869300e62e4c12e8b8e80e71cec462889519a201cc39985c720aa0b140958157882a0b8a095c299050239ac840803f040a08e43f1919504d23f142f986a510a901ce5ed8b80805b04b439d88c9108222fc4098889015604ac016802527e6) (ReplayFast.packedGroup 6 0x640a087190e6e22fc09c82691f72209c118932d0356236c5f48f07031109fe38c8737117e209c5f78f4715b909a60168019027205047f087190e6e22fc41381a504fd04e61348415005a04e40a0801904d2105415493791bda1c6439b88bf10263924413932d0356236c58042a99bda1c6439b88bf1026392459a4269803200b445887190e6e22fc4098e4905823f845a0423195963d1c5ef41578cae0b84209802d027e00640ab8141046209a438c8737117e209c15487190e6e22f445f8889275e08941bf834709710b860168019028208c413481570e321cdc45f882704ff09fc154cbe91e8e2b5a13fc7191e0e0c62134c157034908c600c802d0e321cdc45f881302ae392416088b1168105060a08323046105061188019005a04fc20981410b7607540308fb904ab0f3c5a24141805a08c438c8737117e222413f8c2c827336f412a81410272130424d87d284ab095434a837f04d21c1c22a426984aa36f41bf82a90e0e3822118c019046209967f0802c846309a413281a504620b8438c8737117e22645528c33177e19342b88c2e85c31c64170873684cb09940978269003209946109317015e1c3c20a89690abe1f149bc8729265a0ba47fe80cb29320754310892885d302bc34a841527fe4de40dd85531c3e381c121807284cb00640168fe10e320992171c5f117722412134c65704d2006438c802d02ae069439b823105c322f425c8c2c84d3195c00c802d0e32055c132c737117e30b444c873320260e1a0abc5bb27f901862dd92c109fe179200cc02d003201842d1813f0826073c9a38b7a80c300640168df300c20064209802d027e073c738933d05c61c6439b88bf104e06ac46d88c50f263ee40c48ae5153610a44788bf282631db46f34061803200b46f9806082571c1c1ad83590c36126c24e803680c300b417180191162069438c8737117e209c0c48ac302363edc17483470aae02c200cc01900c2169c2d88b1a80c31c6439b88bf102645642b9801984ca018438c82e30e6e006432b8157025629ac6f78bf682571c6439b88c50f26225445f8827026204ac21482e114e904c638c8737117a21d4462889516662c9c0988b5082af0184132812f882a37b200cc02d00c2183438c82e30e6e22fc4098173069245640ab812f0ade3c4405885f50bee193438c8737117e204c8ac8129237e012445e881b0692193c04480190fd208e46ea8227196250fc5fe42278e321cdc45e881b0692193c4648841118a1e4c45f87ff262a06b47d4831f220203d434e869b044e1e42132c15700c20b8c1348369034a09921b4cb470ad619345a1426980c21c641718737117e204c72481a504d21934174cad91baa2faa134c7190e6e22fc4099159117a17cc2b78eec82af195c030c06102ae09a42d38b2c84d31c64783415784d216c4608406182ae0ba41b4871905c61cdc462879300c229f43bb8b4d08520dba030c061169a15ac4788b4a80c30ce403042e98e324cbc012415786d21c641718737117e204c8ac812902ae0d2446287930ffe0dac724856f1e2202c41748ae506df380429d88f122022b82174c409287e075465582e915990dae3bb83698efa0c660ab87190e6e22fc44c88bd070e348c580834d09710ba604d8fa9063e198416840d1818a03441a242e3805a0ba46f982e305d21c6484b8735117e0da432b933d1bde08c418c87191f3e22d42f983218c9a309218cce010a761c6439a88c50f2622fc44c882710260c8418c88f11caa2c645e28aab0d2e19a2190c56f0aae456458643198e321cd445e881b0462193c4628793117e209c40988b5016217d42fb8c4101122a9c55b8bc126622c548ce8b55244a0f8c8ac812f06320c84211878286d31c6439a88bd10ea231444a88bf102604a48ac8b0d161604c43268b1485d30b8c38c82e9212e1cd445f88c5111222543c98e7106d10ba61718719212e1cd445f88c5111222543c982e906d300949f98c3b0e0a23c461b42e9805a0da484b933d05d2194438c8735117a21d44628895004a4cbc0988c3686d304a409f87190e6e22fc409836922b20ba458985a70aae17c4014823111690da638c8813113245645898b0d0b4e0e1a171cc6d05c6305438c8735180e22f443a88c5112a04c43268c2e864737cc01642e38e3231b439a88bf1132222460a8c2d0aae17c49f893af0d66123c1128bbf085a00a20c4c7190e6a22fc444827e805b0624719802c846b08440948e5e831308d40c4802d0b62283a11ac02d0b6e2d3c0c4c2e3031200b42d1823521761c6439b88bf104e1ccc9f481a51e8e2882174cb0d15423f6c60b42698e321cdc45f881305d245620c4c32304d21c440c443239f3a00b2134c02d0b460b8c85d826885d315d4482426984d2281a160c737117e226416042e38b6a00b2160c5f1120a2edc88842698e323982118c349046108d650e802c844f10848c7416fa5aa4c3a095ca7f1e8e1db47668b048157172c2cc4073a8ee22b4061406d8fe638da016c06d015604ac016807302de046c160420d95062ddc5b9822716b505be039811b00da04ac0b78b6f0e7623143c98a8b174e10a45d1416f80da01cc209802d048e08d4096cb95015e1a549ff80a912d2387a095ce7100e700b4096807305d204aa039c06d00e606945098b6115e604cc9e7412d8cae04ae016806d0e76)))) (q (q (ReplayFast.packedGroup 6 0xe8682185670ba10926708824920390e560de856509ee17521c9c5611e1d0e1e1278068863300d401984810632091c03987bb1c6d0dee40083718c0e057e239815e8477181c11d424d849a4e1a18cc68705d34a741658678855321340b44249899a407a0c5c357107a11cc0c5423b8d06216c33c423181b603241a2422b8e2249320c5c70702be20f20c3c60702bf13c494e40bd8c0e1a02055c96906324b02004c3c9001202ac149901881574f0c40080230012102c0c5400990f600241e4826d0ef61c4463a89e5079200243d2826d060e4f0c3bc916480134f0c1e4800904b2102c12782488013061c20583c901560df40a1813b04564f0c00482a90e2219744cb8800815708ac9e183c90012102c1ab80ab027e406423580bd00b2073c41e837102bd02ae381870904564f0c1e4800910020aa4055422b851a0d041e4840b00124f0c707833f045612dc4dd422b87924ad4381840b00124f0c80c8e0f070208ac384864324a21682115c7030e1202ae05584bb0cb9068e31c829c832718b42c5417f9da616cc4fe400982fe002414c82a880130f240bf800928821e9414590190b8d00261e4817f08161704004813f0286062e043833f0ede11aa004c3c902fe102c004838106fa0a2c1ad846b08c202f4a4281a3009d05fe0bf818b0eea08ac1e685c30b3a0f34136877522664ad43188193274a14242f4419383de08ec9ac418b82fe17043bd822b0b8d05fe0bf83cd225505fe0c98187079251040bf861909364c5c707417f830e0f24174865d04622af4a2082e902fe4d54343818b14c90dbe72e90b909a242d20becec302fa3b5a1b5c691273d064e0c983c90d22102c127931c85d304fc72c41938ede510411585a9273e061c1e493c3004a2004715865d0c060f24205819305d214bc29887010e122d5c1bd422b827e08aa1b4c9271cd90c9631a829c864744c49c08dc0863313d407042e185c238d2118c27504610ba60c984fd0a5e12320a8c99b02a10b9603488ad24fd0b8683d84d120fd0b2e18782ba858319ec33e80990c810aa620583cd0eea11aa153ce2f20ca134482f422b8796102c115846484ff411476d82cb20d9095612a8e4084d342a485384cd1ca10996474846484ab421c266908e84931a4424d931c846b03bc1788325101647248e68df88463102c1aa872f075610cc1aa872f087908ae1be8537033d089e01e803b000506263fc8189290639a2106c205264645ca0e9d3811d9105460a890c6837719640124193927611aa0c4d4690992398a0abc5f30d321c6c1a685570956224a0a8ce6b099a43420a5c72b26a104c6444889927e23ecc172412f9c6e24a4181949882234b0499684ef037600da030c7171e3900b62da8a2e803300b400c85ad00322e94016c111005a3f840308111003204bc0988ded0812052c5b58a8717262de418f8e010b6239d20a5c7170b4e1cdc45f88c5104e22643c981510296380429d88f12202064c547414b8b4e1c5c3b68a9316ce2e14150814b054a2eca0a8cb7711e20832098c65700c300b408880610e2204fc20981d51c02142491d4061822200b47f0806100322bd40888b8d0e2e1cdc45f88c510261e4c5cb8131151a2dc470087770a7644045d74131815e4cf420a81d1025206f45b14061805a04447f08019026205440304141892a0092098c111003200b416080af267a1054389871703a204dc09881bd17110446088802d1be6006439984e1003204440168141034a1cec45f881315e62d8480891e30ade19340588ba282832e540b98657082a02bc98b87c50282095c12181d3006d050632b8ba70e76232442088c50f2638dc18a88d90d9e2df429e853f0d3a2dbc4a8894f08a6113c09cc1dd231d04b68ef8b5e8223006439984e1005a00640888ba10be2250c03c4111803204445d08af327a63b8a088c01902222e845798b95049210547719379044a04b2088c73b117e22644448ba10be22c8c03c40618e6e1c5c5d58aee803300b40308df30222018409c80190422055c30681410e321cdc46287930cae37bc54e8c01126a44020abc01904220d2438c916900c21cdc4628853022200b42b985770c9a303461f8fe11c02424c60d411182220c8c03041118222006410880610c1a30c45f681418e321cdc45f88131d82232442088271d2e0502088c13903490186088871900c21cdc45f8827003200b409f8413039e06ac46d81571f722fd20abc0610e321cdc45f8827022200b409f8413039e06ac46d888902720064691811b083e46845fd411180c204e400c802d042205cc08883490e3245a4094943f1a4632a2088d1bf0e321cdc4648841117e209c57187190e6e22fc41388bd10360d248b491bf0092193c79e822b124a2a7420c88db21fe0e3c3c88391228e0bbc15388a30ff617bc088919280c3006461c8189003200b438c813902ae348c09f8413178607547388c45184e018460d85570b4e1cd445f88c50d661e4c2f788f1187d062600c8c3082af006409c8aa91e7a08420a0c7190e6e232442088bf104e46fc1a491690092106487f88d5089d04e600c8719005a22c411a933c80330064132802d0032062409c8157028205cc6f981a50e321cdc45f882704aa08c499681ab11b62c041138a9884ab069413f4189803200b4134813f08263ee40c485bb03aa018412a4189805a) (ReplayFast.packedGroup 6 0x31c20982e902360f3c6e6824d0221046e0048e71018e035c016811a82230d64088411b85d2166c65241118222329206bc0c7082600b4388815926323292063c0c706561c4406b835508264c846dc80c704a20edc13e811a81af00b40638e710012035c09f815704460bfc3b38cc519222fc461a8ba90bde1c74153c7a30aae0d343cb418b985632e45f38b9f15aa4eec65b4157805a031c73884131bda332c6628c9117e22ea4664815718d1035e0168e71018e002420993c50256062c1be8381068e0d6c11280d7044633141dd8c90844730f41b793b30759035e381876d01ad062e1488009005a39c40638413079e0bfc0c5837f06b60a6c18c412b849e1a44095837e8317104c59d84130eda0024381835b01af379c0e740c788261c440ac80d706f60edc06340d78826460c12380af054e24a2063c4130e2205648c1802d06f6035c0c581430276031c01a8ca509e6174c0e2820b8f0a45720c5c4131676104c7fd818a81af0024209871102b20dec1e78df7005a2b7c70a8e71199617148c1924d0d0e183412783870bf60c8c24d849d052e0a1414d883d06fe04ec037822304060a7c06b820b09e6174c0e283cb05ca289c9d68a1a81af1a1c3ab82d30a02035a1e9c60703490f264ab86c6876309f482c43ad99a633546678f8f0792334a1b7cbb119a62fe47a38ae686d719fc33c86c126fd0ba63b682e8841f158c10742c19ffa1c2438182c086c344548be8760863305b470a91d085ff289c53989fd143628dc9dd8a7085d3268495180dd24ad0b4e37f87570cf10b063b68de70ba10ad648684ed0a2900b6388802d00120e2400c8689082248ec12393ab015e24a41fb82a7855e07540a1806f05b613c418c9166805b00b4326802d049e0a9c1db9362854f00b4004801927120e1c24d849d107a093c2fd8685091e1ccc3888413083e48ec1bf858f02520ad41538e88856b00b40048019070e126c9c4824f093a20f4209837f00de04ec12c828504460ad420f836b24b20b0405381c50a02370435f86b6858300b4127841f001200649c483870936127441e841306fe01bc1018259050a1ccc38886852476163c09485cb06d60a6c14b85fb0816123c30680d70eae12cc153c5550f29035e33c84fb05820b4c1d8906b209238bc15380d720bd0b4e85e8e5d216a0dbc83a8ee905fd0b067818eeb1b923bfc77d94151dc1057e23f8922805b39c4016411b8e561ed48a88360818f19040af40798582025c3208b7f006d00b60638355005a1c4403c872f04ea3b5408d86010e1636e41b085950d7a192203cc2e9018e00b403c8405135101e60168079003a008c400407985a60ba403c80c706aa00b400492b5044a0eb41e989071de6240a1e9c0c700f20d5401692b5047a1cac2d1871110020f8495b8e42875b1ccc4028a45106e307c5648477149d0d8e395844504e60eaa174c0c7005a0ba4899872b087e09f447c42e9805a0dea169cdb9018d082e320820b0e1600d4897420b8c8200dc75f82e880f3031c1aa802d0e2236e449b92b500f21cbc13a8ed502360eac300820b118501e60638355005a4ad411e84131b721c4403c922918de1cac4d48f51087e0f4c1d6407985a6031c1aa802d256a0894004837b0e5601e464e8c230eda2b3439d86a7195501e61b186eb00f10d8e39a8fe9117e222499d8cae85a7031c3958355005a4ad411e8937028604ec6dc871105a61cb48398e93258104469d4811085a74ad4209871123060d8a063c0c700120b4a219c6bd1ca9031e016800900321ccc063837a817b1c9c35e8601272610cc4008649006a120c05e914910f90dee209918306f510ce4e6814c8847236c21190fe885b0a7c35644298b4e2f5a13cc6870e4e1af416a913104f100b673883b7001200b4169c76d12be0062016c009076e006434383cf0e6610a49cf802d1c7232746168ba10f6e0a7c169402d80121ccc1db801908520f3c216802d11f6394c91e8e150e323e4498c841917bd10b600483b700321a1c3998429273e10b45d38719220622fc5f7843322a60a7c3db8ca2885b006439d88bf085a2efc21987191efa4c645ca44338d0e2dbc610931909e630544868557185e17bc359442d8e7623143c988bf0ffe0064219842d0e3210f2216c687172a13cc3db829f15160c7c2169100887b454c20c829f1f221edc56544338d0e2f7c54c84f30f6e0c7c880829f085b14ec91082d088531c442028159018d0aa69148143027619041bc83570e221c9c35e83df256e0a147a641598d0e48ea063c4050e2226fc1ab840524521c448068fb702b244cc400823d05520f4c70a85c5018d09de30387270d7a4adc13e8f4c818f0e545ca86d305b61af43ad8277018d05660ac8711245210141ab81430276190400d8b950e32328c3889229080a0d5c0a1813b0c82006c5658379085a0c7c214838d00de1a5c16d401ba35a06f400d870a885b48a40a1813b0c820de41ab8fb700121c44016873b118a1e4c214806f0d0e1b4c16d86970d7e1d6c3ab86cd056e11fc29d917088530a143bf4423853e06ac35642e5946e0f2c55642238bf6088c17244218c0a1e1a1efd22900de18041ef440ba64a497433c43df84e21dfa1e6c1f30ef1036606c8db2879705f480182cd153d08ee01a823a82bf057c01b437580660dd21e4cbf905422b9a1dace130a25)) (q (ReplayFast.packedGroup 6 0x2a415a80791b5e127a09bc02100321a1c399860d1f0604c420a80af0cba1af430482db03aa04dc09e803682631834010873300321a1c06f84f3121a197206fcacb1e7a2cd2010c01b004100b634380df09da0afc34384ed0a621432010c40f0ede00b434a8e211eae008405cc695081e1dbc7108f57223a02bc99e93a5022e388c97f8f18809b0b9c1538e368043103c3b78695015e4cf49d2811700420cd41604039822e4272016c35908721dbc169840f0c1a00b422c8341048e00e402680b90532099205cc7330b81013631d8236807304c4343874f0872091c22c84310ede103c2258733007205f428585090a06083c437803128460cbc05c85c5047a431c7f790230566415414c81d925be01340fc8e6a841f1ccc0e2820f0b8a08f47ae90c720463f1c02582990cc639aa107d2c10c762ad49ac820e82fb10c421c8437081e07549d28117213a0bfc8ad41318872091c28b833f08b210c49d3876f081e112c3aa914b1c4234ec144836105020a641468d6f1aba33ac6a4808f05ee00fc4678d2b007205cc8f981df1b2100e69288a02805b0d6421884390ede0b4c20787330c1a11ac16081310e9e1a1c346802d014e142428184350072163c306817d039e21bc73c80312212508c05c863f0c1a182c385875d098614e20bec2a90c1a071478c9359017218fc39985c50e7622fc0be829b1bbd05f656588990d5e08444ff8a0d0ae2282205cc63b041d00e6053843508624e9c2078fd5038a02e411b402d88621a1c8be868d081e1dbc160846b05524e9c21c843708961ccc0ea93a5215e39e408b928f213a05148ad803905fe00b427e80250b963e749608ed9097e0a1432e881d04aa187485682f1046a37940be42ff89d6143c2e787011cc904c616987330b1e0d6421893a70ede452c17f840f1c4210e421b82d308d60aa43aa835b014e10d4732873b117e393c34b813104221abc56d435b881e112c39981d5274a045c94781450072172c7ce8cf71a66198c6a142ff886210e417f80a7051210d217fc40f05fe07521acc40f0ede3d4a1a7ce79213a3a0a010d0af028a00841614347827a3fea105c0a7041642c2197c9a3215d0cae39993e91e7a0c662da8a06861313cc0db85d285ff4e9408b909d22ba456a174c11510dd0b4e16982e5a7861dec2079165107225842a3836885a71dec207924d0dee4f0c8b288390a8e2572160c40f07aa11aa13cc27907fd0ace14c8e2a855347e419381ce854f084c4c642898d0e01bc9bd42798572251a13bc76d04c509ce222827328220c2414e426387e61cac037875e84a31a0c9cd40c78e561af413a80c6849f1a9c53c424d8d7a485a123c33f06624f0c070423d93e220dc79e8c08815700bc055422b8a6a122a114c76f1bad088e00d926083530c04295418b8d2e3cea0afc2f50cc9055e3b689e70ebd05360998a1e82871ac48f5413f882e49e209dc125055e159c97f412f85e61134406412b85ee483a08dc2cd1ddd044e0cb86e4820b1de422292a0818f180435d40bd95da4eba05cc7271c9e1b0c47b895c80f3053486286bd017101be36086bf01c100b63b7810508cd006e01683572452031c388801b051201e4123842100de370a03cc711018e00b41ab801b051248a480680791b860f7c2ee806f034a272c159832e80f300b491482911001006e0638727005a0d5c20292290e2201e42ee8143201a02f41fe801b133a110411e8421138102f6388802d018e1c9c1ab807924521774385813b02be15a475f9167022600b405e81a4822700b41ab80c70e220aa413b9132817b1c440168357018e1c9c75f8035201a1014914876d1ed6044c13b80bc822700b41ab8405018e1c9c3b68f6b2452403489982a9017b055c792407984c600b60638653018e01e438880bd005a157c42593a9018e0d54388822918dd00b606380bd06aa1c4403c83b7045200b44e28800817b01e405e93a90abe044c1e785cf09de2002089c00900f202f42cd92a30eda4cb40f79256817b02f40168ca4817b01e43b68009018e485c35e8db5005a0e5c0c54079818e194c03c83551f6e04ac03c8355018e09d42234079818e1c9c115812b0e22104c8c18801006a00cc0118565017a091c03c812e817b04ac11181a9005a0024063812b044602f4664811b198217c409f811280f31af43448078845700b46528223844636e406382230e5e0d540958275075d088e004822305823edc3b34223818e1db41cb827900121944016818a82572cc4004802d02560edc1e78e71018e1934660827919920bfc2f8813f975232445f88c350e3e0a9a095c3cf0ecd046e32680c78e22031c1e8812b1b76104c8c1880102360d5c1c984e707a5046e06383d10256104c8c1880102360e241bd86ed06aa1c8c32d86590e2200941b1847f256e0a4c76486c70a620622095c0c707a204ac82e9133047a0d5c273840524521c447e987690e42118c09f9143022e0d3c4c58ebf0bce055e3bc81c50a1d04fe063812b0ed21014115412b818e0f44209811b06aa1c946dc89370dda04ec1d8411b8826031c00487110cb61da492689e08223127c86940d78ef21442063c0c7080a1c44948865d018e093c89984051bda035c6ff81a481af031c1279133080a48a40958357070e17ec24d82850efe01ba063ce710826031c128865c818f00b473880d70012) (q (ReplayFast.packedGroup 6 0x5c424d8299006e0ab40d340399c6e0c0c20a92bd012a4cf408b820f03aa02bc34982c50e1e06f40db94990abe173414c80d7052e006c32c80390b8238540b99020841f105495e80950e02092c71b820f036e173c2758336841f195c1e08415257a025499e81170dfe38241258171093600dc1568e37053207540d3d15b0386032406e8e4700360a5c06183bb007217840d341d583aa17ec7049389044e083c01b41d58936075201cd33d082a4af408b80af0d2600e41a7832b037a0cba1ddc55301850e161c28cc487730ab415c8d22870b0f243b6838517fe0eec1dc43c9870a2ffc204876d221a4bf46594385870a0f2c62183c9176a106400d83cf16a50f261e48417070a006c5a983cb18860f3e99e812923c6204440991c3107615b493c43c1849624a21c2c01b16a60f2c6218aeb079e333c1c291df102620ec1e08cd9063e245c2278bb5082e0f221e0c01b16a60f3c667838523be20448e18aeb0ed60f441ef8cd705420f04475927887bf0f44395876b13090f4600d8b53079e333c1c291df1022470c40b888d15d60f2c6218bb521fe3d1c14f8cd710fe17b430843cf879e0f2c62183d115d50f4e1e58c4307a30c7c1e8841708320f245da43d180362d4c1e58c43089e20ec4139279053e0a8466b85fb024a32ca1e7c65719b10f2e1698cc4879324c466243c195d60a845a983850d550eee4b88cb287733b346918cce876f03b48c743b5803608421d8c47109ca3db404f43af96222d1c18f8a7a875b197c27443978216079212bc25717a606ec00d8b27004a31ec1d68397082a37b463343ad8696477c71f881911921cdc4d28e44872f2aec0dd8c7b004a006c593825717a60e4c607864d18e61c5439b88bf104e0e9c20b8397170a24c463343a7a1121e421cbc25717a606ec00d8393181e2c9c63d8719237e3a4439b8129117e23244138841267a3a5c55d4257872600940dd8c7b13260e5c12b801912e2317212bc4091bda10fc7a88f49179a06e4168825705720ab40d243978812009438781bb00362c9c63d8225237e2e143958f4906ba319c91d876d0d0a1a4c7b592e6872700941b1c70f0ede0d8a168c49d00d23b7212bc691131211541ff416f8782097a09dc3930276300c3b7839718961c3c1b1413b82de04ec4be83b9189104ee09d8397189605bc22580190caa314a0b7c13b189e0e5c6258257189a31440b78aaf063e37ac1d3416f84ae31340b7881911920ebc7638c5282df0e5c62586930276313c225870f04ae31340b78bc7080e0b44629876925e90b4600c8f4f06c905be09d8c4f04ae31341a591e3075e314c2b780b082770eb46288257189a0ebc629816f0e2a1cdc46287931f522abc1cb8c4b12fa04ec623416f872e312c342870f04ae31344bd89770d2e47ac14f83ad18a21a8434f83b1155e0c7c0b78c530ed2275c20b844f10761d5441383eb24f22f1a0b7c31f0e2a1cdc3c8919d117e23243ff884105a206b4073816e87630e5c6258257189a24e45e3834b0cb2314c38a913b22d10ebe1cb865918950eb61cb865718950e9e32c8c52872f18340124395845e263c8ef439380362c6a12bc64d0049090e43b83f3147e0382113c257048600da03dc22700f50e262c8816c815b144428680ad093d0e1e7718a3c8703103c1bfc77b25f10b963bd855905c909ee20b827a86fb1b644dc437b81d2252a1b8c51911990dbe8cd88450b06149c9eb8dd286d34e043af4363881e48d219ac33518e10d6e48f8d2a86b322dc3244347a0f6149c841434187923b22197c69300d20b0a195c6930bfe090c30d40a9815e1a5401c90af28ee02a41da413b8bf6382409d430b8526186a17fd277098612142e742f7810a380215ac5f311250ace20b8c60818f17ec0924077818e1af403b42af8d2e0aa62fd84a0854f308418f8aca8513126c24e873e820b1cbc0824265880e3d4212ac48f22b909462c683a6817b1a6405e423d8b86457a10dc35d0856100c10d423b8e961d4c235423781961a1c05384f301ad0756278916682fb0dc40be41b5881e0d1a016d15d005a3dc48a24165a26220d4289411184ea3b52082ced5022a416206fc165248640a2042c3f30e56041200ec01d005e044203cc085015e01e401080190672298c4c3408580f202142a78549004200643b580df08123f7c41886fd0489037e03c80850a96008400c830d0036037a042c0851c4e01e2050c055093d0216042801b06560084399808500f200642e580a0810b021403c802100321ccc11e8e14810b008400c8079010a0286343876b04a21ac411e82db0dde194414b828109860282042c0210032006c3068237010a020c0cc81b508120dc424f8254836b01e401080190c1a07540e793c504ca140424f823b05b606d418542378042006400d86870c1a0a24204837104ca127c056823685130d1c03c86510042006439985c100361a1c3068265093e448401a82db030e158412d86db0dae43f4710811305390996010801904ab451406f423d8ed61ac490a42378a2213cc06f4235815a383201cc0af082a4cf401c81d0841f0abc494407980421ccc00c80790866083a109c4092475083e306865c83f3096c109926482fb13cc34387c6826f0e541b84079803601e2098c215006d01e609b802102620064399860d082a02bc32e90af0d0e243427880af082a) (ReplayFast.packedGroup 6 0xb49dc802117d22e845c58cbd069a1cdc15088bf104e22641f481ab0baa138c33585f3197502e63b78558815b00b438a8737117e226484c802d197a3bdc108408380362bca036c06d01420f5c9dc808313220674036801b04222d1c579834d015a020c01682a107c620ac44e806d1f1e194c5a140ad8eea103c20b8464810701b4026802d058a07540b8406f805a0b140ea8bf080db0d8c0368cc107ae013401682c503aa2fa40ce8cbd0542103c037813f02f101be016804d081e386c16281d517d2264465f816f174201bc41483431ff22972037c40f07b205e411d8417087210dc18a806f03564b2c41587931fa21b3a037cfd5043901b6207804d00da386c01682c503aa2fc40378ae9199101be041804d005a0b140368137041601342078e1b015201bc13584a0815309ac092406f809a025c184806e8107103c026806d1c3600b416281d517e22ba43158cc880db00b4117804d058a01b40ea868717e2235c664406d833a00b416281a5045e01b49dc8f230be24ebc448881920220db42bb81330ade46143298a5f174636c438f8c8a80e700b4162825c80db00b4117933b110e17bc34682c5034a1d2c026840f07ae161c03693d502de26ec5d290e50aaa3bb2036c3d7005a08bc99d8887238601b45f7834b05420b3c1f1831504f501b63a5802d045e4cec44488ab112220644438897009a1a642b893e50d9e138c18a82c11d8a2d84960823c809b00b4162801b166a0134343868d0d22041c650891d19463274117806d194a194c05e8c9e80db3cf4016404d80362cd4016804d194a01b464f864d1e7a3272036c01b166a0134652802d1dee0d8c64e404d881e386a016c01b00da0134652802d00e60cd464e80af0d2a2cd42068ee2809b0134039802d1d76020c00d8487077e23cc37d813b015e1a54207833b257a42bc0db85cf09d6387a041c02d017201ca026c073005a020c05c804c810700b4039833500da32940108c9c809b01cc34a802d090e1dbc9d886fb0dee43948258f57065a0132039c06d005a2b7c039802106c62b5a039c02d077a097c016406d805a4ee4386802d0eea179c0368a99003629ec1a583d70b0e103c565923515ae194c56c8a8b27861c7403991bb0aaa43944dd40738e1a00b43ba85e700da4f0c1eb85870ca6103c565928b033a08943908361041e44ac4dd85c321ca06d4160856705025092036c981005901262d18ecf0b1d00b60168049010601b403c8c35175202b465284150c8901b60168049010601b461a8073199232940578695082a2f3400d872b17e22d241e7834b082e4f7c11289290586050410c835f0266484c5324073994a020c057897122ba2fc42478073110e006c98c896d169232441c2834b115d01ce652946d12da0e12036c02d009201b4041835d00e6006c061829f056210545e68ca319420d9464f8807015101ce1ae913f0d2a01cc06182ab055a09948068339037231940d38e36818710544948401044a06f47718b3480e744fc0578ee704a6030c0398241077224a2061c5490a9e10ec15b406d805a0124041806d018505c600d8b00818725945ef8415130e006c5f78b011dc6089471b831501860cdc0db92bc81872f7c9ff84eb085239d4061406d805a0124041801b00da2cd4771822502e101b601680490036261c041806d2196412c8728227038208947798b4312da0e1c2d183191d9e2caa0e0d0e52096432c0e042279dc608940e0c3371c6d01b601680490106157c0368e15038101b62af8555015e2cac5a3873b117e23144448793044e08940368f9b2679089e30a8255070d020e01c8cc1010608cc5f4822700362d02119c039179a3272113c039193a07042d18e391d9e32220e0d13b279d020e01c8cc1185a327400c8ba112e22fa400d8083168105c689d8141a3c620448e1834b082a24a414f83e903564af2056cbf10106028600d8b48810710641e74049805a2b7c5528acb03aa2a644d7873b117e209c041802d1596075456f8aa501422b5c00d8a7b15320d2c4d78e3f044a193456c873b117e209c45e93cf00921a44387872b0cae4c5c056861b093a0a244ce820304de08e414f87e307c60fa43e6841d282502b638a85ed0ade1e2a050cadf003629ec56580a115b225b456d89af0e7622fc44493f10c1a0502050cacb03aa2a641a58ec70e2a17bc2d5814881072a2c2118018805b196c0b88913154a194c56c8083151600b43b480ac805b1c7400d8a7b03aa2a6420c834b026e108c41488270686207c41d9159072211440948175028e27d41ed8659033e028401640ad8ca6196c05681711226075432d865301061c842cb40ad81ba0d02041cad903aa2a6400d8a7b06962b741e28769041e44ac32c85c315ae5174112822703aa04dc279802d091e127c04182730d0e02b429d81c10d2e0afa113c1d51532006c53d834b15b22b743b4865915ae517411985ef004a0f149ea820f05fe2b6c6318e7f0d32105c22285330546089c0d583e5110a20a2113cfd50d8e03847f890d5204e029c03584a91e963bd2107d31927fe0d020eac9710349069e11a807282e3244c565413b9c6e137c17340d78b4e16c409d40398e1e26dc1e0820f267a105495e811703aa0254057870f0072089c24d87c522ce3afc1fc8e4726b100e632b933d082a4af408b81d5012a38dc01c8edd1312))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0058383009a020c00c80a0805b01b40058383009a020c00c802d015a331a016c04900e601bc036802d0106002c1c1804d00323d1c41483431d8a02a465f404980e6002c037834d009a020c01680491fb230b2056c65b199102a632d8cc080e7195c036800b0706013404180190cb2332a037c06d005a0b1404181a500160e0c026801917de2fc4037865517d101be005802d058a020c0d2806d17de1a341c1804d00322fc4714841316020d247ec807280db00b41628083034a01b40b8802d009a0b1404181a500da002c1c1801917e219640058349005a0b1404181a500da01cc7ec8be880db002c1c1804d01060064016834d00da02a40248c35054201bc1f1841713ae1a5c0568c2d11163b12056c04d00160e0c04180190152196461a406f805a020c0548049054201340058383003230d4036882910560d0c44e8ec51f1e30b4325806e815301b4016808300160e0c0268019063e10649788e85054232f432c8cc880db02a400d806c8153002c041802d063e4bc415083b4810702b432c80b901524c6401682c503aa0c340058e15017a332c0418bf0817b02e405680a9005a0b140ea84f324fe0a7c1548697061a002c38c915314762fba05cc0ad015200b416281d509e649fc14f804d00364c640058383177e01b432c8c351c2a3e0445f8827018502b6054896d0d0e002c1c1804d005a02b405c834d010601bc616807926ae30d40368769273d02e6054896d005a0b140ea830d0d0e002c1c180b917d201e45f88769017a4e7c58040ad805a0b1405481d5061a1a1c0058383009a2fbc6198cbf084601e44148ccb06861da4762939f168d02a6343800b070601340168c21015a2f7c20c80a9193a01e46528769273e2cd4742865b194502a6005804d184202b45ef8419005a0b14054814323d6328c34b82a7042e113a054c0ad17be0134610800b005a0a7c05440ad809a002c1c186d1194a01e464e80c7015a47aa063c04d005a0b14204800b07061b446528079193a3d5465182a70e321a5c1c640ad85723b342fd93890e1e102416d80ad04f200dc9a187590232073a056cc7905a102a6978831f0cae328a041c31f08321e64211400b8016020c01680c7001602a45d3831f172a01340838ba9003201e42798ba11b82193434b8b070159041e08386530159041e0058b95005a0b140ea8b6106964d5c32c8ba0818f002c0268b6e815b002c5d140a98016195c5d080790cb62ea2037c04d185d01260268c308017002c024806f0cb20282037c0490cb20124037864d070901be652806f005a013461a80490cae332c056882b015222a466440a98cae13cc054829f0187041c97540ad994a01bc0268c35005a22743c985711f520abc6644049805a012405680c3194a33041ca806e8187196c38687690bce013401680bd185a32fc18f80c3107e113c20b8e7e81872fa464e804d185a00b4162889d0f2615c48808cbd0a7605f205ec70d0ed2179c026802d045e4cec448881923be2efc2448bee815b006c0508049168201b4026802d058a196c5a383af004a3f041fd4049809202b432980a0815b006c5a14049805a012411780ad193e0e14386876901720d2c8ef8647102e123c40180bd1fb2330a05ed24d22ba026c0e4842d11fd02e601682c5193e07545f540ad805a0b1405680b9034a075421f86bd13ae329205cc65317e102b6016834b1fb2194c652896d1991012666086531975002e02480ad0ca200b40058f3d0cae32ea056c049005a0b1405c81d5061a002c79e801b009a1c5439b88bf1026209c05e8c2d17d2477c05682b3074d02f632b8048817300b40058f3d0cae3272024c02d00163cf405c87370e761c5464d8049017a3272024c733009102e6016800b1e7a013416288bf1026209c05c865f034a04dc08580c3177e0a84063410b805a0b1432f81a50e662fbc1a591df23c60a842fc83e3025206ac0f1810b082e3f5499681af1c8a17043e891cd0b0a04ec88a849720dd04eea08874d039d030e016872b018504de026802d058a327465182a71bd602f63268c9e8173232442088c50f2600b4395804d058a02e46108ca3054e02f205cc8bf104e00b4005872b058a075405c80c701862fbc663861f25d5041e0d585d2818f23143c988bf104e204c0268bbf1866478c975927903c6042c0d787d508d2109c18082f30d9d02e601682c503aa23143c988bf10263cf4026829f018e02e45df8c2d23be0b1c3678697055230c2063ccbf018e331a05cc29f011e232442088c50f2622fc409802d063e1a9c7d49101035a113c3db830101ea147c0ee807313a237648c7400b80361cac01682c5166a01b40ea800b04220c3498c8b471656030c39d400b8e66006c0168b3500da1cac0058b47018602e439d40c3863e23144648793108202f635a8fa88017006c05e88bf1192226400540bd80361cdc38a86511685002e4168841005a0b1459a81d516020a8403680bd082e113c22883e307ce0c5c0ec86f106a6199c3358525063a002a05ec02d058a2cd40ea8b010542208c8c4818b168502e60248b2a80db2c44026c0bd009a00b416281d500da0d8c05c93b900422fa45d08cbd0e320a849e3876f104e226415240bd809a00b416281d500da103c1b180b9017a1bec94880c327720082061c02d17d232f465f82a106ca32ea05ec06d009a) (ReplayFast.packedGroup 6 0x3403890070cea1f6c3d487dd0f86076c000805d210216040aa8005013d011e023807181ce401a023c047001a420c1f6900680df228407291dc80db0bb40704015908a466c257801502a9017e07a800d00764a7a028c11500a20634037405d8332054a02dc7a101da00348ff904480a7017c890847b0d220714326938a805b15fc8414027831a1ee2007c1e11fd50036803800f1f4e05cc0ba8f41001a38d40288001010d003e0068e3502e6009c08e802d20fe003c000815320f2419c2bd8dcb05260a6483d804f208a41c476d82cd141500b60138095001a38d40b9800105264f040278299208a3d0476d90710306022c073920923ca420483b87a71b9648e483d9083068e421403581df1bc5003e8408183001e3d02013c00d1c6a05cc00080271e82060c0169080809b0004016d28521063d04000815320f2012c7f58d5d00a6013c8228edb01ce0ec483e829920e248248f290770f4e07c40b4816b283a094483d8347045601ac4f482f52109009e0068e3502e60454007c01b251d00360b98075030206141888f4121020454006800f0b220e240b5810501ba1312007c00d00ea061484081811e820c440b98027005a006c0f880db019e420c0ef811501da4274007816d07561c942e3400f80ea4f8c83c90771fd60d1c83d811500ca35742bd858d0b26003c76d805700b61ecc9cb862e805b01d41a3907b03023d04188811501da05cc0b5857b0036427483c93e300824b4c944402780ea06148408347001a420c0ef81811e820c440768173038a3b6c833858d0af63cbc83d811500ea00ec013907d005a01b475c402d8af61cc404a907b1aba4ad410a805d021e262c111907927c60b145929288804f419c2c68f2f0e62025408a8d5d1d7e188495a808b20ce15ec0f6811500ca000484e806d20f24a2442391b70f5246e46e882ed132a41fa006c075030a420484181df03023d04188811501da01940b980011aba1c243818707001a3b6c045803b005a0e0c1d2835d06be0d5483b909d20f201b4026907b068e009c0398feb012a070c0f69067258202ac4ca857b00e2188483f827f141501ce01d908303be03b41d8807320f9009e06d82ed004e46e42bd91b7251101ce83b803b00ca01c40d8906c80e3022c15d8283058a421404e83010f1d01b608a909d20f200ec03a93e3009b164489883b120f900b60068edb00ea061484081811e820c4408a80ed02e600b49288f2f24b20e2406780db0af641ec1a3806d009901be00d8144809b3fac83b800f20f2017c0a2837306ae20f4822846d08fa01c4257907d20da211c46988590759003e237922b095d003603a81852102420c0ef81811e820c4408a80ed00ca05cc00681f103da3fac007925907120d1c83d857b011a41dc06d8057012600046ae81cb00b6087c01b846d009a12bc8db91b905e60c04838908505ae1b7c15e819d04da172a02dd07b20da1e240b08015236e12bc026c2e10a0e4f8a007c057022a0982006c057062204540b982610059000602d9083200e013483f851d001a038c045854110ca218c43487a90fbe07f404f8001008a00ec00790451c6a0a2c83883170145016e0538eda809341f404882fc801b013483f80cd1aba003484084db09aa133c71a907920f603fc07c847b024e41c476d9007097e421436582f52106016c0ef88d1009216540338fa680b7013483f800d2102135483c84db1c6a0154267907b08f6033425f91230c6e049c05c92dc8093013483f851d0116038c3c6400d80de013483f80cd00b60684319857b0092420c07f80f920e23b6c80380730f4e21e4006405b80de013483f80e3019a3574842851f210602a483c912308f64b6430e81930c6e15ec2c88fa700ce07a40568e3500b641c407d8edb200e0c4404580bd1e82017c05c907706020eda05ec7bf21d502e606480cb018a1bd439f87ce80b7032406580c501723b6c02d86f50e7e1f3c96e40b9809a41fc84286cb05ea420c0f480670a3e038c045940d0352220483b86a90cbe07dc0e6906c815b013483f851f01c603fc07c90711db60bd4045878f00e502a6026907f0a3e038c26b8e3501fe03e48388edb0d96185c039406f809a41fc170907b01fe03e403584c920e23b6c8039079011601cc3d3806f210a0bd4007908280df01bc84140a18d9244b2041c1951f4d01be07f907101f23b6c026907f200e01cc3d8886b0a36038c0ef85430d9201ba039d1e505264112037c04d20fe146c035807320fa015407c8edb0116401c07f907101c60a4c8228045059a01bc3d3809c80df038c6ae82fd10ae41dc177906d0cee01bc3f3407380aa03e476d808b200e03fc838804d20fe146c03580e3019a032c6ae84750526411402291e5059a1e9c8cb884305fa0bbc274907720da197c363806f83ee1d743269280809b03f40808edb1c6a01340808e3500ca03f476d803b0116401c0819071019203146ae8173030a0c440c0802d21023d0403181150af6164483d83472106077c03782950f36472442282fd06f64a24257907720da41e423682510442017c01b406f820238d4803818521020c44064817303023d040318591022a01b69f1801b21390136949879d0f52040471a80fd1db600ec071809e809338d483f82e109ae448c83c402da00e38d41888181249e3d02005c02d00da002c32d801b168d)) (q (ReplayFast.packedGroup 6 0x1f24176886b01420cca023c0f50a8200be9378868805b012c017804320fa011c83c8471000a3d048418523009a3b6c024907b1bea00b2024c04320fa148c0008d5d00923814046404d88e20b741c540498a5e14240e48db30eaa154c3b885c0805b00b4021907d2106148c0ef809100d601248fb404b808641f4023907908e2420c0028f411fd647c43eb886109c9012607680f3013900be023805a805b011c83c80a3009238d401680010af6009c83d911f0046021c176852f005e038401a8d5d032a012c7f5808303de3b6c83b82f305f20c04838839b210a1fac3dd404b809238d4841802d000215ec013907b223e008c04381951f4e010c83e804720f211c431e885d09c9009e84180050afa01442c18027009a4202024c075005a15ec02380431aba01249f1852f098a18cc31b908505aa177c18082fb20ee07dc8364049808e02cc0028f4120f2012c006807d0f421f7c02e402d816600147a0804720f2012c021907d001a01247d380531c6a016c02f907b27c600b202fc2ed000214bc2c8911f098a00bc95290770c660c04842405b814641e202ac1952101014e0248fa70136000417982ef05ea41dc8369085012e48e2024c0bb05da010c83e804720f211c40028f410096420c29181df0122003408490eb24e61f0442c80531c6a01c476d8055009241c202ac203008641f41459045040e41b416b83ad0579012617982ef05ea41dc83680492109014e89c87a100b5011e0238fa721060154038805280ab15ec2c1805e808f011c71a80551fd602540f6806d00de4202036c0ed00ca010c83e90830a46077c048800d000201cc03683b680df01bc83d80471c6a00147a0804320fa25d43cd8843117501be2c884a280ab38d40028af71e81011e021907d2106148c0028f410f720654840806f008e0e5c7f5404780aa0254023907b08f63cc48924047a106010c83e852303be0244006800100d60a4c14c904520e203cc023918f20ee0bd491c908480df15ec2be805f894641ea029c5071db5010e02180532105010e0538edb200e00147a08015013e41e40258043001a017c0378e3480a7401c0538edb002a010c898808d0f821ea402940a7a00e420c0ef84ff20fe401c07a800d03f61f6405380a90fb2029c055800d013e41e43ee91c91c9638d48db9083200e010c00288b900a2009c1b7804d809a3e9a055c09f20f21324054d13120f5029e2bd809f20f2010c422919b117241ec046908280df4f8c037409f8a02027c76d40a3800a3d042ba90808087010c76d90810146140483c40a3800a15d47a04043a00e010c841409f89f60052021c0051e82010c00680e707d9027671a809b853241c2039c0051e8200f4006852d0a5e41f483d84d30afa00b69b0807c802b026c83f80051e82010c00680732102027400a802d00de38d2016c09b013a015404f802d2649027e83f907b0a36026c0399081013a005407580051e82010c04f92d50f610056267801520f502760399081013641fc07580051e82010c006907d013e1ec4435809d1c6a028c267907b225a0a6409390710d964212051c0051e82010c83f907d01d6027c3d8886b0a32150204ec4db00dd01ce83f80eb000a3d04021800d00e649ec71a4073813600147a0800d0002054c803819500e5026e0028f410aee41e2046c0051e8200342bd859126de3e9a02ec05d200d005684191310af64c9423e84fb0a023b6c0468fa7002a0154798408d800a3d0400681e91f261f043d4838b200d020e0028f41001a01ce7d381db0ab501c60028f4121d642543e0405f800a3d0427f80531db61eac3d687a90116039c3e187df00e23fac02f8dcb28a63e9c2bd90ea80e30034263405fa0f601ac0028f41001a0004841834703be01448fb8f9305da3e9c0f6899480bb00340fd81df2105016e00289751e81014e0028f4109fe0e2c76d40518af6160c01390671f4d01260009083000a3d040068531200e116c07981df1fd607ec96491f0808f0034904844d1db607fc28080490fb1009e2be858301064202007ce4b24160dc2002c0270016426c006800f20f2009c83f80051db6401c0e28feb03b203d40fd87dd2392392c71a80011165009e0079079000a3b6c80381c51fd607640e5800b001a35740138e35008203b40fd87dd239201f426c87eb2101009e0028edb038a3fac02b800108ba4204043818d1f4e043427f907d210615fc29181e4801f001476d8507000a3b6c80381c51fd60764006907f01ea07ec3ee91c9004e003c71a82e12401003e83f802720f6146c803800d01ea000402e9081099e003a013c00b0002009c71a805d0bc900b63269120804f001476d9007038a3fac0ec800d20fe03d40fd87df11c6016a002c00b0136011c83c80051c6a401c0138feb012a045c016907f00be17a417084db0e9611ec840878504b242742dd8834805b009c7f581c7200e001471a804720f2002c6ae802d210214146d9402d8076039404f87ad21061f7c6ee4027a00e001471a803b01ca003494184c6802b41fc71a84db05c216448404005a00e001483f800b008e41e4038800100ba420404d800d0bd61d340e8805320f6133c28d800f801e01447d3400f83b619d42c080150fb10016023907900e2000402e9081001a009c7d390070cea1f743e1800520f6014c016800e800b011c83c80271f4e) (q (ReplayFast.packedGroup 6 0x6c021808b00421ffc04792ef0cae01bc4de40618ffe0244010808b011e248497789b100c2278a048c091013e4b9444d88c1014d027e00480210896006400d89d30eda029c45f88271d1e0282048c09f0152022405388bf11321ffc00480210116023c04892ef06ca00e449240918cae024404789eb0be619aa04fc0a90112029c45f8899104e006c004802108960064048808f13be027c1b285f3087e278c630866c8153029c45f8827001200842258019003619344ef809f087e226419e86971355029e03e800880430024010807d80fa1cea051c06f1299027e4cf8932813b209c497891512c5008604e80a70041010e48789151222010c48d40218042006c05140218012008445f8827122a01bc4d8809f12c5029e9dc809c814701bc49740a1842224544b5409f88060dfc00540678036243a004c0a100161c343b989b70012006c053809f0ee61c3403380b5037e00144d84067813e1dcc8aa80670145027e8aa8409013e029e002892e813f028c099809f000a258a051c08b011e23bc47388ed122a20ac40188ff25de240432b890a80cf04cc04f891125f2022c04781331c7a027c4b3400980161dec050870d010616fc00480a300ce243c4738133013e24440df80a68147002438680a311ea31d2051c0830b7e1dec054840f1ce61a1c97c890901462402054c2c50116023c0998e3d0266027c053c083001216fc2078e730702259c4d886870f3d028e045808f113d028600580051385027e9818914813b25bc00289728137172c2c78d8e812b42a485f844d203d02362fe9046810f347c3aa40859f86014c3854083a882002a03eca51001501ce01a82db1edd01c600d83dc80df001400540678e1a26da021c97100850186780830c80a7047c029405d805e2d62026c1130b95005e01f91ae801f4a8c90b85b9213626b402e4005800a003c3939043287e3804172804d010a13fc00b404d801e410c7008e550d8a1db403085d8800b003c3268005134e013485d82e51902171a002c00f1caa1b143b685d920863804002806180e2174a002c00f21763804012819b0332410c7f0817305ca3954362861d226213fc27d80670b9a1de40eb8061027a00441d0820304e2092413480051b8e0bc40fd919104cd019e0078e550d8a1db42ec904300e21742026c653001f1ddc0078e0100fa0d0482189571cfe1de40f78544801f019c700807d001e036c3bb83090d8d003e0338e012086013470080831fc201bc039800f0e021cac2e785d1268e19740468293010d02360cf8291010f13ec27e861a801f410c700800f0ef101ce700807d0dfe20cc0394083a0860bdc36a90ba80cf4d4438085cf0dfe38048218ffd010613ec27784fd00cd020e76487770cb901f62968531089101ce00786c726a101be85d8e0100de1c0437b85d1038e0362037ce01001e1db43b1904300de01c60f7877880df003c2e9877709e6055a036ce670af1019e11f861a80c31db420a8695223a3884825800f13d9017621c912b0e421c34951805d00be4754090803308be166202fc59f248618cc46f405d8ee60f1c217925680b71c84258405580aa385c0798e5680ab03bc076901680a70e640b6405194b616cc62f404d8aa21ae2025c191258901262a5800a808f492c3b1402f967a00a6005894100522c6401782f715f100a61c08028805f00bc41780290bf6049414f915312e22c22017c82f005200bc021c6910e1e00e40ea8c7500320d747a183f4805f00a4348870f005e006463a8b46805f1cec45f8899104e2c24108802900722a04150802f16664b04271866b0de21f841f4402f96120844014803915020a8439d88bf1132209c5a38b27005e018401682a516a100be34b814a805324f449f8b4d00862ccc2d385570e2e1ff445f88bd111222640238211005e17c49d782e30932124c3c58a810052082458482a1163e0d4c7fa866a808f2d1c59e8b4d00f2250401683f3046e098a021cb4d04ae16c439d88bf11124fcc5ae8b3c805f2414108402d8eda002a013c0350046096a00ac0f52251003e9a88313254100360c791fc8003401c01680151db6003c83c907f0002019c032806b1f4e38d483d804f032a179414c812720e2421436589d50cb6194432b89d906a2037c03c89c68003420c016907f01ea010c83e852303be0244006918f005a003c83c908320fe03d4021907d0a46077c00680471f4e01240138127210a0bd483880010d9200ba013c02d002a3b6c83f907b004e0b842678055009d009e021907d08ea47248db802d20fe03d40028f41001a0ea4013903f1c690126016908320fe03d40ef800d246d011e016908320fe03d40ef800d008e41c402586c9000242143df80051e820424007907921060034024400185da00b400a8edb001e41e40008d5d06020bec83b906d05ae142c22b8344809700b4841907f01ea010c83e852303be0034017c02f0a85011e0028f410212003c83c9083005a41fc07a804320fa148c0ef8091001a057c84280470a86219c3e18049a1d6374c2bd8c5720f5011e0028f410212003c83c9083005a41fc07a81df001a0c6c0ff81270fba41ec3e18dd2801f00b400a8edb210641fc07a804320fa148c0ef8091000a3d04006800f1c6a013c02384d50992420483d819505320a4c7d3907100ce04240af9085034215ec04685bd1092) (ReplayFast.packedGroup 6 0x168c29d875d0eda37b43908385000a1ca437f86f7017e01a4247849d093600dc04883d5010a0f340d58089002a43e4428882717ce2e7c46d8c2a81131c8439480888123002c0028721017a02ec05486c10a9a1d7401c87270e520c8c3428657070a1bdc63a8345002a02242558095185500de3bc82b90122056c01b40bf80721a14726836a8153002c05e8ded01761a143b686ff26ba370405484fb0c360b643b240bd80161db4979912681771c8439487270e56002c00280190fde02f405f838501761c4c0128cad092a46141a48b9e817f0064002801b167d006605a8018817b002c32b80050e4232e400580050e42006c59f800b000a1c843958b9f001600143908729190e002c3908727070a001405e8699196d02f61a487210e4e0e1400580050e521fbc3898015196e12ac15a40bb8bde17cc66940b98d0a0c2a05ac2d3001502ce43b87270a9a2572056c1351c1502ae0ad81f3022e067a054ce010015029e1a491591022206c2c492a0802f1be438793728013002400b40a580122772051c0091c49028600482fc813f002405f4099801251d204bc0092819024e0048de0811b00248bf408b8012233a044c005190d020e32d802880e300ac764400f8e4210bc014800f008f196452a400f802a003c390842f00521da432c8c7f07ae194c9dc8ca703a62e5c0238e2c80bf1c843868dbb254616e490b839d00be4a52033c0290cb232aa014c015003600a459e800b1f0e244c6428ad30b4a08bc309915514b100a601489130036019c53c831f0036005424a8fc128da194c59c4067802a12540338071111e22444388819010627cc2d981331be215e2041d155001501c600a849528da194c5674067a00a0052014c913002a006c0148b0f15461254117801b161e1da43868647037e2ef2014c0670106168c00a8495005201c437886f30c1e223c438857901120d2c099814d04362842044c01b27722bc2033c01b00e20d241a6806680e3005400d802900e202240058653001e2ce406a8b288113020c2d180150112184a038c01514a6003c3298070811300541178acb0ca6003c56780d5157d01c652380d514ad019e4e78afe802b0054012865704ad016659e8ad31e7a32aa00ac0150072009202bcec10259014e3b68e8e8067032c06680a4802b06ec62f8393002a2ac4602831f004a015c34b80330e6e1e4420b8c5500a61db400c86a70d0a38c2019c7150065015e18f815d0719014e39587610eda315201ac00b051e24aa00acab1180a2f2401181bb18be009418f897f002a00ce3268c58802b00241a5871522d21e441c6919d0ae6107420d869f002a39ba018d1df237e2d7a011c01b1639007e004831f220206b43fb88e501ea14f409c400d8a46149c28b82c5001a008c0338053006a007c27f8056803f149c291800d0046019c02980310732065c00f8673205a0f142e340318a4e145c291802300ce014c0cb82c5006a007c3398031006647540b480590e9a02243a280708113065c8ea90f280b3010c3378db300b21b744dc40598eaa010e3a4875108ce496a019c11f024213fc02b870a8063065c39e85930b8d007e29385170a46008c0338053032e007c38083a30b26010c1ba816c803f145c29385230046019c02982c5006a13fc02b81970e8a007c1158043064e24c42e5401f81320164018801f0066047c4ce84f880b3065c8ea832925420df202bcd0f1ae20b246bd4035832e0c3c33b82bd006200d48ea84f9000a39fc2e54053858a42a4029880f09fe046c828405389fe4c22011c023219a16440d0402380ae008c08e81151fe63da46e790328047015c8598da3032e0b148ea90df00460164833805302da3fcc8198383073e0e8c845923f084a3da485089db0e16174c897405980ae42cc6d182c50b1a164c04490a105920b1c77c905b0126016409840898b2616340cb91d500ae368c4ed830f05be40b467e885f07de21ba011c03500ae368c0cb82c5011216342c980232142276c18782bd059640b433883ef1b66172c3a1924c8047008c6d182c505920b1c77c905b0a0e02341114089804600d40cb91d521be419c0b68ff320660e0c1cf908b247e10947b490a1028a217c1654057832e164404580331bd21c342e3400d8a46027c86b90b700ae022477e809301fa003491c8f7321c6229481e400d858a022477e91f9038a072c0069063058e429418788152229022616282cd0592418c97490a480af148c2938089013e435c85b82c50142015c77e82cd20c640f400d80611ee604540c791fa80af19c44ed809701fa20840f6903d1fee373c7b9818f00ae006c91940a1858a49fc85282c9058e3bf483180590d0e006c0fc409f8a4e148c8da8088813b18cc32e409187e20fac1e6408fa3fa0de47f3408b8b223c32006c1150019022616290ef216a13fc77d82cd0592417c40790a2810b065c037873d00e101be0cb925b0109019e24192a680c3439c4ba4043832e3cba014c0830b7e002a010c06f14b500260048021117e00a439b87150112024403b8009004222fc39b871501120244126800a8053008445f80091cb6028a010c0210122022c047806f0036027415880af05ce0a5c7724021808601843ff809100420024045808f00ce002c47f92ef003624bc0148f010a9605f2033c0671236209c048891512e22442021c8270012)))) (q (q (ReplayFast.packedGroup 6 0x1d447b24037805600d400987111a96007c01b8d4f099a353427d85071aa2340c290803b1a4e012c68c80611a6900ee0038d4705e61c3c38881e714721ef40a78d18806f001c6a380ef0c72068c6a280311a4e36dc0bd8d3480631c340cb948c805700ac01a861d0026001c00f8031006e33dc6bf8da7099a36742838d131b1e08341428d66806f007c0098007006e33a46768cf105e601ac2658cef09f6141c6798cdb0a42011407482cd232e07746704037803e001c3a8870d0e9e13642698d991af6141c1758d0f059a0ddc0b9817e8063338c6a784d31aa900be6b0820d1a1900ae01a86f70e9218cc3b0402782e6001c0cd819719ba347468d8d211b7e345a009c29104fa004c6c38ceb00ca001c6ba80ef0e1e1c4400082f111c63c4c6c484fb004a009c6c5803b058a14841bb91971a7607d46f24013949600446758d89099a007a008c70f0e1a0272003c02b000e004c3a7816511fa44c48b3800700261d3c898816511fa143488f870f0e22009c0184007852e362414b801f09a2363400f84cd052e01d4003801106ee00966c385071a11004600981730049001e14682c5002600bc14c8011223e44c425192fb0c3a00c46718cef19e60a040d08ce519f601cca0d8ce7000e1fb2018c0130022128c01880130e1a0a5c37381a1006e05cc2d49140806f34ec08186f70e92080422592bb0ec100c6020803f1a99004600e870f0ea21c3414b86e70cba4e0c01b8010805f00bc14b8d8c805f0a640188173003e1c3c38682970502014c017865c806f08a43dd401d8e1e1d3c00e40339b22160c695403180261c3414b829900320084012c025006100ae14b802a804b33ac69d87510e921d3c3888025030207b41748086806334ec3a887490e9e33ac012818100c6021a015c29919d500960198d2a80270a0414c8013066200c400f803701a6037425e802b052e009201bc013048e033c14c8013067e0cc43a88749051a0a5c6a48ceb08ca34ec952835a802700c432880310e9200dc06882310502004c081802b257643d2009c2971b1a004c0b98031003e0a641408297051a014e30e8ceb0002352407884d123fe36243cd8633232a506c6c940138062007c14c8281052e00dc30e857b0e1a363404d8ceb000203c426884db00a636246c78d850c6616446c98d2b0a3e004a029d2bb0206380201bc0530e9200c401b88a700b207c41468297053234ac6a48ceb123e34ea02cc63b066d014e01887490bb100de029816700621bf401b40538dee1bf40298307060a2092029c03104ea014c00580578e9217a2029c70f0e9e0074015c6f90dee00ac1ac4037852e0442018c031006b1c3c386865c806733ac0bd8d3a80630a64017c2970e9e33ac3738d8d003e135c2688d871b124c9447e8510804b33ac011cd8d09a2362200fc0250cb20064005800518bd00660058023003e1db463e87770e660064219865c8047014c3bb876d003e31f43998415230600141f980330486197200fc005016a007c011828f005e1cdc01b80350062015c03c8acc80af02d4002828f0e6e1db479e86a7184500d63b68005003600d201bc76d000a2db43538a888063001400a85b1003200dc05a828f0e6e22fc4098031044a01a4247860d1192210445e881b104e197c5e58e91026a015c54b806d1545015e4628853000a00543b686a7145a3f842198094805f1ddc01180b50036001400a828f0032197c0178b9d00b230a456991bf1d96183401b85b1045a22fc45e88c917ca209c40d884100d900de38786850425008e029807d117e204c3bb8005004600dc02b805b17ca32d48f1834b0ade19340588cb080b7008c02b803700fa22fc4098005016a016c8f1834b00ba005456885b10ade3d643268ace80bb22fc44c876d000a007c3538c270ae20c8202dc76d000a007c54b86a71779015e011803987e64e2413b80cb0eda4e244f640238eee1db4002801f006e008c03e80b50036308c02c86a7159900de03e87770eda001405a8733003e006c02e8035849e2c3a011c07d117e204c00286af152e478c2bb8133006a05244f98fe115a201dc567401f806e002c00f800500361c8459f401f801600dc002872b0036007c03c8b36803f1c4c39087270e52002c06b80370cae1ce44648841117a21d44628793000a1cac00d80b500ba00e45948af1167224b4587802314f212ac64b801e806f02ec32f800b0eda001439587270e521c4c37b8037016a016c3068657010a1b4c06b8057044a01a42478735117e231445e88c9104e214c3c9881b108200540448091012b30946098f3521f102460488b9915122d7c4a485d7003d02461a48bcb1c16193c09a806d17c6007c54b408995a62f945ce8e971851015e39a88bf1026015a042c03900b7002c01b80050e561ca403c8c7f006e1cac005800500f22e5c01b85a70dee1cac00580bb0e2600143b6807900b61ff44648841117a206c45f88270cbe3a3405686d317c201b68a98e9702560e3a02dc0b5000a308a01bc00b017a02ec3908729000a1fbc39587270dfe0c8c01b80210b52016c099806d00d2123c2bc887310323fe45cf406d844a01b424780b90522054400a403780161db42f480bb01521b043ae80bd0d0a4e2400586ff0ef200dc0c3927f09f6186c05c8291015608fa01bc0bb015219dc395872700161b0405e93892176) (ReplayFast.packedGroup 6 0x345cf83bf185600446568039196e1934454838480231254559400d80021db40038be7136e2b5400d8b3f0e3e0024615840f06c6056465689c9196d002618f841927224bc4742844f196e0a7c656883f0dc247aa003c001037e3b34656400398fe36ec64e40019496000414d80028003002c00f80071aea00346c680f70012000c387870d0cba0a1c149861d0c6600046a48d8905e20834102851b099e34240468d8f009e065469d81db1a5500360018009000e35d4387870d003e0a4c008865d1a923624143861d000208348ec8d09004a1fd402784ff08de132c4278d8b1b1e14840ca8033096900262a580568007000c024800d19d600240068cf70026337c0cb802e801b007400980090006001c3a4874f0dd21b24387806526d600ac00680311bfa134426b801711c2049c0118da91af6475428e8d97004e150a018cdad005f1d2438684dc801b001c00187490e9e1ba4009801d005600240178dad0b22065c006402f800637f400380030e921d3c3748013003a00ac00486f70df6135c00b81270b32065c01140179b3a164400b402b9a6211e400f812709ae34b2013c86305e6027a00ec0090006001c3a4874f0dd21c340d08027003a007a009c0090006001c3a4874f0dd2007c00981a1005600769b687490e1a0072015c01300121d24386802799ee00762f485c0802f36646cd84d119dd004e3a78007000619440a38479264a1d2437481270a1900262d180088007000c00f40098bc6002a001c027002e1c3c386800319ca0024677801319c61974102861d22e608343f68cdb10b223f42808cf1117633ca009c0031f1500260018f8b0012000c67a84c919e21c3c386865d0c6633ec28f861d09aa33dc01380f7002e3394003829d19c600c400e80988007009c00b8009000e1c3c386936b000635940098d9b269a13346d68da50cba18746c682910062354c69891d9232a1e6c8ff817b1a81004e0048003002636942698dad00560a446c6402b8e1e1c34004865d0c3a004c6d280171aca001c9b580271aa6476410687f5232a3444427879b0a0247fc6d5817308ea14842e3857b0969004e3878009002e3594013874f08f623f4789938b1a22354c30e820c8007009c00b84d709a2000c6b08d6311fa238c0938d051a8a35ac17a91aa8007134426b80030522361c4718d888007009c17884db09ae005c00480070e1e1c3414e865d0006004c6a68d5508f623f409380310f0a340c6ac8d571a4e346428f81e91471000e30e82f109a2136c26b800726d647643f691cd232a46043d4879b23fe000c8748d9d0c6600c46d08d2d0a3e025c6cf400382e61c3c38888e10c4647940018d251a1e05dc2808d2f1b46475428c8da90126365a001c1730e221c3c311874f11fa05940018d130b2205dc67f4027802e0024003870f0e1a35f46748d5b26d6009c3cd9195003e135c2688d791af6238c093865d1a8e4cdc94c4027800e1c3c01391bd110601fc0408d471a0e00f40b98d1d1aea02bc0474027800e058c6bc870f0e9e136c2688d7f1af611ec47e878502ca347403d859102ee34a200eccdf03b6338200bc035002e002431c82850019004e9be8d52801b008c00f4009801242ec00540098012004c003870f0dee1d24386875f003a1974008832507860e74006401d80561bdc3a4875f0a62009c00f80090026001c38786fd0ea21c343a786fb0cba004431a861d0d7a0c94026801d1af634e46ad84cd0a4e03b40ef8d79036635b42a68507048a0bac8be401d8df61bdc386804d000a007430e86f901de00bc69a8d4f1a8a077c29382f1024615ec2c180b300de349a017c0ef0dee1d243af85310032007c01b80fd12ba141c92d817326721e6c8ca802f23b213346b04037800e1d443a782eb006e0b346828d011a1e0bc410281df0a4e023201bc70d15a900ae0138013003e001c38786f70e921c346ab875f1b02197400886350c3a36a46b484cd041a367c2838d14804f338467c801703be1c3c386865d0c3a004c671800719d2339410680a319b6148c27f8cf2801300240098ce319da001c67480350c3a33840ee801719ca08340518cdb09fe33cc2918cf8802f0a146754009806e00ac01a861d0026001c0048017004e067c0d1800c804f001c3a8874908ce1bdc37e82850766496c0b98027007603bc99c879b0f4246543ef91d91ad234dc6af81eb018100ee0038d771a72356c05b8d28805f001c6bd91d91ac5005e09480070dee1bf400b863903460ecc0138042802f001c00f800d02e6066c1928017099a362200bc007005e35ec00b8d98805f001c0178d771a72360c69485290602022a017c06526721e6c00b8d951a7a368429480a0802f141c99c879d0f5200fc8f28d0b258e3402006c70d08f2171a004c70f0e1a007c01b802b006a187400387510e2201042e385910012188c08a874103a22dd49bb800d099a00bc6bc400d800e35ec6cb8d3f2412343a004c02b0e1a01042e38591003e00dc2d180070dee00ec2668d7b1b2e362402a8d3f1a4a36a4179828503ba11340c0812f002e0034004403b80561c3402085c70b2215ec01a861d000e0114142803b1b3236546bc8d3d1b3e358417980ef03ba149c09140458076361a020c01f006e00fc01580350026001c0b981970322068c192803b1b1213346ca8d791b4234f40ee80a48077)) (q (ReplayFast.packedGroup 3 0x20c001800d0cb22e5a006c0090002020c006872100163e1c09980a718fd00360008083008d002632c80008007000432c8003159a244c0004003800e000439283670ed20054033831f0cb20f1432989b3194e002c1f9874700be000c52a8369026612ac7ad90a90c4601c414c8188800f196c000c0190002006c59f8015001a0084028800b0eda26dc56a80071972195c7d88cac800f0004003800b0eda26dc56a801b167e0034010813317ce478c40b889d002a00446568363185600245cf8039196e15c432683d2800f00b4003400d801600343bb8cb8801b00043b6800717ce26dc56a8fe10fde321c00d8b3f002a) (q (ReplayFast.packedGroup 1 0x308c3648008801b002c000840f1f5a003c000400980520002001c01b000600340048b36801b020c00040038002020c00180010cb2455464e40038002) (ReplayFast.packedGroup 0 0x2c00280010cb200340018009000e30a2004c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35786 : (runProg 6 (evenMask 217) (s35786,get4 s35786 0) p35786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R Z7406 u80 80),(R u1 Z3 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4786,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1498 u125 125),Z5581,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2544 121),(R Z6769 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3756,(R Z7593 u28 28),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5205,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1695 65),(R Z5791 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z6863,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4027,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5333 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1957 102),(R Z6042 u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),(R Z7031 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,(R (R Z4482 u45 45) u100 100),Z557,Z557⟩,⟨Z1340,(R Z5449 u100 100),Z1340,Z1340⟩,⟨Z2198,(R Z6522 u111 111),Z2198,Z2198⟩,⟨Z3319,(R Z7185 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3578,(R (R Z7448 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4819 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1559,(R (R Z5625 u45 45) u48 48),Z1559,Z1559⟩,⟨Z2632,Z6793,Z2632,Z2632⟩⟩,⟨⟨(R Z270 u38 38),Z3822,Z7667,(R Z270 u38 38)⟩,⟨Z1032,Z5238,Z1032,Z1032⟩,⟨Z1765,(R (R Z5819 u45 45) u48 48),Z1765,Z1765⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5357 u100 100),Z1198,Z1198⟩,⟨(R u7 Z1990 7),Z6134,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7069 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z594 u80 80),Z4603,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1376,(R Z5488 u48 48),Z1376,Z1376⟩,⟨(R Z2241 u111 111),Z6626,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,Z7210,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7480 u80 80) u111 111),(R u1 Z39 1)⟩,⟨Z895,(R Z4844 u100 100),Z895,Z895⟩,⟨(R u127 Z1594 127),Z5644,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2656,Z6814,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R Z7737 u28 28),(R u7 Z316 7)⟩,⟨Z1074,(R Z5278 u48 48),Z1074,Z1074⟩,⟨(R Z1814 u100 100),(R Z5841 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2866 127),Z6912,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z480,Z4304,Z480,Z480⟩,⟨(R u84 Z1226 84),(R Z5397 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6330 u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u116 Z3115 116),(R Z7097 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z644,(R Z4642 u45 45),Z644,Z644⟩,⟨Z1427,Z5516,Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),Z6723,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3424,(R Z7249 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R Z7549 u111 111),(R u65 Z71 65)⟩,⟨Z932,(R Z4885 u48 48),Z932,Z932⟩,⟨(R Z1653 u80 80),(R (R Z5687 u48 48) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2732,(R Z6839 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z333 71),Z3959,Z7778,(R u71 Z333 71)⟩,⟨Z1123,Z5298,Z1123,Z1123⟩,⟨(R Z1844 u52 52),(R Z5970 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2914,Z6967,Z2914,Z2914⟩⟩,⟨⟨Z525,(R Z4376 u100 100),Z525,Z525⟩,⟨(R u121 Z1277 121),(R Z5424 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7146,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4682,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R Z5560 u45 45),Z1461,Z1461⟩,⟨Z2497,(R Z6745 u111 111),Z2497,Z2497⟩,⟨Z3475,(R Z7275 u111 111),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R Z7415 u80 80),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),Z4794,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5592 u100 100),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u121 Z2551 121),Z6774,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,Z3776,(R Z7609 u111 111),Z194⟩,⟨(R u84 Z1007 84),(R Z5214 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1703 65),(R Z5796 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2807 126),Z6869,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5337,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1966 102),(R Z6062 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2963 121),Z7040,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4492 u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1358,(R Z5473 u45 45),Z1358,Z1358⟩,⟨Z2213,(R Z6542 u28 28),Z2213,Z2213⟩,⟨Z3324,(R (R Z7192 u28 28) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7454 u80 80),(R u65 Z27 65)⟩,⟨Z871,(R Z4826 u100 100),Z871,Z871⟩,⟨(R Z1579 u63 63),(R Z5629 u45 45),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2637 u52 52),Z6798,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3826,(R Z7690 u28 28),(R u102 Z289 102)⟩,⟨Z1049,Z5243,Z1049,Z1049⟩,⟨Z1771,(R Z5824 u45 45),Z1771,Z1771⟩,⟨Z2848,Z6893,Z2848,Z2848⟩⟩,⟨⟨Z440,(R Z4266 u100 100),Z440,Z440⟩,⟨(R Z1207 u20 20),(R Z5382 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),Z6190,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7074 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4621 u45 45) u48 48),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1388,(R Z5492 u48 48),Z1388,Z1388⟩,⟨(R u42 Z2246 42),(R Z6642 u111 111),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3373,Z7219,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7497,(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z4869 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1600,(R (R Z5673 u48 48) u100 100),Z1600,Z1600⟩,⟨Z2665,Z6822,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R (R Z7745 u28 28) u111 111),(R u71 Z320 71)⟩,⟨Z1079,Z5283,Z1079,Z1079⟩,⟨Z1819,(R Z5848 u48 48),Z1819,Z1819⟩,⟨Z2878,(R Z6933 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z496,(R Z4337 u45 45),Z496,Z496⟩,⟨(R u57 Z1239 57),(R Z5401 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2059 102),(R Z6362 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z3200 126),Z7102,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4650 u48 48),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1431 84),(R (R Z5524 u45 45) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2293 u100 100),Z6727,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3430,(R (R Z7254 u28 28) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R Z7561 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z4890,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1657 u80 80),(R (R Z5691 u48 48) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z3986,(R Z7809 u111 111),(R u7 Z337 7)⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R Z1897 u45 45),Z5986,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2928,Z6987,Z2928,Z2928⟩⟩,⟨⟨Z540,Z4403,Z540,Z540⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5431 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u106 106),(R Z6438 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7152,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5566 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),Z6750,(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z7427 u80 80),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R Z4805 u45 45),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u126 Z1544 126),(R Z5596 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6783 u28 28) u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3783,Z7623,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5218,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u42 Z1714 42),(R Z5800 u48 48),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6875 u111 111),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4199,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z5345 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6082,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7045,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z576,(R Z4502 u100 100),Z576,Z576⟩,⟨(R Z1364 u28 28),Z5477,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,(R (R Z6558 u28 28) u111 111),Z2224,Z2224⟩,⟨Z3333,(R Z7197 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R (R Z7465 u80 80) u111 111),(R u65 Z31 65)⟩,⟨Z883,Z4832,Z883,Z883⟩,⟨(R u127 Z1583 127),(R Z5634 u48 48),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2644 116),Z6806,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R Z7709 u111 111),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5250 u45 45) u100 100),Z1058,Z1058⟩,⟨Z1788,(R Z5829 u45 45),Z1788,Z1788⟩,⟨(R u127 Z2853 127),Z6897,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4286 u48 48),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u84 Z1213 84),Z5386,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),Z6214,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),(R (R Z7079 u80 80) u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4627 u45 45),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R u42 Z2256 42),Z6714,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3380,(R Z7224 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R Z7524 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4874,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5677 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R Z7750 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5288 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1825,Z5857,Z1825,Z1825⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6939 u80 80),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4343 u48 48),Z503,Z503⟩,⟨(R u57 Z1251 57),Z5409,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2076,Z6378,Z2076,Z2076⟩,⟨(R u126 Z3206 126),Z7120,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4657 u48 48),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u84 Z1435 84),(R Z5528 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6735,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3445,(R Z7262 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4899,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1666 1),(R Z5698 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2749,Z6848,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),(R Z4002 u100 100),Z7823,(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5319 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1903 102),Z6002,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),(R Z6997 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z545,(R Z4442 u48 48),Z545,Z545⟩,⟨Z1317,Z5437,Z1317,Z1317⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6466,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3301 126),Z7158,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4775,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1481,(R Z5570 u48 48),Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7361 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R Z7439 u80 80),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4810,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1554,Z5620,Z1554,Z1554⟩,⟨(R u116 Z2602 116),(R Z6787 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,Z7639,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5228 u48 48),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u42 Z1732 42),Z5807,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2826,Z6885,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),(R Z4222 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1186,Z5349,Z1186,Z1186⟩,⟨(R u7 Z1981 7),Z6114,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7049,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4590 u45 45),Z587,Z587⟩,⟨Z1370,(R Z5483 u45 45),Z1370,Z1370⟩,⟨(R Z2236 u111 111),Z6602,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3341,Z7203,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7471 u80 80) u111 111),Z35⟩,⟨(R Z887 u20 20),(R Z4840 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1589 127),Z5639,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u116 Z2649 116),Z6810,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3841,Z7723,(R u7 Z309 7)⟩,⟨Z1067,(R Z5254 u100 100),Z1067,Z1067⟩,⟨Z1803,(R Z5835 u45 45),Z1803,Z1803⟩,⟨(R u127 Z2859 127),Z6903,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z469,Z4299,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5392 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2024 u111 111),(R Z6306 u80 80),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7088,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4632 u45 45),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1423,Z5504,Z1423,Z1423⟩,⟨Z2274,Z6718,Z2274,Z2274⟩,⟨Z3386,Z7240,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R Z7543 u111 111),(R u65 Z67 65)⟩,⟨Z910,(R Z4880 u45 45),Z910,Z910⟩,⟨Z1637,(R (R Z5682 u45 45) u100 100),Z1637,Z1637⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6833,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3939,(R Z7759 u28 28),(R u71 Z329 71)⟩,⟨Z1107,(R Z5293 u48 48),Z1107,Z1107⟩,⟨Z1833,Z5866,Z1833,Z1833⟩,⟨(R u116 Z2910 116),Z6955,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z519,Z4356,Z519,Z519⟩,⟨(R u121 Z1270 121),Z5415,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6398,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u127 Z3244 127),Z7127,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4665 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1439,Z5553,Z1439,Z1439⟩,⟨(R (R (R Z2424 u45 45) u48 48) u63 63),Z6741,(R (R (R Z2424 u45 45) u48 48) u63 63),(R (R (R Z2424 u45 45) u48 48) u63 63)⟩,⟨Z3469,(R Z7269 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z159,Z3750,(R Z7589 u28 28),Z159⟩,⟨(R u84 Z997 84),(R Z5200 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1675 1),(R Z5703 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2766 u125 125),Z6856,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4022 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5324,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,(R Z6018 u111 111),Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z7016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z550,(R Z4478 u100 100),Z550,Z550⟩,⟨Z1328,(R Z5445 u100 100),Z1328,Z1328⟩,⟨(R (R u42 Z2160 42) u58 58),Z6502,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3305 126),(R Z7173 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4779,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1490,Z5575,Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7398 u80 80),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R Z7407 u80 80),(R u1 Z4 1)⟩,⟨Z811,(R Z4787 u100 100),Z811,Z811⟩,⟨(R u126 Z1530 126),(R Z5589 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6771,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z181 84),Z3757,(R (R Z7594 u28 28) u111 111),(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),Z5209,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1698 65),(R Z5792 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),Z6864,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4028,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5334,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1960 102),Z6046,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2957 121),Z7033,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z559,(R (R Z4484 u45 45) u100 100),Z559,Z559⟩,⟨Z1341,(R Z5450 u100 100),Z1341,Z1341⟩,⟨Z2207,Z6530,Z2207,Z2207⟩,⟨Z3320,(R Z7188 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7449 u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z859,Z4820,Z859,Z859⟩,⟨Z1565,(R Z5626 u45 45),Z1565,Z1565⟩,⟨Z2633,Z6794,Z2633,Z2633⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3823,Z7669,(R (R Z271 u14 14) u38 38)⟩,⟨Z1038,(R Z5239 u45 45),Z1038,Z1038⟩,⟨Z1767,(R (R Z5820 u45 45) u48 48),Z1767,Z1767⟩,⟨Z2837,Z6890,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),Z4238,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1202,(R Z5358 u100 100),Z1202,Z1202⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z7070 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4610,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1377,(R Z5489 u48 48),Z1377,Z1377⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨Z3357,Z7211,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7489,(R u1 Z40 1)⟩,⟨Z897,(R Z4845 u100 100),Z897,Z897⟩,⟨(R u127 Z1595 127),Z5645,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2657,(R Z6815 u111 111),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7741 u28 28),(R u7 Z317 7)⟩,⟨Z1075,Z5279,Z1075,Z1075⟩,⟨(R Z1815 u100 100),(R Z5843 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2868 127),Z6913,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u78 Z483 78),Z4306,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1228,(R Z5398 u48 48),Z1228,Z1228⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6334 u80 80),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3116,Z7099,Z3116,Z3116⟩⟩,⟨⟨Z651,(R Z4643 u45 45),Z651,Z651⟩,⟨(R u84 Z1428 84),Z5517,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6724,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7553,Z88⟩,⟨Z935,(R Z4886 u48 48),Z935,Z935⟩,⟨Z1654,(R (R Z5688 u48 48) u100 100),Z1654,Z1654⟩,⟨Z2735,(R Z6840 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z334,Z3967,Z7783,Z334⟩,⟨Z1124,Z5299,Z1124,Z1124⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u116 Z2916 116),(R Z6968 u111 111),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z526,(R Z4391 u45 45),Z526,Z526⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7147,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4683,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5561 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6747,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3488,Z7278,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R Z7416 u80 80),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4795,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1539 126),(R Z5593 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2556,(R Z6779 u80 80),Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,Z7612,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5215 u48 48),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1704 65),(R Z5797 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z6870,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4039,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5340 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1969 102),Z6066,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7041,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4493 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1361,(R Z5474 u48 48),Z1361,Z1361⟩,⟨Z2217,(R Z6546 u28 28),Z2217,Z2217⟩,⟨Z3325,(R Z7193 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R Z7461 u80 80),(R u65 Z28 65)⟩,⟨Z873,Z4829,Z873,Z873⟩,⟨Z1580,(R Z5630 u45 45),Z1580,Z1580⟩,⟨(R u116 Z2640 116),Z6799,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3827,(R Z7693 u28 28),(R u78 Z290 78)⟩,⟨Z1051,Z5244,Z1051,Z1051⟩,⟨Z1773,(R Z5825 u45 45),Z1773,Z1773⟩,⟨(R Z2849 u63 63),Z6894,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z443,(R Z4267 u100 100),Z443,Z443⟩,⟨(R u84 Z1209 84),(R Z5383 u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),(R Z6194 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7075 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z599,(R (R Z4622 u45 45) u48 48),Z599,Z599⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨Z2250,Z6654,Z2250,Z2250⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7505,(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4870,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1606,(R Z5674 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z6823,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7747 u28 28),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5285 u45 45) u48 48),Z1082,Z1082⟩,⟨Z1820,(R Z5850 u48 48),Z1820,Z1820⟩,⟨Z2888,(R Z6935 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z497,(R Z4338 u45 45),Z497,Z497⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2070 102),Z6366,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3201 126),Z7106,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4651 u48 48),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1432,(R (R Z5525 u48 48) u100 100),Z1432,Z1432⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6728 u111 111),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3437,(R Z7256 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,Z7563,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z4891,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1658 u80 80),(R Z5694 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6844 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3994,(R Z7812 u111 111),(R u7 Z338 7)⟩,⟨Z1128,Z5305,Z1128,Z1128⟩,⟨(R u102 Z1899 102),(R Z5990 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2939 57),Z6988,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z541,Z4407,Z541,Z541⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6446,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7153,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4711,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1475,(R Z5567 u48 48),Z1475,Z1475⟩,⟨(R (R Z2506 u80 80) u110 110),Z6751,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7430 u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4806 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5617 u45 45),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6784 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,(R Z7627 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5219,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u42 Z1720 42),Z5802,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u126 Z2816 126),(R Z6878 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4206 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),Z5346,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6086,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4504 u100 100),Z580,Z580⟩,⟨(R Z1365 u28 28),Z5478,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2225,(R Z6566 u28 28),Z2225,Z2225⟩,⟨Z3335,(R Z7198 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7468 u80 80),(R u65 Z32 65)⟩,⟨Z884,Z4833,Z884,Z884⟩,⟨Z1585,(R Z5635 u48 48),Z1585,Z1585⟩,⟨(R u116 Z2645 116),Z6807,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3833,Z7712,(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5251 u48 48) u100 100),Z1060,Z1060⟩,⟨Z1789,(R Z5830 u45 45),Z1789,Z1789⟩,⟨Z2854,(R Z6898 u111 111),Z2854,Z2854⟩⟩,⟨⟨(R u42 Z456 42),Z4291,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1217,Z5387,Z1217,Z1217⟩,⟨(R u71 Z2016 71),Z6218,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z7081 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z625 u45 45),(R Z4628 u45 45),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨(R u42 Z2257 42),Z6715,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3382,Z7230,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7526 u28 28),(R u65 Z64 65)⟩,⟨Z907,(R (R Z4876 u45 45) u48 48),Z907,Z907⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5678 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6830,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3895,(R (R Z7751 u28 28) u111 111),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5289 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6940 u80 80),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z514,Z4345,Z514,Z514⟩,⟨(R u57 Z1254 57),Z5410,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2081 u100 100),Z6382,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3208 126),Z7121,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4659 u48 48),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1436,(R Z5529 u100 100),Z1436,Z1436⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6737,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,Z7581,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z4901,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1668 1),(R Z5699 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z4014,Z7829,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5320 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1905 102),Z6006,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),(R (R Z6998 u28 28) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R Z4443 u48 48),Z546,Z546⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6478,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3302 126),Z7159,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4776 u45 45),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1484,Z5572,Z1484,Z1484⟩,⟨(R u57 Z2518 57),Z6756,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7440 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4811,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1555,Z5621,Z1555,Z1555⟩,⟨Z2611,(R Z6788 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3805,(R Z7640 u111 111),Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5229,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1744 102),Z5808,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2828,(R Z6886 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R Z4223 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1191,(R Z5354 u100 100),Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z6118,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7050 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z588,(R Z4594 u48 48),Z588,Z588⟩,⟨Z1372,(R Z5484 u45 45),Z1372,Z1372⟩,⟨(R Z2237 u111 111),Z6610,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7474 u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R Z4841 u45 45) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1590,Z5640,Z1590,Z1590⟩,⟨Z2651,Z6811,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),Z3854,(R Z7727 u111 111),(R u7 Z312 7)⟩,⟨Z1070,(R Z5255 u100 100),Z1070,Z1070⟩,⟨Z1805,(R Z5838 u48 48),Z1805,Z1805⟩,⟨(R u127 Z2860 127),Z6904,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z472 78),Z4300,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1222,(R Z5393 u45 45),Z1222,Z1222⟩,⟨Z2030,(R (R Z6310 u28 28) u80 80),Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7090,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4638 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1424,(R Z5509 u100 100),Z1424,Z1424⟩,⟨Z2275,Z6719,Z2275,Z2275⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z7546,(R u65 Z68 65)⟩,⟨Z915,(R Z4881 u45 45),Z915,Z915⟩,⟨Z1641,(R (R Z5683 u45 45) u100 100),Z1641,Z1641⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6834,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3947 u48 48),(R (R Z7763 u28 28) u111 111),(R u71 Z330 71)⟩,⟨Z1108,(R Z5294 u48 48),Z1108,Z1108⟩,⟨Z1836,Z5954,Z1836,Z1836⟩,⟨(R u116 Z2911 116),(R Z6961 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z520,Z4359,Z520,Z520⟩,⟨(R u121 Z1271 121),Z5418,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6406,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u127 Z3246 127),(R Z7130 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4666 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),Z5554,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z6742,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,⟨Z3470,Z7271,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3752,(R Z7590 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z5201 u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1689 65),(R Z5705 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2767 u125 125),Z6857,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4023 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5327,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1951 102),Z6026,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2952 121),Z7018,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z551,(R Z4479 u100 100),Z551,Z551⟩,⟨Z1336,(R (R Z5446 u45 45) u100 100),Z1336,Z1336⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨(R u126 Z3306 126),Z7180,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4780,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1495 u125 125),Z5577,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2538 121),Z6760,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7400 u80 80),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7412 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4790,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1533 126),(R (R Z5590 u45 45) u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2548 121),Z6772,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3763,(R Z7596 u28 28),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5210 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1700 65),(R Z5793 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2803 126),Z6865,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4030,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1161 71),Z5335,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1962 102),Z6050,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2961 121),(R Z7038 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R (R Z4486 u48 48) u100 100),Z564,Z564⟩,⟨Z1353,(R Z5451 u100 100),Z1353,Z1353⟩,⟨Z2209,(R Z6534 u28 28),Z2209,Z2209⟩,⟨Z3321,(R Z7189 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R (R Z7450 u28 28) u80 80) u111 111),(R u65 Z25 65)⟩,⟨Z864,Z4822,Z864,Z864⟩,⟨Z1574,(R Z5627 u45 45),Z1574,Z1574⟩,⟨(R Z2634 u52 52),Z6795,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3824,Z7674,(R u78 Z287 78)⟩,⟨Z1044,(R Z5240 u48 48),Z1044,Z1044⟩,⟨Z1768,(R (R Z5821 u45 45) u48 48),Z1768,Z1768⟩,⟨Z2838,(R Z6891 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R Z5359 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6142,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7071 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z596,Z4612,Z596,Z596⟩,⟨Z1379,(R Z5490 u48 48),Z1379,Z1379⟩,⟨(R u42 Z2244 42),Z6634,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3359,(R Z7212 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z899,(R Z4847 u100 100),Z899,Z899⟩,⟨(R u127 Z1597 127),Z5647,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2658,Z6818,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨(R Z1816 u100 100),(R Z5845 u48 48),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u127 Z2869 127),Z6916,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4322 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1232,(R Z5399 u48 48),Z1232,Z1232⟩,⟨(R Z2055 u48 48),Z6350,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u116 Z3117 116),Z7100,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4644 u45 45),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1429 84),Z5518,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2291 u106 106),Z6725,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,Z7557,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z4887 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5689 u48 48) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z3982,Z7799,(R u7 Z335 7)⟩,⟨Z1125,Z5300,Z1125,Z1125⟩,⟨(R (R Z1893 u38 38) u45 45),Z5978,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u116 Z2921 116),(R Z6972 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z529,(R Z4396 u48 48),Z529,Z529⟩,⟨(R u121 Z1280 121),Z5427,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7149 u111 111),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4686,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5563 u45 45),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),Z6748,(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3489,Z7283,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R Z7418 u80 80),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4796,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1541 126),(R Z5594 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6780 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,Z7613,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5216,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1706,(R Z5798 u48 48),Z1706,Z1706⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6871 u111 111),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5343,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6070,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7042,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,(R Z4494 u100 100),Z574,Z574⟩,⟨(R Z1362 u28 28),Z5475,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2219,(R Z6550 u28 28),Z2219,Z2219⟩,⟨Z3326,(R Z7194 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7462 u80 80),(R u65 Z29 65)⟩,⟨Z881,(R Z4830 u45 45),Z881,Z881⟩,⟨Z1581,(R Z5632 u48 48),Z1581,Z1581⟩,⟨(R u116 Z2642 116),Z6800,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3828,Z7705,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1054,Z5245,Z1054,Z1054⟩,⟨Z1782,(R Z5826 u45 45),Z1782,Z1782⟩,⟨(R Z2850 u63 63),Z6895,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u42 Z444 42),(R Z4281 u45 45),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1210,Z5384,Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z6202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R Z7076 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4623 u45 45) u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1390,Z5495,Z1390,Z1390⟩,⟨Z2251,Z6674,Z2251,Z2251⟩,⟨Z3376,Z7222,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7508,(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z4872,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1614,(R Z5675 u100 100),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6824,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R Z7748 u28 28),(R u71 Z322 71)⟩,⟨Z1088,(R Z5286 u45 45),Z1088,Z1088⟩,⟨Z1822,Z5853,Z1822,Z1822⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4339 u45 45),Z499,Z499⟩,⟨(R u57 Z1248 57),Z5405,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2071 102),Z6370,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3203 126),Z7107,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4654 u48 48),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1433,(R Z5526 u100 100),Z1433,Z1433⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,⟨Z3441,Z7257,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R Z7568 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z4894,Z943,Z943⟩,⟨Z1659,(R Z5695 u100 100),Z1659,Z1659⟩,⟨(R Z2745 u61 61),(R (R Z6845 u28 28) u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z3995,Z7814,(R u7 Z339 7)⟩,⟨Z1129,(R Z5315 u100 100),Z1129,Z1129⟩,⟨(R u102 Z1900 102),Z5994,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2941 57),(R Z6989 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z543,(R Z4422 u100 100),Z543,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5435 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6450,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7155 u111 111),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4722,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1476,(R Z5568 u48 48),Z1476,Z1476⟩,⟨Z2507,Z6752,Z2507,Z2507⟩,⟨Z3500,(R Z7355 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7436 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4807,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5618 u48 48),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6785 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,Z7629,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5223 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u42 Z1726 42),Z5803,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6880,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4218,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5347,Z1182,Z1182⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6090 u111 111),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3020 57),Z7047,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,(R Z4506 u100 100),Z581,Z581⟩,⟨(R Z1366 u28 28),(R (R Z5481 u45 45) u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,Z6570,Z2230,Z2230⟩,⟨Z3337,(R (R Z7199 u80 80) u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7469 u80 80),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z4834,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1586 127),(R Z5636 u48 48),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 Z2646 116),(R Z6808 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,Z7714,(R u7 Z306 7)⟩,⟨Z1062,(R Z5252 u100 100),Z1062,Z1062⟩,⟨Z1791,(R Z5832 u45 45),Z1791,Z1791⟩,⟨Z2855,Z6900,Z2855,Z2855⟩⟩,⟨⟨(R u42 Z460 42),Z4297,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1219 84),(R (R Z5390 u45 45) u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),(R Z6294 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7082,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4630 u45 45),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1421,Z5501,Z1421,Z1421⟩,⟨(R u42 Z2258 42),(R Z6716 u80 80),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3384,Z7233,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R Z7527 u28 28),(R u65 Z65 65)⟩,⟨Z908,(R Z4877 u45 45),Z908,Z908⟩,⟨Z1633,(R (R (R Z5680 u45 45) u48 48) u100 100),Z1633,Z1633⟩,⟨(R u116 Z2703 116),Z6831,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3923,(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨Z1103,(R Z5290 u45 45),Z1103,Z1103⟩,⟨Z1829,Z5860,Z1829,Z1829⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6941 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨(R u121 Z1265 121),Z5412,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6386,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7122,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4661 u48 48),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u84 Z1437 84),(R Z5530 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6738 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,Z7267,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7584,Z141⟩,⟨(R u84 Z952 84),(R Z5196 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1672 1),(R Z5700 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z6850,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),(R Z4018 u45 45),(R Z7837 u111 111),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5321,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1908,Z6010,Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7000 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨Z1325,Z5439,Z1325,Z1325⟩,⟨(R u42 Z2151 42),(R Z6494 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3303 126),Z7162,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z764,(R Z4777 u48 48),Z764,Z764⟩,⟨Z1485,Z5573,Z1485,Z1485⟩,⟨(R u57 Z2524 57),Z6757,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3506,Z7379,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R (R Z7445 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4817,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1556,Z5622,Z1556,Z1556⟩,⟨Z2613,(R Z6789 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R Z268 u14 14),Z3806,(R Z7645 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z1017 84),Z5231,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1757 102),(R (R Z5817 u45 45) u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2829,Z6887,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R Z4226 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,(R (R Z5355 u45 45) u100 100),Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z6126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z7052,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z592,Z4598,Z592,Z592⟩,⟨Z1373,(R Z5485 u45 45),Z1373,Z1373⟩,⟨(R Z2238 u111 111),Z6614,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,Z7207,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7475 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z4842 u48 48) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1591,Z5641,Z1591,Z1591⟩,⟨Z2652,Z6812,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z3858,Z7729,(R u7 Z314 7)⟩,⟨Z1072,(R Z5256 u100 100),Z1072,Z1072⟩,⟨Z1808,(R Z5839 u48 48),Z1808,Z1808⟩,⟨(R u127 Z2862 127),Z6909,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z477 78),Z4301,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1224,(R Z5394 u45 45),Z1224,Z1224⟩,⟨Z2036,(R Z6318 u80 80),Z2036,Z2036⟩,⟨Z3107,Z7095,Z3107,Z3107⟩⟩,⟨⟨(R u78 Z635 78),(R Z4639 u45 45),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1425 84),(R Z5513 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2278,Z6720,Z2278,Z2278⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,Z7547,(R u65 Z69 65)⟩,⟨Z917,(R Z4883 u48 48),Z917,Z917⟩,⟨Z1643,(R (R Z5684 u45 45) u100 100),Z1643,Z1643⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6835,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3951,(R Z7765 u28 28),(R u71 Z331 71)⟩,⟨Z1110,(R Z5295 u48 48),Z1110,Z1110⟩,⟨(R Z1839 u52 52),Z5958,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2912,Z6964,Z2912,Z2912⟩⟩,⟨⟨Z522,Z4362,Z522,Z522⟩,⟨(R u121 Z1274 121),(R Z5419 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),(R Z6410 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3255 127),(R Z7133 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4675,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,Z5555,Z1443,Z1443⟩,⟨(R (R Z2426 u48 48) u63 63),Z6743,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3471,Z7273,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z163,Z3753,(R Z7591 u28 28),Z163⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5202,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1692 65),(R (R Z5789 u45 45) u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2769 u125 125),Z6859,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4024 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5328 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1953 102),Z6030,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2953 121),Z7023,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z553,(R Z4480 u100 100),Z553,Z553⟩,⟨Z1337,(R (R Z5447 u48 48) u100 100),Z1337,Z1337⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4782,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1496 u125 125),Z5578,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2541 121),(R Z6761 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,(R Z7403 u80 80),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R (R Z7413 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4792 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1535 126),(R (R Z5591 u48 48) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z6773,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3775,Z7608,(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5213,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1701 65),(R Z5794 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6866 u111 111),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z387,Z4032,Z387,Z387⟩,⟨(R u71 Z1163 71),Z5336,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1963 102),Z6058,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2962 121),Z7039,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4490 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1355,(R Z5452 u100 100),Z1355,Z1355⟩,⟨Z2210,(R Z6538 u28 28),Z2210,Z2210⟩,⟨Z3323,(R Z7191 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7452 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z869,Z4824,Z869,Z869⟩,⟨(R Z1578 u63 63),(R Z5628 u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2635 u52 52),Z6797,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3825,(R Z7689 u28 28),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1046,Z5242,Z1046,Z1046⟩,⟨Z1770,(R Z5823 u45 45),Z1770,Z1770⟩,⟨(R Z2847 u63 63),Z6892,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R Z1205 u20 20),(R Z5360 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),Z6178,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7072 u28 28) u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z597 u80 80),Z4614,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1386,(R Z5491 u48 48),Z1386,Z1386⟩,⟨(R u42 Z2245 42),Z6638,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7494,(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z4868 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u127 Z1598 127),(R (R Z5672 u45 45) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2659,Z6821,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R Z7744 u28 28),(R u71 Z319 71)⟩,⟨Z1077,Z5281,Z1077,Z1077⟩,⟨Z1817,(R Z5847 u48 48),Z1817,Z1817⟩,⟨Z2874,(R Z6932 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z493,Z4334,Z493,Z493⟩,⟨Z1235,(R Z5400 u48 48),Z1235,Z1235⟩,⟨(R u102 Z2058 102),Z6358,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3120,Z7101,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z684 78),(R Z4649 u48 48),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1430,(R Z5523 u100 100),Z1430,Z1430⟩,⟨(R (R Z2292 u100 100) u106 106),Z6726,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3428,(R Z7253 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R Z7558 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4889,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1656 u80 80),(R (R Z5690 u48 48) u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6842 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z3983,Z7808,(R u7 Z336 7)⟩,⟨Z1126,Z5301,Z1126,Z1126⟩,⟨(R (R Z1895 u38 38) u45 45),Z5982,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u116 Z2923 116),Z6978,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z538,Z4399,Z538,Z538⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6434,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7151,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4695,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5564 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R Z6749 u80 80),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3491,(R Z7284 u111 111),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7419 u80 80),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4801 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5595 u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6782 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3782,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z5217,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1712,(R Z5799 u48 48),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6874,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4191,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R Z5344 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6074,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z575,(R Z4498 u100 100),Z575,Z575⟩,⟨(R Z1363 u28 28),Z5476,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2223,(R Z6554 u28 28),Z2223,Z2223⟩,⟨Z3328,(R Z7195 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,(R Z7463 u80 80),(R u65 Z30 65)⟩,⟨Z882,(R Z4831 u48 48),Z882,Z882⟩,⟨Z1582,(R Z5633 u48 48),Z1582,Z1582⟩,⟨(R u116 Z2643 116),Z6802,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3829,Z7708,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1056,(R Z5249 u100 100),Z1056,Z1056⟩,⟨Z1787,(R Z5828 u45 45),Z1787,Z1787⟩,⟨(R Z2851 u63 63),Z6896,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4283 u45 45),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨(R u71 Z2010 71),Z6206,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7078 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4624 u45 45) u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1391,Z5496,Z1391,Z1391⟩,⟨Z2252,Z6713,Z2252,Z2252⟩,⟨Z3378,Z7223,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z7518,(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z4873,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5676 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),(R Z6826 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R Z7749 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5287 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1823,Z5855,Z1823,Z1823⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6938 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4341 u48 48),Z500,Z500⟩,⟨(R u57 Z1250 57),Z5408,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u102 Z2072 102),Z6374,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3204 126),Z7110,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4655 u48 48),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u84 Z1434 84),(R Z5527 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6733 u80 80),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,Z7574,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z4898,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1663 1),(R Z5696 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2748,(R Z6847 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),Z3999,Z7819,(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5318,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1902 102),Z5998,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),(R Z6994 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z544,(R Z4439 u45 45),Z544,Z544⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5436 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6454 u28 28),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7157,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4772 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1478,(R Z5569 u48 48),Z1478,Z1478⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7437 u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4809,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1553,Z5619,Z1553,Z1553⟩,⟨(R u116 Z2598 116),(R Z6786 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,Z7636,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5227 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u42 Z1727 42),Z5804,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R Z4221 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5348,Z1184,Z1184⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7048,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z582,(R Z4508 u100 100),Z582,Z582⟩,⟨Z1369,(R Z5482 u45 45),Z1369,Z1369⟩,⟨Z2235,Z6574,Z2235,Z2235⟩,⟨Z3339,Z7202,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7470 u80 80),(R u65 Z34 65)⟩,⟨(R Z886 u20 20),Z4836,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u127 Z1588 127),Z5638,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 Z2647 116),Z6809,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3837,Z7719,(R u7 Z308 7)⟩,⟨Z1064,(R Z5253 u100 100),Z1064,Z1064⟩,⟨Z1802,(R Z5833 u45 45),Z1802,Z1802⟩,⟨(R u127 Z2856 127),(R Z6902 u80 80),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4298,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1220 84),(R Z5391 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),(R Z6298 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7084,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4631 u45 45),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1422 84),Z5503,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,Z6717,Z2262,Z2262⟩,⟨Z3385,Z7234,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z7541,(R u65 Z66 65)⟩,⟨Z909,(R Z4878 u45 45),Z909,Z909⟩,⟨Z1634,(R (R Z5681 u45 45) u100 100),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6832,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3927 u100 100),(R Z7755 u28 28),(R u71 Z328 71)⟩,⟨Z1105,(R Z5292 u48 48),Z1105,Z1105⟩,⟨Z1831,Z5864,Z1831,Z1831⟩,⟨(R u116 Z2909 116),(R Z6942 u80 80),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z518,Z4354,Z518,Z518⟩,⟨(R u121 Z1268 121),Z5413,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6390 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u127 Z3242 127),Z7123,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z705,(R Z4662 u48 48),Z705,Z705⟩,⟨(R u84 Z1438 84),(R Z5552 u48 48),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6740,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3449,Z7268,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z156,Z3722,(R Z7588 u28 28),Z156⟩,⟨Z969,Z5199,Z969,Z969⟩,⟨(R u1 Z1674 1),(R Z5702 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2761,Z6851,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),(R Z4021 u48 48),(R Z7843 u111 111),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5323,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,Z6014,Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z7013 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,(R Z4477 u100 100),Z548,Z548⟩,⟨Z1326,Z5440,Z1326,Z1326⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6498,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3304 126),(R Z7164 u111 111),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z775,Z4778,Z775,Z775⟩,⟨Z1487,Z5574,Z1487,Z1487⟩,⟨(R u57 Z2525 57),Z6758,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,Z7384,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R Z7446 u28 28) u80 80),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4818 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1558,Z5623,Z1558,Z1558⟩,⟨Z2629,(R (R Z6790 u80 80) u111 111),Z2629,Z2629⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3809,(R Z7648 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5818 u45 45) u48 48),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2831,Z6888,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),Z4230,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R (R Z5356 u48 48) u100 100),Z1197,Z1197⟩,⟨(R u7 Z1987 7),(R Z6130 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7068 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u80 80),Z4602,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1375,(R Z5486 u45 45),Z1375,Z1375⟩,⟨(R Z2240 u111 111),(R Z6618 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,Z7208,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7479 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4843 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u127 Z1592 127),Z5643,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2655,Z6813,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R Z7734 u28 28),(R u7 Z315 7)⟩,⟨Z1073,(R Z5277 u45 45),Z1073,Z1073⟩,⟨(R Z1813 u100 100),(R Z5840 u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2865 127),Z6910,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u78 Z478 78),Z4303,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1225 84),(R Z5395 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2049,(R Z6322 u80 80),Z2049,Z2049⟩,⟨(R u116 Z3114 116),Z7096,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z641,(R Z4640 u45 45),Z641,Z641⟩,⟨Z1426,(R Z5514 u48 48),Z1426,Z1426⟩,⟨Z2287,(R Z6721 u28 28),Z2287,Z2287⟩,⟨Z3422,Z7244,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z7548,(R u65 Z70 65)⟩,⟨Z928,(R Z4884 u48 48),Z928,Z928⟩,⟨Z1650,(R (R Z5685 u45 45) u100 100),Z1650,Z1650⟩,⟨Z2719,(R Z6836 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z3955,Z7776,(R u71 Z332 71)⟩,⟨Z1116,(R Z5296 u48 48),Z1116,Z1116⟩,⟨(R Z1843 u52 52),Z5962,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2913,Z6965,Z2913,Z2913⟩⟩,⟨⟨Z523,(R Z4374 u100 100),Z523,Z523⟩,⟨(R u121 Z1276 121),(R Z5423 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7145,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4679,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,(R (R Z5559 u45 45) u48 48),Z1447,Z1447⟩,⟨(R (R Z2427 u45 45) u63 63),Z6744,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3472,Z7274,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3754,(R Z7592 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z5203,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1694 65),(R Z5790 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u125 125),(R Z6860 u111 111),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4026,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5332 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1954 102),Z6034,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2955 121),Z7027,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,(R (R Z4481 u45 45) u100 100),Z555,Z555⟩,⟨Z1339,(R Z5448 u100 100),Z1339,Z1339⟩,⟨Z2196,Z6518,Z2196,Z2196⟩,⟨Z3318,Z7184,Z3318,Z3318⟩⟩,⟨⟨(R Z783 u48 48),Z4785,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1497 u125 125),Z5579,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2542 121),Z6763,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z7404 u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35786 ok35786)
