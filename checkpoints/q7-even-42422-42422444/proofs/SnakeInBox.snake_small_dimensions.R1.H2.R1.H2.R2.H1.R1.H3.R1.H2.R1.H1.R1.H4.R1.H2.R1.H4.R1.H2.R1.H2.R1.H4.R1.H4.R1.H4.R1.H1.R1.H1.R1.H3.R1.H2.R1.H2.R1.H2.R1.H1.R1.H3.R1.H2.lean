import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144026464598868044) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 9371981919621785370682) (lf 12416589991) (lf 12416589991)) (node (lf 12027736542807803314182) (lf 1044942876427747396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2105533)) (node (node (lf 79174032212100) (lf 14630469656) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 15436021862) (lf 7449600047) (lf 7449600047)) (lf 6375989319) (lf 3522841)) (node (node (lf 5570207763) (lf 983068) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 6272559594774731063308) (lf 101717107957911) (lf 101717107957911)) (lf 69825364451407) (lf 3391821)) (node (node (lf 10805829783) (lf 12080382004) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 828753600833699860) (lf 140200686117023) (lf 140200686117023)) (lf 9076870068535266394278) (lf 112159246352412))) (node (node (node (lf 1597573) (lf 15436177510) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 125357211287616) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 909828290939273254) (lf 57729796874249) (lf 57729796874249)) (lf 1153061708850118846)) (node (node (lf 112711552868493) (lf 864785690750451740) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 8559964864919107715080) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 53331750363153) (lf 3227943)) (node (node (lf 83417800140907063963435012) (lf 918828890037256236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 765699906978791436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859683) (lf 3359079)) (node (node (lf 2617548835) (lf 837769594302578742) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 101165808402454) (lf 106115691421881) (lf 106115691421881)) (lf 16040681643) (lf 11543085063))) (node (node (node (lf 1409392645) (lf 1144013269854748696) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 15301640264) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1044939579503476798) (lf 14698537163) (lf 14698537163)) (lf 3383707)) (node (node (lf 1695889) (lf 1144014369366392860) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 7674593206973476683784) (lf 12550840499) (lf 12550840499)) (lf 2023647) (lf 3506485)) (node (node (lf 13745439023113) (lf 819754094670823476) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8781397853597086302220) (lf 105015911211163) (lf 105015911211163)) (lf 13134550210374361710628) (lf 3449251)) (node (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545760) (lf 101165808435226) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040911055) (lf 837769590141796363))) (node (node (node (lf 7231862348606289805445) (lf 1144016568389681176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1144026463994839116) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 7674728344649111994430) (lf 121509793849541) (lf 121509793849541)) (lf 3260687)) (node (node (lf 5435957257) (lf 125351037042716) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 7674728314962298044424) (lf 101716973740181) (lf 101716973740181)) (lf 122610379350219) (lf 3178821)) (node (node (lf 981871590588432522) (lf 9371810779537410097204) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244511) (lf 8560181039900245147660) (lf 35738356244511) (lf 35738356244511)) (lf 108203214782563847118798886) (lf 9328721944)) (node (node (lf 10847144907794593103878) (lf 12482838586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 101166479573034) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 102262634921995)))) (node (node (node (node (lf 286727) (lf 119856096542810) (lf 286727) (lf 286727)) (node (lf 15637880999) (lf 981890277923422272) (lf 15637880999) (lf 15637880999)) (node (lf 15503777987) (lf 999913477223727184) (lf 15503777987) (lf 15503777987)) (lf 69826438225983)) (node (node (lf 352267) (lf 8053850136) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 720652915320127496) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 3293467)) (node (node (lf 10134659219) (lf 6863008545114027376684) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7231790286609372577804) (lf 135802102669479) (lf 135802102669479)) (lf 17114587355) (lf 3359067)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 7674638249566820237332) (lf 140200551833759) (lf 140200551833759)) (lf 9076870067985174806694) (lf 9329115164))) (node (node (node (lf 1204363) (lf 105557411463192) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 9371981922920320254016) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 50033081278531) (lf 1071957877524906022) (lf 50033081278531) (lf 50033081278531)) (lf 17249067201)) (node (node (lf 7527046280383705464964) (lf 819754091852234780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 738678308946083848) (lf 12953460909) (lf 12953460909)) (lf 114912791199888) (lf 3162411)) (node (node (lf 98966046916740) (lf 1026915279752134700) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953526455) (lf 936836692819181580) (lf 12953526455) (lf 12953526455)) (lf 1876195) (lf 3342697)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744825) (lf 828753600967917590) (lf 141300197744825) (lf 141300197744825)) (lf 15973564586) (lf 94567329103916))) (node (node (node (lf 4630683653) (lf 918834384642424856) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 983112) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1044942878038360132) (lf 44535388921925) (lf 44535388921925)) (lf 3260681)) (node (node (lf 1302663) (lf 102261024309276) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 855785093397463048) (lf 12282388643) (lf 12282388643)) (lf 2023575) (lf 3359035)) (node (node (lf 1269787) (lf 7084387492795500675124) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 7674611223571009454092) (lf 846779546229620890) (lf 846779546229620890)) (lf 127558718603460) (lf 3187075)) (node (node (lf 11611185285) (lf 9371981917422762115126) (lf 11611185285) (lf 11611185285)) (node (lf 1597507) (lf 936836693758705690) (lf 1597507) (lf 1597507)) (lf 1144045712428351662) (lf 100064618610742))) (node (node (node (lf 319495) (lf 12885426200) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 14630715482) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 7674737355146901635140) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195157)) (node (node (lf 11879456909) (lf 13690830876) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 8781541966586139164680) (lf 103916265447573) (lf 103916265447573)) (lf 122060556427418) (lf 3162439)) (node (node (lf 15944730714125) (lf 1144013269854912564) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 7674521155976508391444) (lf 69823216705591) (lf 69823216705591)) (lf 131407277777095) (lf 126452897726488)) (node (node (lf 11745419427) (lf 8412634134196832010298) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 891809493980594224) (lf 13758931139) (lf 13758931139)) (lf 7986798647) (lf 12885426187)))) (node (node (node (node (lf 286739) (lf 139647037456480) (lf 286739) (lf 286739)) (node (lf 15637815461) (lf 1144019866924679232) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 8560054952304818077732) (lf 57729259987013) (lf 57729259987013)) (lf 141304358953199)) (node (node (lf 1400971) (lf 1144039658134208536) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 6124985639985762959368) (lf 12819226791) (lf 12819226791)) (lf 14966972619) (lf 3440925)) (node (node (lf 12013723795) (lf 7084387488397454164012) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8191020978444014092300) (lf 100617327796375) (lf 100617327796375)) (lf 17114587343) (lf 3342687)) (node (node (lf 14966841503) (lf 12080578612) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 1044936278552674324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 66527500755017) (lf 819749699509993516))) (node (node (node (lf 1597587) (lf 1026915279751708696) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 13690830920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 999900283755282474) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3195139)) (node (node (lf 385035) (lf 12080021532) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 882793497022201864) (lf 864788446912544912) (lf 864788446912544912)) (lf 14027423888) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 9371972904725949218860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 7453223273088327909388) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 3309935)) (node (node (lf 12013887651) (lf 1144014369366540342) (lf 12013887651) (lf 12013887651)) (node (lf 106115557171361) (lf 1044936278686892054) (lf 106115557171361) (lf 106115557171361)) (lf 827437) (lf 98965106786356))) (node (node (node (lf 11074084997) (lf 100063611633688) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 112158239883340) (lf 3288703013) (lf 3288703013)) (node (lf 5167996941) (lf 936859785516154954) (lf 5167996941) (lf 5167996941)) (lf 3195149)) (node (node (lf 1695903) (lf 1144016568389681180) (lf 1695903) (lf 1695903)) (node (lf 6863008549520194945170) (lf 999900281473581064) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 135254830006422) (lf 3326271)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 855785093665898508) (lf 12685107373) (lf 12685107373)) (lf 1892455) (lf 3383707)) (node (node (lf 15369281669) (lf 864793387868880954) (lf 15369281669) (lf 15369281669)) (node (lf 5570617411) (lf 7453250302382673575962) (lf 5570617411) (lf 5570617411)) (lf 679987) (lf 1144014370239397942))) (node (node (node (lf 1368199) (lf 589848) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1144039658134208608) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 8560289158177139441734) (lf 1695823) (lf 1695823)) (lf 3211543)) (node (node (lf 14026940553) (lf 125351037239324) (lf 14026940553) (lf 14026940553)) (node (lf 846776247694688404) (lf 8560226073697495678984) (lf 846776247694688404) (lf 846776247694688404)) (lf 1810651) (lf 3293511)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 7453178241490100633620) (lf 106115691405495) (lf 106115691405495)) (lf 131407143526599) (lf 9060679704)) (node (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 111063023747146) (lf 125907840311429) (lf 125907840311429)) (lf 2023655) (lf 1105992)))) (node (node (node (node (lf 1106053) (lf 1144039658134208523) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 918839885153534016) (lf 12416589961) (lf 12416589961)) (node (lf 57729259986953) (lf 828759099599880230) (lf 57729259986953) (lf 57729259986953)) (lf 140204310388927)) (node (node (lf 80999653353768227677749252) (lf 17046683672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8559955857719852957704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040845519) (lf 3195173)) (node (node (lf 29139004465171) (lf 105564659515436) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 6051225687487578062860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 23623114846) (lf 3490145)) (node (node (lf 12886220958) (lf 7527109351664846848054) (lf 12886220958) (lf 12886220958)) (node (lf 175926223028272) (lf 7674755343157132083220) (lf 175926223028272) (lf 175926223028272)) (lf 15638257893) (lf 981879282806915083))) (node (node (node (lf 872488965) (lf 98960878764056) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 125351037239368) (lf 11611234467) (lf 11611234467)) (node (lf 120410282221763) (lf 1044936280431722544) (lf 120410282221763) (lf 120410282221763)) (lf 3318163)) (node (node (lf 1187979) (lf 864791188308672540) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 1044923083607834632) (lf 3557187619) (lf 3557187619)) (lf 1613973) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 7084369478396991160372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414162721943142426) (lf 828753600296828940) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1876069) (lf 3252619)) (node (node (lf 55528894275619) (lf 9371864823832450269238) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695649) (lf 738678310154043418) (lf 141300197695649) (lf 141300197695649)) (lf 1648378493358686254) (lf 12080734260))) (node (node (node (lf 13221601413) (lf 981886979388424216) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 9371972922318135263308) (lf 103915728511147) (lf 103915728511147)) (node (lf 12248998395249496195084) (lf 1071971072872398928) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3326221)) (node (node (lf 1140957193) (lf 12885426204) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856916) (lf 7305766411889671651336) (lf 169328347856916) (lf 169328347856916)) (lf 1558297154224275482) (lf 3440961)) (node (node (lf 102815008776339) (lf 8043645206227906461748) (lf 102815008776339) (lf 102815008776339)) (node (lf 864795044787683500) (lf 999900281742016524) (lf 864795044787683500) (lf 864795044787683500)) (lf 56631493189671) (lf 126452897726475)) (node (node (lf 8412526040113556504708) (lf 105565599039546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 101166076919844) (lf 13624729795) (lf 13624729795)) (lf 1859763) (lf 12482723847))) (node (node (node (lf 9739988966106397196292) (lf 13690830872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 17046683744) (lf 3154468903) (lf 3154468903)) (lf 7449747535) (lf 3326231)) (node (node (lf 7674638256168252833928) (lf 15301640220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 5682263784414951669772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034767) (lf 3162443)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 891800697082265620) (lf 106115691372719) (lf 106115691372719)) (lf 135805726941351) (lf 94567328481308)) (node (node (lf 11879637157) (lf 102262635233338) (lf 11879637157) (lf 11879637157)) (node (lf 56629748359235) (lf 891817190561988670) (lf 56629748359235) (lf 56629748359235)) (lf 206716307161192) (lf 1026932871938015243))))) (node (node (node (node (node (lf 155653) (lf 1144026463994478603) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 12483231802) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106405347334) (lf 936857584882286662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1810621)) (node (node (lf 1138699) (lf 119854821228568) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (lf 7449731143) (lf 3195163)) (node (node (lf 1812127763) (lf 17046683676) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 6493920523659648335884) (lf 105015777091751) (lf 105015777091751)) (lf 12913153249393756454942) (lf 3178833)) (node (node (lf 12819112095) (lf 98964100350004) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 7674593213570546450452) (lf 140200551866551) (lf 140200551866551)) (lf 8781695141208057757862) (lf 125353386082332))) (node (node (node (lf 1204359) (lf 1106040) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230564) (lf 1026926276210622528) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101532530700077023300) (lf 936849888703545382) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1153061708849987774)) (node (node (lf 112711552835717) (lf 918828887084204060) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 720660611901636616) (lf 11879702701) (lf 11879702701)) (lf 12396576851988690042896) (lf 3260711)) (node (node (lf 10182728842672787832836) (lf 9371864818334892130348) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 101165808320524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6913040483) (lf 3457383)) (node (node (lf 2885984291) (lf 864791188845625398) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 891800697216483350) (lf 106115691421857) (lf 106115691421857)) (lf 15235375275) (lf 11543085067))) (node (node (node (lf 2483134469) (lf 837769590141796376) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 125352379449416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 891820490707484740) (lf 14698504387) (lf 14698504387)) (lf 3178761)) (node (node (lf 1302667) (lf 864793387331960860) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 8560036922513145774088) (lf 12148170915) (lf 12148170915)) (lf 1826967) (lf 3522869)) (node (node (lf 153933305790484) (lf 8412535051706494795828) (lf 153933305790484) (lf 153933305790484)) (node (lf 855787295844221098) (lf 828755799320117260) (lf 855787295844221098) (lf 855787295844221098)) (lf 128108474425541) (lf 3473785)) (node (node (lf 15369281699) (lf 125356540198966) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595480224) (lf 855771900465889306) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040911023) (lf 837769595577647158))) (node (node (node (lf 1105927) (lf 105557948629016) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 14630518874) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7674737351848366751806) (lf 112713566560397) (lf 112713566560397)) (lf 3293455)) (node (node (lf 5436219409) (lf 589852) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 8560172030501967134728) (lf 103915996995749) (lf 103915996995749)) (lf 122610379350171) (lf 3195205)) (node (node (lf 981886983952621706) (lf 918833285130944564) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956091) (lf 8781541968785162420236) (lf 69823350956091) (lf 69823350956091)) (lf 108203214755541699262988326) (lf 119852807421959)) (node (node (lf 10847144912192639614982) (lf 102262635036730) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953832472922519257092) (lf 891806195445710890) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8121147447) (lf 102263910498362)))) (node (node (node (node (lf 155659) (lf 126452897726560) (lf 155659) (lf 155659)) (node (lf 15637733513) (lf 105559559307328) (lf 15637733513) (lf 15637733513)) (node (lf 15503843527) (lf 1044949473497514064) (lf 15503843527) (lf 15503843527)) (lf 1720444884563640414)) (node (node (lf 614411) (lf 1035953265466703896) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 6272523563778688778248) (lf 11745452199) (lf 11745452199)) (lf 14966989007) (lf 3326235)) (node (node (lf 10403094675) (lf 7084369473998944649260) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 7305577262904345001996) (lf 135802102669463) (lf 135802102669463)) (lf 14967070879) (lf 3391835)) (node (node (lf 14966579355) (lf 1026919679140855860) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 855785094202769428) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1908841) (lf 810742494416699403))) (node (node (node (lf 1335435) (lf 229400) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 12885884992) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99739700883462732043010058) (lf 828759099868315690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249059008)) (node (node (lf 918828891648401546) (lf 864790088797028380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 747685508200841224) (lf 11879686289) (lf 11879686289)) (lf 114912791199888) (lf 3195179)) (node (node (lf 1237015) (lf 11543511084) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1044923083876270092) (lf 12953526453) (lf 12953526453)) (lf 15369789635) (lf 3162479)) (node (node (lf 12013838499) (lf 864791192066850870) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 828759098526138390) (lf 106115691323553) (lf 106115691323553)) (lf 15168258218) (lf 819754091852234763))) (node (node (node (lf 4630814725) (lf 1026920777309929496) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 17046683720) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448843) (lf 936857586492899398) (lf 5436448843) (lf 5436448843)) (lf 3293449)) (node (node (lf 1433735) (lf 1026922976333217820) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 882806691161735176) (lf 12282388627) (lf 12282388627)) (lf 14966907031) (lf 3391803)) (node (node (lf 32437673631771) (lf 7527109350565335220276) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 8560054939110678544396) (lf 855786745484361882) (lf 855786745484361882)) (lf 127558718603428) (lf 3219847)) (node (node (lf 15369347237) (lf 12214796342) (lf 15369347237) (lf 15369347237)) (node (lf 4765294659) (lf 1044923084815794202) (lf 4765294659) (lf 4765294659)) (lf 974931) (lf 1026920777309929483))) (node (node (node (lf 581639) (lf 1144019866924613656) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 139652607492186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 8560181070686570725444) (lf 990906280989769868) (lf 990906280989769868)) (lf 3227925)) (node (node (lf 14026940557) (lf 112158239719452) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163571364) (lf 7674755336560062316552) (lf 846777897163571364) (lf 846777897163571364)) (lf 999920078253801626) (lf 3211591)) (node (node (lf 156132597514260) (lf 8043699249423435006004) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823216672815) (lf 6051225691885624573972) (lf 69823216672815) (lf 69823216672815)) (lf 131407277777063) (lf 126453166161944)) (node (node (lf 12282290339) (lf 112162668904506) (lf 12282290339) (lf 12282290339)) (node (lf 15369543875) (lf 104465953980478) (lf 15369543875) (lf 15369543875)) (lf 17114783975) (lf 105562445381696)))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 918839883542921280) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 8560081973902582349860) (lf 40136939708425) (lf 40136939708425)) (lf 141304358887647)) (node (node (lf 1663115) (lf 15435874328) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 828743704423596040) (lf 16040452263) (lf 16040452263)) (lf 16040714443) (lf 3490077)) (node (node (lf 12013756563) (lf 8412553061706957799468) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8559955859918876213260) (lf 105015642742935) (lf 105015642742935)) (lf 17114587295) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588483047582) (lf 8560145015501272629268) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 66527500738633) (lf 837764098019508268))) (node (node (node (lf 1597603) (lf 11543085080) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 1144026463994478664) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813212455107) (lf 1044936280029069354) (lf 113813212455107) (lf 113813212455107)) (lf 3227907)) (node (node (lf 647199) (lf 98964099989532) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 891800696276959240) (lf 1466419) (lf 1466419)) (lf 6107586627) (lf 3178801)) (node (node (lf 10256524826167014998022) (lf 126455380754476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414164371814629418) (lf 8560027917512914272268) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504007331) (lf 3342703)) (node (node (lf 15235113123) (lf 8412634131997808754742) (lf 15235113123) (lf 15235113123)) (node (lf 106115557105825) (lf 8560145016600784257046) (lf 106115557105825) (lf 106115557105825)) (lf 630829) (lf 1026919677798285323))) (node (node (node (lf 13221568645) (lf 1144014369366392856) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 1144026463994642508) (lf 3288702989) (lf 3288702989)) (node (lf 5436448837) (lf 1044946176573243466) (lf 5436448837) (lf 5436448837)) (lf 3244301)) (node (node (lf 1695919) (lf 105557948629020) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 1044936277747367944) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 837768494790950964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 882806691430170636) (lf 12953559221) (lf 12953559221)) (lf 61029942616135) (lf 3408255)) (node (node (lf 99517413499013) (lf 7527136375461634375738) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 936849887898239002) (lf 13356277955) (lf 13356277955)) (lf 1666396739890462770) (lf 918836587625283642))) (node (node (node (lf 1630343) (lf 8053653528) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 15435874400) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 8560289163674697580624) (lf 5436465227) (lf 5436465227)) (lf 3227927)) (node (node (lf 11879587985) (lf 126450683084828) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163456660) (lf 8560289124092278980616) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832853197) (lf 3342663)) (node (node (lf 2080595991) (lf 918833288083767348) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 765699907515662356) (lf 106115691405487) (lf 106115691405487)) (lf 131407143526567) (lf 8053260299)) (node (node (lf 15503646887) (lf 981886981401952314) (lf 15503646887) (lf 15503646887)) (node (lf 15369543813) (lf 114361558630480) (lf 15369543813) (lf 15369543813)) (lf 16577781943) (lf 589835)))) (node (node (node (node (lf 1138821) (lf 15435874311) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 9371864829330008408128) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 855785095410728998) (lf 57729796874309) (lf 57729796874309)) (lf 140204310257855)) (node (node (lf 81000833945388945089052676) (lf 139646433427480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381430828) (lf 8781316786604770230280) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1712209) (lf 3227941)) (node (node (lf 15944596496389) (lf 9371810775139363586092) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 6272586616372495335436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556818512) (lf 3514795)) (node (node (lf 105563922088080) (lf 8412553067204515938358) (lf 105563922088080) (lf 105563922088080)) (node (lf 21475369022) (lf 8560226080294565445652) (lf 21475369022) (lf 21475369022)) (lf 15638249700) (lf 981879286095626284))) (node (node (node (lf 1409359877) (lf 981883680853491736) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 786504) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 7305766433879904206896) (lf 13758980291) (lf 13758980291)) (lf 3449251)) (node (node (lf 1187975) (lf 100060390408220) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 828753600028393480) (lf 3557187603) (lf 3557187603)) (lf 14832672917) (lf 3375413)) (node (node (lf 12282159251) (lf 819754093060210740) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 7305658327697637818380) (lf 103916399583387) (lf 103916399583387)) (lf 7047258149) (lf 3375481)) (node (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 747685509408800794) (lf 141300197630113) (lf 141300197630113)) (lf 1648386740299874350) (lf 98965107179572))) (node (node (node (lf 11074183301) (lf 102261024309272) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 9371981929517390020684) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1044957171689521246) (lf 114912724082885) (lf 114912724082885)) (lf 3162383)) (node (node (lf 3288473613) (lf 105561169854492) (lf 3288473613) (lf 3288473613)) (node (lf 169328347742228) (lf 7674701293364533772296) (lf 169328347742228) (lf 169328347742228)) (lf 1558297154224209946) (lf 3506497)) (node (node (lf 120409073901723) (lf 8412580087702768582708) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1044936278015803404) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 94567328481304)) (node (node (lf 1368103) (lf 864793391090106426) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 891802896910827556) (lf 15235342531) (lf 15235342531)) (lf 16510632114) (lf 12482723851))) (node (node (node (lf 79791760533807327459983364) (lf 112158239719448) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 5302214727) (lf 3408153)) (node (node (lf 1204243) (lf 125352379449372) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 720657313635139596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701915) (lf 3195211)) (node (node (lf 6375596055) (lf 981883682867068980) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 936836693356052500) (lf 106115691372703) (lf 106115691372703)) (lf 131407143297191) (lf 98959536390155)) (node (node (lf 12416508069) (lf 125356808634426) (lf 12416508069) (lf 12416508069)) (node (lf 56630151028807) (lf 1044939577892864062) (lf 56630151028807) (lf 56630151028807)) (lf 25233924214) (lf 1026932874555457612))))) (node (node (node (node (node (lf 286725) (lf 1026940568519524363) (lf 286725) (lf 286725)) (node (lf 15637815463) (lf 139650460008506) (lf 15637815463) (lf 15637815463)) (node (lf 12027736546106338197510) (lf 1044943975939375174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17181671612)) (node (node (lf 106507) (lf 125351037239320) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 17046683768) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 3244315)) (node (node (lf 3422740499) (lf 139646433427484) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 828743704692031500) (lf 105015777091735) (lf 105015777091735)) (lf 12913288357382577569822) (lf 3244369)) (node (node (lf 14966595743) (lf 1144013269855109172) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866543) (lf 7453250299084138692628) (lf 140200551866543) (lf 140200551866543)) (lf 9076843046387410583718) (lf 125353654517788))) (node (node (node (lf 1335431) (lf 983051) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 9371972915721065496640) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101532530700077006856) (lf 999900283486847014) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1153061708313116862)) (node (node (lf 774698310208405636) (lf 1026915279751708700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 7674539163777948139528) (lf 106114751783085) (lf 106114751783085)) (lf 12396644407632502259728) (lf 3309863)) (node (node (lf 12147925139) (lf 8412697176895033917484) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 855771899526365196) (lf 106115288719541) (lf 106115288719541)) (lf 6778806339) (lf 3228009)) (node (node (lf 2886000675) (lf 8412580088802280210486) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 936836693490270230) (lf 106115691389105) (lf 106115691389105)) (lf 15973761226) (lf 11543863340))) (node (node (node (lf 4630618117) (lf 864791188308672536) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1144039658134208584) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 909834889216999492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211529)) (node (node (lf 1433739) (lf 918836583665713180) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 8781397851398063046664) (lf 12148170899) (lf 12148170899)) (lf 2023623) (lf 3359031)) (node (node (lf 153933305790472) (lf 100067638165556) (lf 153933305790472) (lf 153933305790472)) (node (lf 855787295844221082) (lf 7305676342096147333132) (lf 855787295844221082) (lf 855787295844221082)) (lf 125909316706469) (lf 3506553)) (node (node (lf 125905692565667) (lf 9371972910223507357750) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933327044768) (lf 891800697484918810) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17114718415) (lf 864791193341919286))) (node (node (node (lf 73735) (lf 918839882200645656) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 119854821277786) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724033677) (lf 8560181067388035842110) (lf 114912724033677) (lf 114912724033677)) (lf 3326223)) (node (node (lf 9731940489) (lf 139646433034268) (lf 9731940489) (lf 9731940489)) (node (lf 103915996995733) (lf 7674737322161552801800) (lf 103915996995733) (lf 103915996995733)) (lf 122610245001371) (lf 3227973)) (node (node (lf 981886983751221386) (lf 1026919677798449204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356211759) (lf 8560199054298754662412) (lf 35738356211759) (lf 35738356211759)) (lf 128108608643271) (lf 9060483096)) (node (node (lf 10847144912193109417990) (lf 1144016568389795898) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681079912863791333380) (lf 909820593955225642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523800679) (lf 1144016569262653498)))) (node (node (node (node (lf 286731) (lf 1106016) (lf 286731) (lf 286731)) (node (lf 12416589989) (lf 1026926274868215872) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 828753601907441700) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1720444884563640382)) (node (node (lf 1155211) (lf 15301640216) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 8559919828922833928200) (lf 12819226795) (lf 12819226795)) (lf 16040730831) (lf 3375389)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 7453151215494289850380) (lf 105015642841255) (lf 105015642841255)) (lf 140202699612367) (lf 3277151)) (node (node (lf 12819095703) (lf 9371972909123995729972) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588751548590) (lf 891813891221798932) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 66527500755045) (lf 810742500255236140))) (node (node (node (lf 1597579) (lf 8053293080) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 8560081977201117233194) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 918833285130780700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766673) (lf 792721504474628104) (lf 106114751766673) (lf 106114751766673)) (lf 114912791199888) (lf 3244331)) (node (node (lf 30238247673875) (lf 125355869110316) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565532897460) (lf 6272631652368769122316) (lf 105565532897460) (lf 105565532897460)) (lf 15369789603) (lf 3244399)) (node (node (lf 15235063971) (lf 981884780365283382) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 855785094336987158) (lf 141300197744801) (lf 141300197744801)) (lf 130857051963562) (lf 837768490630152203))) (node (node (node (lf 9463472261) (lf 1035927976698888216) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 8412697194487219961932) (lf 3020251173) (lf 3020251173)) (node (lf 44535388921869) (lf 1044943977549987910) (lf 44535388921869) (lf 44535388921869)) (lf 3326217)) (node (node (lf 1695879) (lf 12482723868) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 891813890416492552) (lf 12550824099) (lf 12550824099)) (lf 16577716375) (lf 3244351)) (node (node (lf 50029859676187) (lf 837768493180338228) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559227) (lf 828759097855049740) (lf 12953559227) (lf 12953559227)) (lf 125909249589412) (lf 3416479)) (node (node (lf 12148056197) (lf 139650191573046) (lf 12148056197) (lf 12148056197)) (node (lf 5033730115) (lf 7453223280784909303834) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 12214255627))) (node (node (node (lf 1122439) (lf 6443040792) (lf 1122439) (lf 1122439)) (node (lf 846773498580074636) (lf 1144034160576233562) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 8560226106682844512324) (lf 990904631520952460) (lf 990904631520952460)) (lf 3277077)) (node (node (lf 10805715081) (lf 1144026463994478620) (lf 10805715081) (lf 10805715081)) (node (lf 846777897163571348) (lf 8560199052099731406856) (lf 846777897163571348) (lf 846777897163571348)) (lf 120960977551514) (lf 3227975)) (node (node (lf 156132597514252) (lf 918833286473154612) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823216672799) (lf 6272586620770541846548) (lf 69823216672799) (lf 69823216672799)) (lf 135805324288199) (lf 1105944)) (node (node (lf 15503515811) (lf 918836586618650682) (lf 15503515811) (lf 15503515811)) (node (lf 15369609413) (lf 107764488863812) (lf 15369609413) (lf 15369609413)) (lf 2089207) (lf 1144019867797536832)))) (node (node (node (node (lf 548899) (lf 15301959780) (lf 548899) (lf 548899)) (node (lf 15637880997) (lf 8412634137495366893632) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874311) (lf 936849888569327652) (lf 57729796874311) (lf 57729796874311)) (lf 141304358756543)) (node (node (lf 1155085) (lf 126451891093528) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 7305577260705321746440) (lf 16040583343) (lf 16040583343)) (lf 14966972615) (lf 3522845)) (node (node (lf 801725406134829203) (lf 102266124582956) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 135802505322663) (lf 8781316788803793485836) (lf 135802505322663) (lf 135802505322663)) (lf 1144036915530023070) (lf 3408225)) (node (node (lf 105563922088080) (lf 1144013269855305780) (lf 105563922088080) (lf 105563922088080)) (node (lf 9371806279240076607646) (lf 7674728321559367811092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1621353597059760200) (lf 918828887084204043))) (node (node (node (lf 7158066364012550996100) (lf 837768490630152216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 14630469704) (lf 11745468587) (lf 11745468587)) (node (lf 120410416455883) (lf 882806693846089776) (lf 120410416455883) (lf 120410416455883)) (lf 3252619)) (node (node (lf 647215) (lf 1144013269854748700) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 909815094786473992) (lf 3691421747) (lf 3691421747)) (lf 1810629) (lf 3211569)) (node (node (lf 10256632912558071889926) (lf 11543707692) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414164371814629402) (lf 8781388846397831544844) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859779) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 112162400469046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 8560172038198548529174) (lf 106115288670369) (lf 106115288670369)) (lf 1957999) (lf 12080021511))) (node (node (node (lf 10000375941) (lf 864793387331960856) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 125358016593996) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 999913478834339920) (lf 44535388872717) (lf 44535388872717)) (lf 3260685)) (node (node (lf 7600842271574581133446) (lf 918839882200645660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 29140480991253) (lf 1071957875511640072) (lf 29140480991253) (lf 29140480991253)) (lf 52232909840411) (lf 3375425)) (node (node (lf 85232590831888008332066826) (lf 9371783757939645825076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 909828289194442764) (lf 12953559213) (lf 12953559213)) (lf 61029942616103) (lf 3539327)) (node (node (lf 125906229502117) (lf 8412580091001303466042) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1044936278955327514) (lf 13624713411) (lf 13624713411)) (lf 2023651) (lf 981886982677020730))) (node (node (node (lf 1122313) (lf 139646433034264) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1144040757645852768) (lf 4228259887) (lf 4228259887)) (lf 5436465223) (lf 3277079)) (node (node (lf 14027071633) (lf 786460) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 8781695088973470040072) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3408201)) (node (node (lf 4228112411) (lf 9371864822732938641460) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 101165808386068) (lf 106115691405471) (lf 106115691405471)) (lf 127008828350631) (lf 9329115160)) (node (node (lf 127005875298467) (lf 1026922976333529146) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 122058140024926) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023607) (lf 1138760)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 119859653066816) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 882806693175001126) (lf 44535120437257) (lf 44535120437257)) (lf 140203773386943)) (node (node (lf 81000834017446539126980612) (lf 819749693805658140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 720658412878348296) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 53331750412361) (lf 3162407)) (node (node (lf 29139004497941) (lf 11543314476) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 828747003226963980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556818512) (lf 3539297)) (node (node (lf 105563922088080) (lf 8486340043499488362550) (lf 105563922088080) (lf 105563922088080)) (node (lf 175926223028272) (lf 8781587009179482718228) (lf 175926223028272) (lf 175926223028272)) (lf 16040878283) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 98962489376792) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 139646433230920) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 891817192172601406) (lf 14698520779) (lf 14698520779)) (lf 3514795)) (node (node (lf 1302673) (lf 1035927976698888220) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 7231871349203642138632) (lf 3959873587) (lf 3959873587)) (lf 14765555860) (lf 3391797)) (node (node (lf 12282224791) (lf 7527091336166825705524) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 7453232280287582666764) (lf 105015911276715) (lf 105015911276715)) (lf 57731139018789) (lf 3408249)) (node (node (lf 10773348923200854310916) (lf 981884782378696758) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7121298999747529801888) (lf 765699907918315546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13503584176538181550126) (lf 98965375615028))) (node (node (node (lf 13221666949) (lf 12482723864) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 13691191372) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 1071984267011932264) (lf 121510062301387) (lf 121510062301387)) (lf 3211535)) (node (node (lf 5435957261) (lf 1144019866924613660) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447603) (lf 8560145008904202862600) (lf 103916265447603) (lf 103916265447603)) (lf 1558295504352788506) (lf 3522881)) (node (node (lf 120409073868947) (lf 105565196386356) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 1071957875780075532) (lf 35738356244535) (lf 35738356244535)) (lf 65427854647335) (lf 102263909990424)) (node (node (lf 56628540137507) (lf 918836583665827898) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 101166211137574) (lf 15235375299) (lf 15235375299)) (lf 2023543) (lf 12483387450))) (node (node (node (lf 9740205138888510980100) (lf 1144026463994478616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 15301804132) (lf 4228243495) (lf 4228243495)) (lf 6375989323) (lf 3424537)) (node (node (lf 1543675923) (lf 1144039658134208540) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 6051198665889813790732) (lf 105015777091763) (lf 105015777091763)) (lf 53332690034719) (lf 3244363)) (node (node (lf 6375858207) (lf 9371927873127721943092) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 1044923084413141012) (lf 140200686117047) (lf 140200686117047)) (lf 135805189808295) (lf 102263909990428)) (node (node (lf 11208532105) (lf 1026922977675739194) (lf 11208532105) (lf 11208532105)) (node (lf 12027628456416746422278) (lf 891820489096872004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 25233924200) (lf 13690830859))))) (node (node (node (node (node (lf 548869) (lf 14630871130) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 1144016568390189114) (lf 12416508041) (lf 12416508041)) (node (lf 13893165251) (lf 1044946174962630730) (lf 13893165251) (lf 13893165251)) (lf 2089087)) (node (node (lf 221195) (lf 786456) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 3277083)) (node (node (lf 5570224147) (lf 98967589650476) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 7010429357724455305228) (lf 101717107859607) (lf 101717107859607)) (lf 14967070927) (lf 3342673)) (node (node (lf 10671579287) (lf 8486529193584326639668) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 828759098391920660) (lf 140200551866527) (lf 140200551866527)) (lf 9076870068535266164902) (lf 126453166161948))) (node (node (node (lf 1597575) (lf 100059182235672) (lf 1597575) (lf 1597575)) (node (lf 1044936279761125512) (lf 126456722931776) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663051) (lf 1044936279760633894) (lf 1663051) (lf 1663051)) (lf 1148553160883421374)) (node (node (lf 918813498284261508) (lf 11543085084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 8559982879317617229832) (lf 12953460911) (lf 12953460911)) (lf 14027440332) (lf 3326247)) (node (node (lf 12147925125) (lf 119858310889516) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 891800696545394700) (lf 12416639157) (lf 12416639157)) (lf 15504023779) (lf 3309929)) (node (node (lf 11208532131) (lf 8486367065097252634678) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 1044923084547358742) (lf 106115691389089) (lf 106115691389089)) (lf 15973761194) (lf 94567060668460))) (node (node (node (lf 2483200005) (lf 100060390408216) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 15435874376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 936856486981271620) (lf 1679437) (lf 1679437)) (lf 3227913)) (node (node (lf 1695883) (lf 981886979388424220) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 828759097586614280) (lf 12550856883) (lf 12550856883)) (lf 1630359) (lf 3522871)) (node (node (lf 153933305774088) (lf 9371765743541136310324) (lf 153933305774088) (lf 153933305774088)) (node (lf 855787295844155546) (lf 7453250294686092181516) (lf 855787295844155546) (lf 855787295844155546)) (lf 128108474179749) (lf 3539321)) (node (node (lf 12148121765) (lf 126456051843126) (lf 12148121765) (lf 12148121765)) (node (lf 9445602263833815416992) (lf 909815095994433562) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17114718383) (lf 918834384642424843))) (node (node (node (lf 188423) (lf 1026926274868150296) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 125358956118106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 8560226103384309628990) (lf 990906280989769924) (lf 990906280989769924)) (lf 3178773)) (node (node (lf 10805715085) (lf 1035940071326973980) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 8560181037701221892104) (lf 99517816152213) (lf 99517816152213)) (lf 122060556427466) (lf 3342661)) (node (node (lf 8043618172539877081226) (lf 12080185396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 8781695091172493295628) (lf 69823350956087) (lf 69823350956087)) (lf 128108608643239) (lf 125353386082328)) (node (node (lf 88859811120685952352403462) (lf 918836585008037946) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512800755716) (lf 101166882226224) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8523800631) (lf 12885426183)))) (node (node (node (node (lf 548875) (lf 9060679776) (lf 548875) (lf 548875)) (node (lf 11879620745) (lf 12885491776) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 7453250307880231714852) (lf 44535120453701) (lf 44535120453701)) (lf 1720444884563509310)) (node (node (lf 1269899) (lf 125352379449368) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 720657313366704136) (lf 16040452267) (lf 16040452267)) (lf 13893198023) (lf 3391773)) (node (node (lf 10403111059) (lf 9371765739143089799212) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7674512144379207122956) (lf 105015642841239) (lf 105015642841239)) (lf 140202699612319) (lf 3318163)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751548574) (lf 936849887495585812) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 57731273498697) (lf 819749693805658123))) (node (node (node (lf 1335443) (lf 918828887084204056) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1144019866925072448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500821782538) (lf 936849888971980842) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 3187075)) (node (node (lf 253969) (lf 1026919677798285340) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 101165808287752) (lf 12953460881) (lf 12953460881)) (lf 14027440272) (lf 3260715)) (node (node (lf 30238650343447) (lf 1026915281094344748) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7010501415318493364236) (lf 1531963) (lf 1531963)) (lf 1892579) (lf 3285391)) (node (node (lf 11476983971) (lf 12214403126) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171377) (lf 936849887629803542) (lf 106115557171377) (lf 106115557171377)) (lf 827469) (lf 837768496066019380))) (node (node (node (lf 10000343173) (lf 12214255640) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1071965575314260038) (lf 42336231399437) (lf 42336231399437)) (lf 3178765)) (node (node (lf 1433759) (lf 102262634922012) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 936849886690279432) (lf 12550824083) (lf 12550824083)) (lf 16577519767) (lf 3309887)) (node (node (lf 50031738724379) (lf 8412553066105004310580) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 8560081960708442816524) (lf 12685107381) (lf 12685107381)) (lf 127558718357668) (lf 3359103)) (node (node (lf 15369412773) (lf 1144014369366933558) (lf 15369412773) (lf 15369412773)) (node (lf 5033746499) (lf 828753601236353050) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 100064887242806))) (node (node (node (lf 1237127) (lf 125351037042712) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 15301640288) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 8560226107782356140102) (lf 990906280989720716) (lf 990906280989720716)) (lf 3162391)) (node (node (lf 11879456905) (lf 14630469660) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 8191291192222633558024) (lf 828761849185206420) (lf 828761849185206420)) (lf 122060489179290) (lf 3260743)) (node (node (lf 156132597465100) (lf 8412634130898297126964) (lf 156132597465100) (lf 156132597465100)) (node (lf 96114251522628260181950494) (lf 6493947549655459119124) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 128108608413863) (lf 8053260295)) (node (node (lf 12282355879) (lf 9371864826031473524794) (lf 12282355879) (lf 12282355879)) (node (lf 13758931077) (lf 108864000491590) (lf 13758931077) (lf 13758931077)) (lf 17114783927) (lf 589831)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386246244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 112163071557696) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453641) (lf 828755801064947750) (lf 44535120453641) (lf 44535120453641)) (lf 140204310388959)) (node (node (lf 42334217805837) (lf 983064) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 7674512142180183867400) (lf 1450033) (lf 1450033)) (lf 16040714439) (lf 3178789)) (node (node (lf 1220629) (lf 9371783753541599313964) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 720660612170072076) (lf 135802505322647) (lf 135802505322647)) (lf 193520556818512) (lf 3440993)) (node (node (lf 10805821584) (lf 837769591081353270) (lf 10805821584) (lf 10805821584)) (node (lf 1581121) (lf 7674737328758622568468) (lf 1581121) (lf 1581121)) (lf 1621361843598311496) (lf 918828891312324652))) (node (node (node (lf 1089541) (lf 864790088797028376) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1144034160575987784) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893214411) (lf 936849889374634032) (lf 13893214411) (lf 13893214411)) (lf 3293443)) (node (node (lf 81605370723245044590002182) (lf 837769590141796380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 936836692550746120) (lf 3959857203) (lf 3959857203)) (lf 1810581) (lf 3244337)) (node (node (lf 10256632915856673923078) (lf 139649520484396) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371814563866) (lf 6272640659568023879692) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1859747) (lf 3359091)) (node (node (lf 1351717) (lf 918834387595395126) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8560226081394077073430) (lf 141300197695665) (lf 141300197695665)) (lf 69826438291503) (lf 12080021515))) (node (node (node (lf 11074117765) (lf 918836583665713176) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1026932873280389196) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 1044949475108126800) (lf 5436448781) (lf 5436448781)) (lf 3293453)) (node (node (lf 1187857) (lf 1026926274868150300) (lf 1187857) (lf 1187857)) (node (lf 169328347856932) (lf 7231979435594699227144) (lf 169328347856932) (lf 169328347856932)) (lf 1558297154224275530) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 7527136372163099492404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 936849886958714892) (lf 12685058221) (lf 12685058221)) (lf 57731273252903) (lf 9059893259)) (node (node (lf 125905692565637) (lf 8486367067296275890234) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235326147) (lf 8560199061995336056858) (lf 15235326147) (lf 15235326147)) (lf 2023603) (lf 102263910301754))) (node (node (node (lf 40133852209157) (lf 1026932871938015256) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449485359) (lf 983136) (lf 7449485359) (lf 7449485359)) (lf 6376005711) (lf 3293463)) (node (node (lf 14027202705) (lf 8053850140) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 5534689831825006821388) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3457353)) (node (node (lf 6375596059) (lf 8412697181293080428596) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 855771900063236116) (lf 140200686117051) (lf 140200686117051)) (lf 135805726941383) (lf 94567060045852)) (node (node (lf 8486322024707295297670) (lf 12483035194) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 127555698163816) (lf 1630279) (lf 1630279)) (lf 206716307161192) (lf 981896874993221643)))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 12885688384) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 891813892429758502) (lf 57729259970569) (lf 57729259970569)) (lf 1153061708850118878)) (node (node (lf 95117487743109) (lf 837764092583575580) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 828744803935240200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53331750395977) (lf 3211559)) (node (node (lf 29139004465157) (lf 112161729380396) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 7453178237092054122508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 23623114832) (lf 3391845)) (node (node (lf 12886220944) (lf 102266795671606) (lf 12886220944) (lf 12886220944)) (node (lf 21475369008) (lf 720660612841160726) (lf 21475369008) (lf 21475369008)) (lf 16040878251) (lf 1026915282369413164))) (node (node (node (lf 4630585349) (lf 12080021528) (lf 4630585349) (lf 4630585349)) (node (lf 12550791339) (lf 1035953265466703944) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 936853188446388286) (lf 13893198019) (lf 13893198019)) (lf 3547567)) (node (node (lf 1433745) (lf 12214255644) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 7305658325498614562824) (lf 12282405043) (lf 12282405043)) (lf 1827015) (lf 3424565)) (node (node (lf 819742003734659206) (lf 8043600170231632674868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 8560036924712169029644) (lf 105015911276699) (lf 105015911276699)) (lf 6778560549) (lf 3424633)) (node (node (lf 11611185315) (lf 12214599734) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545776) (lf 792721505682587674) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17114718439) (lf 1144013269854748683))) (node (node (node (lf 13221798021) (lf 102262634922008) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 139651667968076) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 7305793463174249873470) (lf 114912724082829) (lf 114912724082829)) (lf 3244303)) (node (node (lf 3288473609) (lf 6443040796) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 7305793433487435923464) (lf 101716973740197) (lf 101716973740197)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 837756402512576650) (lf 864790092555223092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244527) (lf 7453376395475658784780) (lf 35738356244527) (lf 35738356244527)) (lf 108203214782563847118798918) (lf 9060286488)) (node (node (lf 10846928735012479320070) (lf 1026922976333332538) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1017924579749298371) (lf 891803996422455334) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 8523817079) (lf 102262634921991))) (node (node (node (lf 9740205143287027277830) (lf 1026940568519524376) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 7449731147) (lf 3490073)) (node (node (lf 1812111379) (lf 1144040757645852700) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 6124985642184786214924) (lf 101717107957927) (lf 101717107957927)) (lf 69825498701855) (lf 3342667)) (node (node (lf 10805829787) (lf 1026919677798645812) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 7674584206371291693076) (lf 140200686117039) (lf 140200686117039)) (lf 9076870068535266394310) (lf 9060286492)) (node (node (lf 15637733541) (lf 9371972912422530613306) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 936856485370658884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2105565) (lf 112159246712908))))))
set_option maxRecDepth 524288 in
private def p25048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c34c45d38e6e174a00bc633002d18c631880168c5b18b400b4cfb80d233ea665c091199532ee02d8cba991f03c46474db181ea3262222c093088902b604680ac815302340544c8780e2321a0fbc07103ed090e048824299130244644440d80e6103209fc06f027d029e04680a6814b023405240ab811a02aa0b0c08f02c1057e047815e82cb023c0b24daf80a6326a63ac07118e936b629a80349b5718ac3024d3181be34c235ac06f030204fa355c6b50d550206026806d01ca02026d4c54707e9369e01180310819140669f81390a0219dc367836e9b4b06140cb4da381ea12ba366c6730d991abe27685148d0f1abc34346ff81ea12aa367c70f0d9d0f162ff8603077d0ef61e2860107791a9636986fe8c6f005c31b86a49b43023c0c58d9a9a83060406a4cf59a8208ca646c053191902de67a80b683c301a40f046618cc202da6cfc0bd019202026cec0f7091203526cdc0f71b33122c06a4d119a2202726cbc8b706ce230a6cac2a701a919b6397866c9b27022469f4d918dd2190a6c7c6830dd536361e784309a27344c05b4cfb84f233ea6c5c4470959362637586fb8e961bea6c1c0910506035232dc065016e196c3a4864300fa001467e4d1581e6065a376c0b71a2a04ca32fc0b70cb6197c3a487390c861bb46c183fc9b0f0c4c1ca4d8580e20a1406a4d8182ea021c6c04d83800e01f2681c2f71a0536060818d7f85ee34fa6bec039013935ee32386ac9af3037c23d8d6a9aeb11cc03283cf1ae935de0328d75882e0ffa381c703094535ce06880bd095d199633280b69ae318241b74d6f816e196c3a4864300f935b632387049ad7106431ac0650c6935a632d80b699eb33d41504cfd99fa07826b2c0651ac9359e32386b680ff019403f4d65807a01e268ec065007e107c03d4d0380ca347438786a503be00440028d029a3b019432586771a39344e68981e49a0f005c05b8d070c611ac638786b08dcb1ce437246f38da61bca688cd11016d197632e80b69ac7355c1cf4d618c8e194a117c331045d357e14383909abb02241174d5b8ea61b2e3a686ca8d5f1cbc3574d598e0e1b4c32c4d2f8d621c3c32b4261811a03a41308d2e9aaf1cfc36c46378e1e18da258c4b10a31335e2ef85f88e171d3438546c999ae1b2239fc7410e7d198e33180b68dab0adc16c439987321b543644d5599ce0b5a6a9c2b705ad35460c483949a9f1b0c36f874718f9353636186df0e8e17ea6a5c2bd06d20cd2687c0e71a1d1d3e3a8874f19d5352624680d49a8f126428a463981ca18e2679c0bd018633ca6a2c06f031a0c1409f4d4381da065269ec2b71a79350605b8d070d551aa63a486a88d431ce435046478e72191a698c0691a6134fe03380b71a2a04e269ec2d719aa0cd269dc7510d9134e606883949a6f339c2fc4d358d561ad414e4d33809e326a698c03b00f133a667485f88ca31d2c3284cf799ee0a72697c057014934b634f8d2b8e961aaa689cd130d41348e0348d229a23196c3a4864e8d3b036c127829c8c73023402680a48c5f1a74352862f0c72190c3788d109a53197c05b4635816e196c32f862f0c6a190c3768d119a2201f2693c7390dd93496352870f0de1348e0d281e09a430f3c2024d1f81ea067268ec079000604c268dc6510d6b1d2c35a4d198126345e24380d48ce71ce43394d158ce6344e39c865e8d7318e435c4d11800e0ffa687c08d19e519be3a4866e9a1b1cbc3434d0b8e921a72341c74b0d051ba63a486e89a1302dc3418d078e961972682c3ab0721058e04781628ceb19d439786a29a0704c403c8d018cde1d2432146698e9619a267fc6390d4933f635280b70c72198a0b3c08f02cd33ee0d281de82cf043c0b34cf9853233de05b8cf58d661d2432d4cf380aa0292672c0bd197302fc1ca4c81990217da642c1cf19711b1e0478166871f177c642438d871e033c1c6463f8c7e1b1a66accd50d911c262ef8ceb0d8b33943a746418d8a1904364870919e30cd42e884d899df17842c885f699db053c0b54ceb8bbe183a668ccd10d9133a616c8ce78e7a1af63a686bc99cb190439d85fa99c70a5c1cc4ce1857e0bb266fc11705b133762ef85fa99b7328c01a46d58c821b5266cc5e70c1d335e32086c58daa0e6a35fc7510d8918ee35f839b0c761b6266ac7510d7519fe15a82d88c7b18f433f4cd38ea21c22668c7510e75333e3488ccd8e821afa665c28d0485332627a83ed08cd331e279843d08cd331628b84b18e7e1d0438b44a7894e03042584cc3835606a41a44cc186ee0d1265fc4cb022932f62ff86030332065c0c183be99770b9c0868128992b0f6464a4cb9865632de1a982ea996b1a743a486b299670d441a44cb18c520d543024caf818203440cb4cad8dde32ae3978674995301cc247856d881a15962b2856d0bb5329e1a782c105d5329606380cd0069328e0d581ad0bb5328607681810329327e24c80d4993b06040cb4c9b81da067e0368080833702ec064819a8333067c05e81989933122c2574c978512172264ac093091e1112645c09307aa322a649c489192301cc1e9840c991f12242574c8d80da03c40404c8b88b6121c2224c89835e090a38fc74d0e3d321e2bd8c74990b17e4641c60d19031cec63fc7510e9d31f62f185fa98f717ec63cc5cd05ad31de15e835d066531d60d7828b03ed) (q (ReplayFast.packedGroup 6 0x244047820d06561dd409487bd023a2be45b7824916d91ea63d4808d01223b743d48355011a024410682689dbb0aa41334edb8c52188a769c3571da53b561aa808d01223b523f6c0930122373c2d888148fa302440478bbc8f8b1fb43e883630f891fb61ae83690fd938be23d8e2e9db3024404686031da91e166e785b10f091fee6e787fa9daf024c047850909dd3b5615482689da7071c1354b77964a2f0a31fc5e30c7d2c965bb8169164918fe17d85fb0c7e1d1a768c4af08d53b3e049808f09d93b362da85a89d9700a4061813e9cfb0d5473e4ec98c060f1a3eac4fb0fa9095635e825505b53b1e0d881b30bb53b1604482710cc53b0e23d83cf080a36266c484309d8301a40d0862c88ff11fc1e7855b08093afe045847d0e353af613e817d1a513aee06d8a889d7306241a0815e9d6f03cc75ac18301a93ace079818501a93ac614182571d5f06a41214e9783063a5a523c593148d3ab62c8858d14811d3e3a7873a9d5731d41124ea99d2a035404783489d4f11342248b089d4b393c63e4ea3892e187a750c0f501ce2c3a6c8cd9108053a7e25f83db0c3e15c42064e9d8072113404d4d2f849234ba343c1a50d0d34be04c8d2f1ab93a6e2bd81f69d33060c1c580bf03393a5e143838a9adb35b42514d219a42194a74ac091051a0352749c0df00f11bb603386ec9d2309240d28d5c9d1f017c01a4e8d8be6176a745c2ad06aa028413446ab84e20a643558d5c9d13120c2a983fe9ceb123c73a4e8783120d04146838a9d0b333436c4e8386e20b1c1a14e818932325a73fcc7f0c1539f615483c69cf7071c1754e798216057a73bc28d072539d61ec840c9ce717642a64e7189f61462737c2c1069139b60ea82f09cd70fb425e4e698bea1342733c5f5063939961a981cf05e5398e15f82ee9cc313dc6754e5f87da153272ec23b1965396e29485a49cb313cc21e84e69caf0a341c84e539ca60b6272ac52d0a5600d2729c5cd0bf539461a886049c9f355c1cd4e4d8e7e31f2725c1cf05d5392669d868c9c8f08ec2d34e458a52152a721c23b0685390615b83389c7f0aa41df4e3d810e02140b64d51851a0d046a84e3b80d21bc46938cff1a5200340f04e39811a039c06a4e378c06119a71ac4f309d938ce02c80a69c6319443754e2f879e1064716c3ff1b23364403e4d99830a03d46cc4e2b80ce1cc465681389c5319bc3274e27807e037c20f807c9c4b14bc2d24e2381b6113c022809c809b01340534e21821e1ad270fc50709cd38760c3810f02bd386e2a985b89c33061c09f413182f20bdc0984e1782fe057a70ac0dd008a115404e4e1389ce058a708c247034634d2707c63703c138360c083ab033936b629b8dac9c1715c42bb85da9c1303cc02a80a709ea0eca703c0f30329381669183311c0737f434f4e0187b6176a6ffc6f307f933d6044827b066233d26fecd2b046537ee0778df9809e067a1ddc2f701fa33ec33a813087670eec1d986049bef12242064df5857e0baa6f9c06f031a03521d7c3af0c0935866b0809a9be3063c09f4def85120ac26f6c3a5071537ae29485489b6f09e40d2808900d234a433186a10d6236da6f4c2a90c7135060378d409bcf033c0ca4de581a612a26f1c6290c41378627a86049bbf0cc40ba81529bbb0e4c163834886eb0dd406a4ddb850e06446cd4c9f8322327a6ecc0ef033d375e2e48dd58a5e16aa6e9c3cb07f9372624c8dc89ba30c5c18785da993f0a5464f4dcf8a5216aa6e6c52f0b09372e33a81e49b9318746dd4dc7856e0cca6e2c45501352d7e5af855716c9370e29485da9b8312242544dbf875218126dec03307e91c0e38d87029b770a542e44d7d9afa0e2a6dcc5ab0a5214dc0ec4db783be08cc17a8db5865e0e2a343c1530d0e08ca6d9c497192136760c183a703293636028819e9b030e341c585ed1afb0a5430f4d7b8bda187a6bcc49701a934d61388d350461098e02b80e704c602926bbc61d052a0e4a6b4c02f02220bb40ec4d218c8e01e2689cd7b00f1340668080789a230f5c2ed4cfd8d4632ac09c4ca981d602923a8c5f506350c8635081de86330c642eb83208e9b040c09c450182fa14023a5c0851a211d260348cfc8e8301a4689456d80e615b239cc08b1af118be035862e8e6f0f64654422f811208ba39ac08b1b191cce13e8d808e6311f4690472f80e63672395c4751aed1ca60428d7c80fb019403e407980ca01e203dc06500f5054e043815283bf01a40ef409d810a0272118c08904610556043815482af021c0ab440180d610021ffc06b07fd02660428098885b022c21643fd80d60ff2202c06b0809100e035840283c701a40f141e780d2079a0f2c06903c904e603381388267019c099413580ce04d209bc067026d04c603381308857022c215442f811610ba04dc085013508ce04482328863022c218467d8e8219f2380c74d0e011a3e3a6868e802f1ce400b47258e721c9234dc7390d3519ae39c866a8e371d246b4462d8e9218b237cc7490e551b7e3a486f88dbb1b7c36e46c38dbe1b0a34ac6df0d291a0636f86808e331c6c38c46938e361a4a391c7350e451bde39a86f68ba71d442e947218ea21c82369c6d30e651c9e36987288e231b4c38847078da61c1a373c6d30dcd1c3e38787308e1b1c3c39346e38e5e1c32318c74b0c611a663a586e28c67) (ReplayFast.packedGroup 6 0x2e740bd81a101be09cc2ad87590e91009605484f700e601bc0138019020a13442f685f10bae033425c83f50a86151c065802505e20d5c1a782430b92169a1dbc07100da2a442ad8a9a820b12e408241dd8dd6067637d842c820b0674054810709022a4c038806f0ab210643bb8f0b16d22e0c0bd83b7161e118c5cc83cf04362e24045827301be10640318f3d1a5201dc6938105080a00440ee8d3e876f3c2c22387a71e7d0ebe1db83ae8f4f036401c80711706018c68187a68eef033405d87ba8ab301b406680bb0ab1067625a8a93020e01b420b8447019202ec547819d07721dda083c0730972041a7a3c4b50c093d160d081de9e87118c0534b8d80e601bc2ea84d095273c2c039806d09722a4c5c68417171d3d062eb84d09e7b037c139871b0dda190c00180789e57008c00c835702513c460d287489a4709e46914f0d845a31da3a7c74f19ad35361278cf69a0709cc0d0824f0e9602741fd8653157b1a840f0480d8bc634dc33f47719a9a1b523b4cbf3082e2fba3b3cbfd082e2ffa2aec5290a9902a6054880c820f3c645bc40a9819a02ec0368f2b0152041c2acc4af152d041e0548f2b019a02ec039806d020e12bc572451d88222b82096c7710bf633bc2fe85dd0ed2162c2c98f10820f02a4795851d0e2e1cfc33e8147025a162c20881070aae1dc43b485930bf61d9c2ee8f0c825b02a4795851d0e2e19f40a3873f0bfa1dc2083c07100da12e455e410584e6018c32e86631e0e18c467f855d0ab2041408381df0ba604b439d85f70ee102a679580a91a06104c25c8f3b819a032405d84af032e2ffa681c0cd019202ec03984af032e300a14cc27d1a0502a679580cd017602a414c84190f7712bc5cd45878d7a0b6a14ccf2b019a02ec03982988b07161c2ea858281533cac06680bb00e602a414cc4af172d02a679d8f2b08263c2c5ca84b501520a643d3c21516fd0a662c582990f4e3cf419587ba8f4f0d5430283b916f50a660cd8b7a815301c45c180c9017614e41f6854716fe00f40d080a9048a06f434d86b704362e2406f827305320e5c0ce8b7a8153162c05d801901522c3c3d3824f1e7f086c5c447a79e7a1e9a79dcf2b019a02ec79d84af171d3cee795807309723cea79eccc50bf9310e621841f08263132621cc430832312279dcf0b1e73312c79bc413188d3cd600784049e672f140b48b269e573cac20e882300e63ccc78c84b917f93cce4118f2b0eda3c64798c07300de2e8c0a08b789cd713d47354f2f8bbe182a796c43d0b493cae03988231e5301b406480bb032e2aca411c415102e208a551c1a11e0d205e25885fc8f771e9c3dd81bb102d1e0e35e82d68eeb1dd42fe47778c0a032405d806d0046006476a83b106aa02940af87770f032a3c544816915451dde3bb878107da16c43c147578eae1bb2793cf2115993c9631d86d4952b01cc0368a99082a2a52716c015000a38b2791c4171809341e039806d15721054559412d825e04b46834f21882e10746214f1f8c861ba41fe4af3882e10545794d679ace0a7278ec06f1e3601b45574f1b96ea05045d04cfd99fa079a78cc0c90176065a73fce7f0e251d5636e87549e2f1af416c4f1597fe107c6054f13999a1c5a788cf0d0ecd3c3e73982ea9e1b01cc03885270b093c2e06680bb095d3c2632486ef082e0ff4003807a9e0f09cc3a4462f8c5e0782782c35106893c0e0d08f0184fe078277fcca508193bf624b840c8b5b14bc2d64efb81a203040ce4ef98b8214bc2bf4d878522361a77bc4631deb0f542224ef38bde1882778c0170d5a08c2697c27701b634a2344c33104921a240a98003002234ba344c6891a1a1ac432a822f000a0262777c4d502ad35c60be82811ae134be1388d2e8e9b05cc3a64eed80ce05ec3314eeb81ce0292774c3dd0bb53b9e13c81e69c3f05e409c443589e610d470f4ee587e6016c2a64ee39c9e17f2770c35b07353b7e2df8b729dbb16fc30f4edb8b7e1882741c34d1d053b561a686049da317ac30f4d4f8bc217da5dfc5f50bb52ee62f7837d1db52dce2738e7509a12dbe0c18e94964b10f42364807858a049417847fb89f6135a3f6c36707351f7602c80ac8f87024c0488dd48f5f2aec60e8413183d1e5e3cb84ee8f37023404881d504d51e5e04680910552071c1334791838e0bca3c6cc3316b6092461c44ef89de1f723c2c0c70172024c0468ed08efb16cc3fd44ef8fda13ba3bcc0930122373a277c4ef16d61e6c3bc814f018602e4047819717811dd639e86bd0da91d6e3be879689df1dd427787dd1daa1e44195878d0eb60af43c287788efb024c048877c8f3f353416c477d8b5e373c3cf475d856a047416c44ef8eea13bc3e1832b0eba1ebc15a877d0f0b04746a782d889df030c05c81970126024427787848fa3353c36a44ef865600a400d81290fa203140618093011a02440478b6f0662053c59285a9072a1874277880696df00a400d81290fa202340478b170492092c5df820d17712db61b4838e8fa302443e88b6d02d22dca5b6c08d01222c823fdc093012216c43fd4b6b8126023c27884ec8eeb1f8c3ba8789029e202427887e30eea1e240a78ecf10111dd63ba87888f7b023404882688f530234048826a8eeb1ea45b7808d0052006c048808f06561dd409487bd023a2be45b5824b16d92dbe04680290036))) (q (q (ReplayFast.packedGroup 6 0x5fc06a47b1804a1ec2635c1cb0a9531a60e5826c8eff00943bf4c538b421892621c1c904d930d6155826c980b1cfc3484bfd8bbe178c4a3468984ea1a225fcc4c51d3d2fa602f8da897c705d467a4bdf821235a25edc0e11e112e8e0428d2e973b01a475e4b9982f638aa5c6c4831c350eee0bc83ba9017126c4054b8982fe065a5c1c0f31c19147607f851c876f010c1db4105883204125bfc1771ddd2c962798b24948f16345234b6981ba37125a6c2871d6d08be13d822e8e6b11ec39a473180d61cc234dc18b0d351d5e0c58756964f06346c34ad585263a6a568c1911aed2b0607580a6956b043c70c4ab386563992394c0d90e512ab61a68cc0952318a45484a8f85822a3a3cdc3570f352aae1458c889553156c3174a9f810e02247204a9d851e035254dc5d706852a4e163831a95230df47794a8f869e0d0a544c5ed1bc5290e71681e2947f037c317482385820d3c1a2462f9c5a18ba40ec4990322187428a4811834a3b9a407c50909d1202e20b87a68f9317cc293857e8f77290c7568a3e8edb068413e81de809b03940264767831639e23b2c5330069182e2ef8c810c151d661ca8393069a0d22362c5691df90f96025841b0a7a0f9234dc49109ca145234bc53508761692190c03b1d25066e0d381f6825b08ec132410780b20292066c053033d018e2ad8f00804b3c64037806d004a1d9c0318a9c8193193c36f842c80c73c6403784171e162e92013c6530d3606f2012c767004e105c01281410259009e0138025022e033406480bb097a13d40cb84a9020d009e01287670336009c34b8f19025a033405d807100da018c0a08aab156e1eec10d8a89155a010475d84a9088e0c8234bc0270ece00943b681410d2e1b14038806d1e162b042ab881c8d8b01cc03885f11b991a5e0368f0b15e104b63b2812d0cd3186c3a243f98d8a182a013c767082e00940cd811700da009c78c8d071512086c5568a8f08c639ac55a808b079e19a43b3841700da01c455582730336341c01280fd008e01b40388aab00c6166c2a882150eb22aa2013c0250ece066c020841700da009c2238f191a0e086c55684171a0e01b40388aab01ba018c3b68321864219a2013c027004a1d9c0cd804101fa00641fa8539010a105c038806d1e322aac683854704362aa455681a104e6093c0de86971a163b041fc81e08643068413983b71a06194c09783208eb30684707475789ca0582334c2151551186e38c851e8ab30ee41d886048337066c01281171e323c720cdc06d033600940378a9f01fa3c2c567876708ea103c565861b02f619a45638559019202ec25a83b3032919a6036806f153e01c455d827301c61d5a30dc19b00da1d9c7858acf082a01c455d807300de2b44411880f0cd21f2418c835b0e9e204430e861b15aa0c7c2ad85d90b12202a334c80f00da2b440378a9f00e22aec03982f715921d3c408861d0c362b542ad880b0a5e16222acc06d155e066e2ac80df01b21d9c20b8413033630dc61a87bb1699066e06680bb095e01cc3b384171e7212d43b483b303351566012803b00f21d9c20c8417019a02ec03986430dbe15646218c570952111c22d8c5308f60f3c21645598c8619bc3228767082e0094038806f15262a6c7858baf184603f40988c3f0ab200943b3841700de2ebc07e86690ca200ec064802315222a3c25a8b570a3a1d62548c0c90046111c230846316ae026c0b4875983362f4c1d68a908ab300943b3841700de2ebc07e807118461914321803b00c6009c00c8c5101160f3c7608559182a30bc2a384b507ea1d642354ab181fa04ca54dc06f0ece105c3b28ba1153613dc662812c95370094321866f01fa2fd454ac17b02652a4e3b38413082e3c2c6234a919daa057a547c0bb0032029a3ddc0bb0032119405347679e321d9a3d3c7a7083a107c63747a798d2108463547678ece00940398bef0f4e2fa454787bb152201cc06680bb084212a460147bb80e61eec548c21b18092a3e039806f174603f408b8f3100762c9c06c8a8f041a2f6c6b28645024719a40914a8f80e62c9c06c806f174601c45ef81171e6200ec7998a8f17f20a660bc8298951f008c064815f065e01cc75c8be3151e092c1068bda951f01c40398bdf034a09e406c8d131ab91e9e012807300de2e8c07e807117be045c3b38f310192008c69882730c861aa4337813117f21e9c5478b271e663ae40af8be3065e3a42547c0250ece01cc08b8f3100e22f7c698864b0d7209cc06f80bb00320294122829c8f77108420f8c0308ca2ff23d3c07300de2e8c07e81171e6201c45ef8d310c8a19a401d81228eef13cc235476780e63ca23acc0bb00320974052455981120694318451d808205a40914025819a02ec2578024815313d425e4025804a02a478c810780e601b45588ab7081e2aca082c4150a3902a67858107083e10740828025015213dc039806f189631bc10a8b8d09a21534281c5f10b350ede127809c820f009478580731e321d9a082c4170826009479d40cb8a061c4433c4025819a02ec0838105097200940658417083212a45cd40cb80da12e406680bb152a12a454b40258032009c08283f50a8e2a4c25c84b5020e02a427b80cd019602ec039806f09a212a42f885f50bda009419683af0b9215641db881c8ab31204038806f082e2da45c18b7f1712) (ReplayFast.packedGroup 6 0x4a282bcec7048541561e784d50861414e7638ccaa0a300e403d5045803a4112827c2bd0669413648386d51229412e0c5815ea093017c01a83eb20692c6e04480871635411e2a29034816f09dc05b46ab8346091c355504580620fd2821c03300620b4468841b3836616a2781c45b09551c9e2aa8f030d4e1c9c2ca5041801e1d2600a8748a07f0204110503d8ce62ac281dc4f1101d40e60db8d54a06f11cc251503580be0762819c34f05e140c629884090b09187e2f6861f0a1240be2488444a05b07cc2f9852f0b0140ae257843708d9409e1a99026a0530aa40964cc58a523312192c32519c1409e1928df499f3038c23b8cf8a04b017c7dd4a3f84e628fa68bc17f011e03d468b502381c6128a682c1831a0935be0328d6ea04315bc64843e588920f9280fc0910516035280ec47b079e0ff20d9c243036616921d6c10f0ead0e8e1d683a30c09406e0bd8138a03314a463550178a52169a804d0090dad405627884e89eff3dfc28c501386b63dfa808c0df00f9403e2978e46a01b333c0b5500b86ba400a804c6cb2005401e21e8e34a00b0ad47f85003856e0cd2800c41318d912c62588cee9fff050455c45d3856e174a7fec4f10c09390e1a88e429ff708ec5474fbd9c8e08ec7ac4637834218dc3b64c6986aa31a25edc47517b53dbe3148f6e825b0d4409643b781b60eda692c34f1f791406033850083cb156c23f8d2503c93d3620e803f00f5095612982551e990a9615682a501a939ee1ab8e7a9ff30d5c3024ff781ea35227facced199e1b52727ce4f0bf13fce15b8ff1823a1e7a759c2891d650e061c0837f01a93dbe1a68f6e9d0b3a147db4fef89f633627f6c08d012611b27f5ce751bee119a7f4c13b063d3f9e18e81fb06453f962eb81149fc70fb42a44fe18a560fac2a4468981b61a227efc20106453f762ec85d5063915e62bc85da90870d8c4214fdb83220e427ecc48709513f5e2f98584945f14b40e2854a939f273c5174fd5895a1452185c30b0bb53c6e78d8aae9fa70fac25e4fd19f8e26627e7c08f01220d2270dce1b04853eee0498fba9f9b145434d8fcb83220d127e4c36706c624227e3cc83177d3f1627b84e89f870d744a344eb8d5e13aa7e0c2830512169a7dfc283048512b605e84ac96d301145b44fbd85820bb27ddc3d500691b462dd86d30da118ee31d82d69f73125420649cf940e0d744e74fb786c60e6a7dac2bf177d1da63b48aae9f4b17cc64185da93573e944d5499786c6265a639c3d31f6531c605f80bd07212bce6388af318e52b3620a842115993ece16182c50069320e1648c829f630c042ed4faf8992176a641c2cb0069276e2ef8c8287f3177c1fc49ab93b60da44d54d5b893e147a19bc3630c1e356c19b4fad900e0bc416180349f5717d47d4c2cb0bb53e9e27b860a90c30d744304fa586ce0d8c4d04fa3827a39a27d0c10d0bb53e7e6a9836319a92f8e0d28be29f3b18642ed437586e60dd27cdc5f10b013e662ef85e31399263e2c6898e9f2f02fc05e83929f2b08a46c682229f27163c54045f79ef217da7c8cf8b05d51d563aa860c924716bc4914f8f8be2176c3b2c5310ec907b629981ec9f1b0fa425e4f8b8382073401a4f898a22187a73fce7f0a313e1e1cd8e859d0a0b627c2c6bd0cf535e60398d789f0734441fa4c83990617ea3f8c28f151112b606884ac804b00943f84e77869239dc1a24f818e861c8c2b041ed83da16127bfc4f70c453a362938e8c9efb0ad42f182f88ebf00943af4f7b9ee20d0a7bcc5df0bc617844e44f778a5a070c2a64f75868a0d1c0488f709ee7023c04883469ee30b3416780349edf0ddc1e04f6d86863dae2cf85da9ed318a41bb86229ecf0b3429685da9ecb127c51a4f638be607cc29385990b01337e2e88cdf09793d86163838306853d3636b839e98a70d3462986291e99339e67382da980b30140b54f5f823a35a27aec49f0a2d3d6e1638bbe9eb317641a14f5780ba0fd27aac52d0386152a52dc5df0bc2296a7a9c5f10bb53d462788f4f80be016c25e434b858e0d2a794c1f31e5137760b08ddd068d3d361bb8a9a9e971c3437847218e421cea2f4c2b50bd2174a671c35b19c53d262938b729e7f06ec6aacd5518f93cf60a4816a9e77015c0564f39856a0b5a798c34d058e0dc41a24f298be62a4a78ec057014d353e2c68d4e9ad30d9c6b4439d8d2a1b741a88cb3068605241ad816d073a025414b82689e33256c2d789569e1708ac026826c9e1305742744f018bde188a777c1cb04c937760b08ddc95372a6c3114ee799660d0c0c481609aab0ad46aa4ec18bda176a75ec6d505b20ad44cd4ebb8be2162267ac35519e935766ae85fa9d731a3c0b74ce799ce17f275bc59312cd3ab62c988e29d3f03441c94e9b86520c62749c10b02513a461ae8ea49ccb0d9c7524e2d829e3902715c1890721386e01786c69ac7358c2fd4e0f8706383a70cc6290c3d383e2f7862699ab33546e34cd186c6335c6688dc69c1b1b546738cd69bc717ac2c443dd87ba0f542a44dc5829e22ba6d4c31d1b0f061c08781609aef35542fe4d698c7619fa629c37718a531a61548c689abb161c39e4d31806a0b3c2ed4d2f827639a2689c4fb0e9d341e07187028e27334c3894c538c52314a681c36313f933d6154826c998b16642a54cc187e232260eb854c9903)) (q (ReplayFast.packedGroup 6 0x436458180e3206d078e57f88771626155c6d78b0908220f2c0258b1109020ffc3788cff1a462c043778cab0e4e078c17b8b05160e084c10c818315fa275c58141e383c6004480d41bd9dfa1544691869f0c662c140de821921511c9e6d78b15161221dc5898aff01da4254393841108362c2c5878489015212a2393cafd214e1c9a6e5c21b160904de6e58136a1df107c7a2c40d07a62c225c6c49701da01b40488b6f051e2c1c06a8d4104fa05fc57b8af905ee1d3433b8cff1e8a2e324ebc28f012203b403689d7161e3a2406a50ed962a11e4071855104de131c57b806702f2079c57f828b16023b1438785bd0c12434e25f8b1083cf05e403382f719fa34a469f86a10022079a67ec00b001a33f265ac0e304de0a441468aff1602430c57e8d23196a434a783c089034a3c1a875c26f050a0a1c57f8b07034a0bdc0f386750e9943a657b8313160d439e09f8af69c4305ec0bb8af715f2388457d50e5852200bc08990e50bb62efc2f881f6a1cb00bc1488573219e07da871c6e9219e321c63a8b0b0aa215ac2018419162537b66f68b04a1c32c140fd8afc971b2e3457e50df80da03bc06a50d5811209ec6944e8f9a223a3a183cb05060e2bda025cdaf161212fc58580ed19322c3c6c68afd0096435286ec41521ab21dc5894e89834209cc071849909262c445868afb011611d403590d7203a1bc46938cff1a52077c0bd817705ea2bdc7108af88dd703b47508a8721ae00f486d4595843a2c0a1f2cda51621012e1e590d708ea0ff429e804b07961bac34c83e5161a1bcc32686f10e1a435c86d8a871d1243642498b0321aa165286dc0e100f943562a98b150aae2bfc14980710de61934693858f08ea01ac0718e2721aa2a1c07680d502e2060c6948275160d3a266d78b0907962c543928b03041e3a2286cc2191609435e20b840f150e36bc58450d581162c340448b010e4a168458a50d3848e0a727a5c30716093a262a98b09214e10447448f4b0b2943460bf8afaa19f0c0c5824f1181123c42866ce8715f1430e86490c2a197005403150c981c609fc20b8aa8a18f09cc0348663218b1c3c2dc50c3950e2e361098b048e5b022c239865a875b3724583817502f22be41d68af68e4b09dc2a984750e4a1cb42dc472584ee038c5c6829d0aa6105439285b10b292e3613b8b8d0d6542ee581827701c6105c5548aff217643060fd8b04a1772c0c85d8b13082e09dc0718afd007a01f43218b8d8df22e3285dc27701c6105c5548aff1f9308245824d03852a187485d4a2595f61ad4500c10f13ab2be40bb89cf89862c424e4c063161521de10f8b049063156c1e58483080920be41788310b6621da491c5b1124520be2d885af105d271682e8b749357340c511499d90c226742d889a4934f269c500835d139126964e28a2506ba27fa4cec5b11237246c4d2836913a9246e1b38363133524464d3836706c62672435c4c50bb52186430890b12220da448d48619f92243c1ae891690a7210c430886a8337066c11548439086214a422c9ab139d11861a88844875f11841d749218b5e248285fc4cf0bb542f66418e66a06f112481b4d599ab2128a659c27b0e05056e0ad8822908b32cc0c483429087210c42250bb8bb2167c3ac44eb8a2a13ac06a50b98226057a85bc0f11bf1265e1b3899695c7105c2078ae2a16b073c66250b38126024404783470c0613b2769c08d01223b4a858c4f507da3fb2857c4f50126023423544eb818e030c049808f09d542b61a68fce8f2f363c3cb45ad812602442d64f338bae17642bf4b8b82822e2a742c2b71d091e9e2c584190f4d2ba62ab8ae896f33ccc5bc458f8ef2163a855c0b90036067a854c2471605429e57e853d16110d2e048808f07060d2a838c68b0d4a10c2737c093012216aa18dc5f306351616048808f1cdd0c6e0f985850bb20c6a737c34d068d363e048808f069e39ba410c7311b1e2dfa40ac5eb0a5e41c22c7c7c30b1d1fd629785da8b1f20843fa858f1029412e019803105a138d60188e352096139a852c35104b60a1c1a4818901a9428e01a815d1ee94286294803104760b3c7238dcf1966124c0ae844499130fcc644509f84760d44096826b213b03a4053509b86ae071c1324d7b8a1235ea3aac3630eaa3eda84cc36320123eda84bc2950b4d42560768d8ca12716242cd509181fa2a523c1c71f0f06173c2a0413581fa04d269bc5e31a6e3ce2847c5af10f5423622f80eb1fb1422e11d8e828dc31ba4370508988ca38ca843c1f7044142160bc8ab09e9b03847a64e4f8bc6393a05bc0e3016d420e2f98322a1033bf4268507f8a5e169a83ec17f1a2941ee29785bf0b4d41e67d08034a0ef045c3ba4e3f8c520d541be8e3ea0eb0ddc1df50739c6a1d9e3b384e6a0e316fc2bf4dbd803e36f26b2c0df1ac941be07681969d671264759506d8bda144c3114fcb83163f2a835c5eb0b7e1602834c2b905b13cbe27d8f2ea0cf0da415e83328eaf08ec1a383430bb2044c3ab85aaa0bb41745914df5821613a2514c3271be9275e048828f1fed07b62f881ed206200d24d3ca2913ae0da44d34aa989062aa2832c0d900f90e6663b835d0731418e0f98222a0c318a41c08622a0bf0ca41de4dcd9b9a172282ec16917812f2e0b48bca804f010c1278027076d416e01c80988207040c09950599f42) (ReplayFast.packedGroup 6 0x8c025830501aa035c2678b07037a2bfc034810f15f2021c0888aa30c0e186430e85db162205dc2ce8b0d08fa135433086e30a090c5e30c83170eb10c1618284cf160e012c87d8b0f214e2a1c06f8b0315f60eac68f4305899e2c1c2188b05060a2892218c471037a2bfc034810f15f2021c551801d0cc634a43328cff1a4e1a942ba8b150862123c2438b0b161e156c86580c10e5618d2218c10f15f2021c5518471037a2bfc03486650d4a15d42184635833e2a1a218cb0d162a11c40438aa300d2199435286630e1e396c21884d516221254585855b0b7110c62388031003a10c421783cd088e0fd4584457588e2125c24c849316162c4482a8b0c899f06f457f8069021e2be40438aa302ea15d42be84cf08e2125c24c84930cca2c2c5888b0d0d4a4152267c575021e2be40de8aff0222133c2a887490c6a2c023a4caa3034a381231ac59f1ea5133e2ba84cf0afa043c57c81bd15fe04443a48069099a176c2cf8be2899f15d42be810f15f2021c5518175037a2bfc03481110e92199435286351a1a03ec5888d49161a13545bf83311602167c2ed8431079e133c5854d4995f201a42d08be397c62c023a4c7491622120423e8b0b161a32fe2ce90be8e93132c5858cbf08f62c3231ac031022215d40878af902ea021c55181bd15fe01a42be866108e21d2458886a30c6a2c2c23d8b0d197e1544691910a997f17242ce86170bb51d262408b0b0c6b382c77e457d804600a402580d721f603542468b0e8aeb008c014804b0aea035c06a8caf15f515d658a810f15f205d40de8aff00d2021c55185751a52349c2638b0b0ab61d2420245758222043c2428483162232fc58541bd9e9606f22b3c48304062a1c85d8417040a18d42a98b12837b044401781f7037a2c2c1ffc5750afa176a0dec111005e07dc2b98b150aa2043c57c8aa31a9206f45438567090643ec06f8b0f1606121c2458205161a2c4458983cf09aa10646c483fe8acf06f42b38a869a93044401781f70ae62c540118029009603546a48a87040603c45874d498052008c02580d501ae044401781f7021e2be455185678ae62c542418551010e17c42ed8567162610645128634954700a413780230096352458a802f154640dc0fb85c101aa15ac58985511ed62c2c05a90a7150e10642018b0515f61bcc0fd864d0dd62bf2853c1e315f541c67508afaa06f2a8c5c68b0304ea43da7b5caa31ed62c3481b8d49162940de0178ad50b3a3eaa6a4cd4915453dae5518f6b21ee0b2c140827b162a2c042cf8bbe9ed7109c551826f005e07dc56a8e249a9309dc7fb4cad96fe2c325a6c139195a40722bcc41721ba2a1a2b9c5730af12a8e57f827d160e09cc58180291546008c5a68afa95472bfc1398b0304fa2c1c1378aa31a92341457d4d4984fe2c542498b0d092e2c2c1e78499162209e4580827d160e02d407d832f06822be426a907116fd2a8e13f85c51629275e30c8f6a8da7155413f81e10d4e1c1c36989d6948715442bd872b16150c2e165830a8cb70a246a44595848e33da058ccff1021012e853865b150e012c6b98b0f21f643d458590f315fe05c406880bd08ee36340cf8afd0042014c2068b090aa2106c0588aa30b29196e0258d73161e43d458580d1083a10845848b13192215a481b8b14809735cc587804b08ee429a058cd73161e43ec8798aff010e02c457c818703122bdc0f38b0680972bec6b98b0f21f6290c8798aff02e2012c0bf8183150e2be4583808704fa196a87dc0e121f5290e2a88a43220a2a1a885c5a11601441687a8b0b01a202f42068021033d290e2a890f5161605c40688a43081a39d41e98b0d1612022c8824a43a1e6290c57f51098112022c87f8b00a20b00fc6b750f5a20a43d2883c40f1ba5441657d8d73161e11d48798aff009605fc0c18a8715f22c1c070873290ef21dc5434a4384fa290a881c4c715ed440629785a10b01290e5218b06a1ff168458650a7a14e2c42879c17115f6078c0bf818503062a1c57c8b11160e40dc0438b15160a082410081fb16262c0c57e80df04ea00f48798b0f21fe35bc240847d16162c342bd8e74a1ff107c20c8b09161615ec64950f3884243ca87ec0df21f72bec0f18a86a1f309dc15050f7a19e2c1a879c4771add16562ca8b12a14f061457d5037a1e243cc5898afb030205fc0c18af715f22c1c8538b0515fe086c81b8732a1e705c406880bd21ee2bfc13f855521e62bdc57d817f03062be4583808705ee1d0407090d0a1ef429c87acaf721e7060457d50f1890612148698b0aa1b3131c58550d1895e2c3a853ca43214d42a60de8a86a14f06f4853808721a22be2853ca87160e0a040b88b0515f6080410481fb030a2c0c5898afd1622037c01e84850c123bb46b7870f0832107c21085bd16162c245878551192540de06f8b029fef2e345814d419f922c4a5c6c2011609290e0c18afa93af09fc23884950912123c2de8b11161e2c3421080e10e5a13fc25247278832155c521463388e60f3421642038406082c58187251625078e02581bd840e2c12025c877162603b457f87271b5e012c5858b8d193636345808021006e2bf485381a50379012e0258b111b5e2c243938aff10ee2c4c2c780ed00da155c20883cb09020ffc3788d2719fe1c146918b01051e078c57b81811a823fdc2498b0f161a)))) (q (q (ReplayFast.packedGroup 6 0x406a1d2c5b9160603cc2b88b0b0c3a2c542ad81bd15ee012c2bb89c905ee2c1c58283a5032918762dc8b03037a2bdc0bd8aa301f6012c144857d221234fc17b8afb160e0eac70341578ab6055a2dcd0fd0aef06f457b817b0ae22c2c55181570ab6155c58a8b13221206f457b8aa302f62c140318af9022603ec0258d3f05ea0bdc57d8b07074e0cb414a838b042a40ca0abce3b20821012031c15700c62c54011802900960a242be857701aa15ee0798afa8aef018c58a81bd15ee05cc04385711616019c5518471092612343328b0d161e1bcc1e7857907f9055e58190fd037a2bdc0b98aa3010e019c395865d1a5615ec57f85b9160a0bdc58382f502ae1874580857b15fe0694551804b04660cbc2bb838a8c3b06f457b804b02923f940318b151606055c2dc82f50af62bfc17b8b070c3a2c4487e81731546021c033872b0cca1c4432e868301f61d64303850509aa43fa3acc04b072a16841978cac8c3b00a40118031003a00bc30e8d031a620e52395c1bd15ee15ec57f85b905ee2c1c17a8b0302ae018c58a81490ae22c2c018801d004600a4025848108f62c44586861d0b420e547b887588b732c0c0ab85711616008c014804b0e562c0c87e85b8899f37245884157a1fa018c58a857b15fe06f457b81730ae22c2c55180fb00960a541478b0716020bdc19884cf0b72055c24084d31622171c6a340638af62bfc0de8af702e615c45858aa30ab6120c0318821160643f456a82f719fa2c1a410c0630ae22c2c2bd8aff0ab606f457b828321d62c02031c571161615ec57f855b037a2bdc07d80230052012c55e806301ae43ec87e89c901aa2c3c58182f70916121c5838b0516222c341d28db51041018e2b88b0b090615ec57f855b037a2bdc0b9808700ce2a8c331866519fe1bcc0314ad58ae22c2c24181bd15ee05cc55180870af62bfc2ad8740957b15c458584830af62bfc2ad81bd15ee05cc0438aa305ea1d044e4c571161606f457b80fb004600a402580d721f60354587848b090e2c445cc8b0c8af715c458581bd15ee03ec0118029005e012c2bd89c901ae43ec87e8b0f16060a146c2865b1b3607dc2438b1516220bd41028b0d1626154c5cc49c9829215ec4e481bd15ee05cc043857116162a8c55e8b15160a08241038b13150e154c6b54abd810e06f457b8173154605242bd89c901f600bc14981f705ea34fa4e4c571161606f40178483162a0a4c0fb82cb022915ee2bd8d408b7306f457b808702e603ec5518d3e8af705242b88b0b037a008c014804b0b1615ec14985b90e5711c423a907101a916e60de85710292162c2bd82930afa15440de8af702e6021c2b88b0b15462c141038d6b150d15ee79981148ae306f457b806715aa27242b88aff0d562be40b98aa3010e1cac331870f0af62c542a885b88e5727242b88aff03e2008c014804b01ae43ec06a8489161d15c60de8af70ae205ec8694571806200a4011801d037a2bdc39582f7160e2a8c4e4855115aa33f417a804b160a15c458183a507163dc43978b0f21f63c445808e87022915c60de8af70e562c1417b8b070ae215de1d38afa8ae3272455e85710aee2a8c56a8551037a2bdc39582f7160e33f417a8031003a008c014802f009632fa55ecaa321fa2b544e485511e222c040de8af70e560bdc58382f5162a431c55e8087072e433255ed0fd218e0a840068abd0d6d33f6143828d16062c0487e8f1095ab272439582f5037a2bdc018801d004600a4017804b21e22c1457d8b1515aa15dc2b88aff05ee2c1c14a83a7197f34c41c54be3960e3a545804b7f837a2bdc011802900962dfa4e4c031139210325bfcddb01ee2c1c6c282f715fd28065518c75160202246b749c98e560bd40de8af7005e034c06081f715fe0bdc408cb07160a367457d472b837a2bdc55180fb0e5611c424a848f09122c445868b0f02f6022c87d8d3e8e571cac3a4c04b15f63a840cb472ba1a643ec018840d0aa206f457b8aa301f605ec23b8d3f010e33f457c8aff0d57044c1ff4675a0422c4a002c00500f918d68088005800a077a30cc675102115d65c68afe899f1a1435081a5062f0bdc0ef41bd954603ec087811115f2021c0de8a01062e2c541448295051e0a4c5818b0716022bfc87e833100d2133c58584cb162232fc5868b7f08fa3422267c1bd062e2c541498aff0aea0a3c58081a5154602fc1448b0303c2155c5898295160e2c140878af9066243f4025821515fa133c3554575837a0c5c58a829315fe043c57c8295160e0a3c5808331034a2a8c7014317837a0c5c5818283050a2c0457f85750d3e18642a88d228c3315d434f81bd062e2c0c1428aff05062c040d289c9037a034c6d34575821e2be40de831716060a1c583828316020cc41428aff034a2a8c6fe4317a1b2429c5438065021e2be40de90fd140202fc0438aa30096120c33186b9062e133e1cb819515f50c5e87e90f880c715d40314305807e3d120ded0d9062e2c54014802300960c1406a81bd15fe2a8c2678afa8aeb005420244cf81ae078c7508431a1ae2aa4543431788620c142e4804b021e04442678b07062e2c3421885511c1615d458543178b3a168418b85da8aeb00a4011804b060a035406b84cf160e06f457f810f15f22a8c07d847b139e01a404381770e82198417a8d0d072a0cbc5bf44318052) (q (ReplayFast.packedGroup 6 0x6940448475214e2a1c20b806304e643f4032865f08ea429c543841700c6000c57f8273005a077c3538d0b0c8640440038dfe805b05e457b82f51449000e001828b1602018c87e90c11c222bf2001c0710096000c5878d19161a00b40de8b0a805b000c58780710096122406a802d0b1e2c4c2b78df6837b000c58781bd19322c420dec003161e018c011804b051a2c540de83cf08f609dc87e808b214e2a1c03286650d4a0c162538447085906f61f2817b21cd000e0388063052e429c543804b1f922c4c2c7842101aa06f41da8b0b0e4a2c542188499092607dc5888b0d05ea0f941838b4d203a000c379864d016106f658981bd08162c2a0dec0630e4a170458a406380c62c0a058c41721b5018e0de857500c6163c02585550aae2c5458582891af1018e8538a8700c601c403980b115fe2c2c20c8b05041a2bf40d0803d00fa190c3748d0b03c202d4201406380c62c542c7858b00960c142458aff0b06159c6c180d5160202c414380891a462c1c35084bf21e22e74588448b860a163c0258d8508162c2c0fc8afd0162122a182c3050ae9122e8538a87083200f42388d90860b018c58a90a7150e012c13f85671b062c040588d231a16190c1828b0b0906122a182d0a7150e43bc8538a87060a01f22b3c27f0b1e429c543804b01a611c4058848b16161cbc24a848f161e2c4458684210e5a1b4c0bb817d034a2be45838b0106823ac40d08afc8917106431740638b1e429c543804b00c60a2458780d521f611c424b849309322c2c5868b111aea022c3788d2719fe38bc01e8afd03f22bfc2e290a7150e012c5ce8727160e0bd41c983ab15f511fe17a83ad85ee439a0f1c47721a500165858aff000a2bf47448b1521921c94245400584e601ac87d847121862c542498499161a2c4404583cf0af200146948d2707f90016011804b02f62bec57b81e3150e407437886f319fe19341d6800488632c542498b0d09322c44045806b21f611c40d381af15fa2c04138859507ca38821dacb0321fa0ed40d381af15fa384458043b5891e2c3424a8b11092e2c5487e802303ee0f94854842107690f960bd817d21d10ed6032808b04ee11c46838d6f1d4e00dc1e98ca4875b0bd409f43a58b42022c5864315827e13247d8428d95f603d4141c48d095d080e1e986c4837b372c58940b195f643f458190fb161e012c58283b51a3d01fe3638af880c703dc32d40238ae22c2c0318af90226008c241848108f62c545888b0d0b3a176c30b869a8047008c014804b062a2c440588283162a126406a907115f602c41418b1522120c5458883a504062bfc2b88b0b037a2bdc0338aa3004600a40f18eb321ae2a1c581865f051a1bc43798cff0c9a18d4097807e851b15c4585820315fe435c014802305062c5418a8b111d662c0c0f18a87147e15440de8af71546019c05883a52212197c80e83ad16190a0e05883151622008c0318af905062c0c6d08b0f0ae22c2c1018aff074a2a8c57d81e308610a0e2b88b0b04062bfc18a8b110162008c0148afb03c6366454390c9161d02c61018aff0ae22c2c0de8af715460f940588567162a156c0f38b07050e0a345818b01196a348c58786a70de611fc4188b0d19162c22058c0d304062bfc18a8b110ae22c2c0de8af701f602bc87d90fd161e2c0c5bf8289050604e458a8b010cee156c058456784062bfc0de8af7154603ec14a828f160e2c040bc82f71b250f961018aff062a2c440318af9037a2bdc55180fb09ca2c3404583e50ace2c5414a8b0702f235fa2b3c06315f20c5458884e5161a134c1018aff0ae22c2c2ad8ec287cb034c18a8b11037a2bdc07d80af21f643f45878b0316fe04e433886fb07c9122e43b8b128407080c57d43e580c62be42b88b0b09a6139439a8b0c8407080c05f831507c9080e18a8b1100c62be408981bd15ee2a8c07d802f074a080c58a8573221207dc17a8d3f02f2439458342038916080c543857116162e3485d42038ae2080c585448b862a2c440118029161e366457d43a5804600a402580d721f603542458b0e862b0e9457f831521fa3fda18ac06315f213dc2bb831505ea00bc1d28aff052207dc08985730afa2c040448b150aa206f457b817b0ae22c2c0338aa3004619942b386f3161e1cc45868d1715f515f67438d510c523b4218ac3a515fe15dc14881bd15ee05ec2b88b0b00c62be40898aa301f600bc80d86790de615f469f80890116003c5808b0d080a15440fb85a3062a176a2bec571161643f42be89c91606186458a4577874a2bfc2b88b0b004600a402585b90aee035c87d90fd161e2c0c32d8285162a272430cc553040a2c4a2bbcb070aee15c458580fb037a2bdc2dc901b0cf21bcc33983a515fe05ec0318af90226019c551802f1a7e43540078b01080a0a2c2a88e6703ed15de2dc8571161603ec0de8af7203619e437983a515fe05ec55182010aee2c0c1fe90fd001e34fa2dcc3a515fe06f457b817b0ae22c2c55182f5171a2c0c58290fd040e07ec2bb8a8715fa00f403e864d140235bc37985511e6915de10482071626106454343a595f616e458185711616187458a855b0c3206f457b804b074a15dc4e482f505ee37b45834619837a2bdc07d8283050e2c0458382f70c32406a1d2c61d162a16e458181bd15ee03ec19783a5050e2c1c17b8d710d9a) (ReplayFast.packedGroup 6 0x50c31e8744875b14c4204857e865f3104619833117a90c1e1ab8e6c860b0d5c0e38a2885ef144c7d142a180620084094401180222d3c599824716950a36480811d13210a2e5d78b8f02822b3a119ca4f0b5e299a0f3c17f20dd07966c38e6683c714bc294859a83c30214138824919ed077e1f583f309763eb20e9c23b0b5506f659283e902af00d429b824102ab10f42d5415183a6049c17840bb814a03ac66340b58bfe01f62338ca908d901e60bf8e1b00463492031c1cb1989012e23b817d0e3500de14a8eb48047042c0b040159086214c1b3836910a9001e23b80dd089a13540aa868b1a1a1a9432a842b000e026a008c011185a092c6094011849e0924608400f86a60c92006c7bb148e2922001c5c9092616aa000cafb0002000c0798b0304ea2c1c1388b0104ee2c541398aff016a429c543800d21c6190a006c00301e62c0c0068b0b000209cc57f86eb21c100360008275160e09c45808277162a09cc57f90cf190d00060018001001a2c2c57d81e31d410036001847520e1002e16090328003000457d8b05074e0662000c00302ae000c06b90a7150e019400a8af7160e05e40008d290d4219cc0058aff05ee0c5c0088e1e8017012c00a8af7160e05e48538a8700ca000c06b80010e36190c0058b09001a00dc01e8afd034e000c05f80bb0172429c543802303ee154401a8fbb07a62c340ff8b0b0e722c4a006c01515ee2c1c0bc90a7150e019400180d700021c6c321800b16122bec5828ea103f601e457e4001960e005457b80030176008c044808b001a2c04586800115fa06a48128b090016190c685831721822bfa005c003214e2a1c03f90708003002c00a8af7160e000457f82f70eda1a8c6558e1e8003000c0258afb1d42429c54380891602003c00080d718ea154458282091626108403e86430c961ba437c86b90e1a290c1508597162a16f473287cc80972c1c001804b15fe018c0a88b0920e2008c0448b01035e022c58680030176409457e800b00020bd400a8af7214e126c5c680f900f2190c3378e1e80f3429c543800301ae030403e86eb00f10546001815102af15ec5814151800641c414b800301ae429c24d80f902a2192c35c82a1072e06620a8d0a700fe2a1a031c01515ee05e400180d7214e2a1c032871b0c861d24031807f1611018e00a8af702f2429c54380650006035c38d8643018202ec05c802309362e3407c8b0505fe0c240318afd007a1bac6b780799616108433a4063834e3a3a025c003002a2bdc0ed8b0701ae008c02585f50e660c8c57c802d858e057a00ac0030af64364581806315fe09cc03c86430dd2342c0168151060e078400a840082a301e432186e9005a2c0c0318aff04e6429c0018d0b00462c3c07c847507fa00540ef82f50d6900b603c864300c62bfc8538a87082e2c3c18384c3005a2c4203cc023009604fc581806315fe0bd44e78273214e2a1c001848115f63a8486b80b10c6a001c6ff86a680c7008c0258f4b027d00b624086e90006429c5438403082e41c2002c5510805000e0018005161600b40de400380f22c3c0ab8005161601cc031800315fe09cc8538a8721fa008c025815116020794584803f083a01fc6b78643011600346858b0d03be123c17a8e95075a2c1a0f2c00516160f4c0a88b01012201e45878005161601cc031804b03ca103474a80d5160e0a3c87641e580c6000c57f827321fa429c5438065000a2c2c2478b0d092a2c4475f86b305420e5c77d8afa82a301e45878157000a2c2c031800315fe09cc8538a8721fa01940258089034a3c447628d290aa21ac4387864700fe2c241e98efd081a2c5406980b7046616ec1cb83631b6e2c1a03fc03f083a436a03cc0051616122403990a7150e018c0018aff21fa012c146828b1d2a2c0403f855119262c2401f81510dfa191c350807903ca33ea0a8c0051616122403f8551081a0f240f38b0d02ae10b42238dc080ff079c5868005161612240258073051a0a2c74a8b0100062bfc0d2815700c609cc0118d230d3e34ac37d8233065e12ac223842f09a6054403f428d83ce2c340458005161612240ab807300c6000c57f827321fa012c1828f11051a2f8a182c06300062bfc13990fd03ce2c3404590a7150e01940ab86650d4a001458584890aa210341e48304851b055c031800315fe09cc87e8023009611fc3a0428b960e05f45888db115f5079e0028b0b1cea154400180051616018c1458b0702ae2bfc13990fd03ce440a145c005161612240ab807300c6000c57f90fd00963a545808e750aa23c1c26381bd897e2bdc0bd8b1082af11c40de8b1108ee4342016d0d9000b0a2c0ab8005005a20420f2c2f50046012c09790e6800b001458790a7150e018c87e800315fe09cc183828d162a18bc2098b0903ca2c341d2c4871e050c1e2ad828d16290a2e2408b11037b369457d415780c6000c57f827321fa06f458a848302ad06f6002828d161d00161fb806300062bfc13990a7150e43f402590c9000a105c23a8b150c5e15440de8b0101220a3c06a806f15ee0c1c1d2828a860f05e41da8b06837b000c57f90a7150e018c139847521fa105c317855121922c541fb8005037a2c1c14a8307076a2bdc6f9808f13a90ed60bd84ce860f000c57f808908ea429c543841700c609cc87e828b80ca197a0dec00315fe))) (q (q (ReplayFast.packedGroup 6 0x12f438480730a0601cc300860306a2068408b84bd07aa0fd400c8be90da606c43f8814504ce09cc2688b73040641fa139c5070a1621da0a2c6030342045c25e80730c020d541a8835703560f541fa805300321b4c0cc81b10b16134c116825904e613dc283850b09ca08d40a284eb01f2126c13e85fd0e8a1c6428b896d1426279c6688a5284fb25cc08e88ea84e706c43f8858b09d213440a48737056609cc146887a84e717f439e86cb067227bc4a588c510ae177c7f841a18c02180c1a8835506ae06ac0d887f10b16057c13985fd03421cf42fa86bd0d9609f425f872709d22dcc39b81490a5e15a415985a705b208b419c894a84fb162c300860306aa0d441ab81ab0362057c2fe87450e321cf435e8273034206643f88e690a0e142c34d84bd0af20a8479587d31ea2013c02a827d10ee099a13ec50b0a0e13dc0d583570c0608d412c85a309d62efc07c82b309360b6413e47d38c063b3c0f18fc68d37180c1a880730d361c2682285ba8d371804301835506a20d5c0d5807309721fc42c581b102be09cc0d08e690a16141c27b85fd0e8a1c640cc84d30da60f5427283f517d2006402981451e36082410d8267046a16842d184eb1d762efc07c8a5b0566126c674827d8a2e25b2139ca1b12ae38344e941a1834225d449e894b06c6393a0d0c1a113de35a44cc41a1856e383467485e31371057e4b989ed14323a14530407386aa06ac1ab885907da1804301835103620fac1f98ecf09a612e40cc807309ee142c26085290bb60acc85c814502be200447689751f8e04741968b7482bf057c3ff897311d628647e38f5f136d057e2ef870902be255c7f888d482bf0d8c1b387d31fa10516432887d028a208443d40738c060d443f880730baa3d22039c60309d21c9c1a887f110b20fb41f583f302be13442ed811300e5057e30184e906aa066442c84b906a21fc430083ed03620fcc1ab81ab1d9e175c2f885f5004a0cb40af802f034203040cf8f1b10ca212443e8e6510f506861f6884318d60d541ab832d0a8e0d441aa838d0332214c12c825f17ce2e845f58bdd17b22c8c13981a10d3609f20afc3eb07e60d4401a815f145e0344418485986ae180c25e88850baa130442c48858c0612f429483571912416243bc2a3055613aa0d5c1ab20321804301835106ae06ac0d88ecf06aa21dc25e8fd30fe20fcc2a18199110a23ee0128fc6910b111c1c6832d17d6005478d804d191a2c8c22b8bf290ef180c1ab81ab088e3b3c1aa84b91e560a840cc8885065a129c43b48858a5232247e3487797da114c5f94859991237d40944853a02e325c133804d0441210e63a81f70526405a418c5430a8e08e40da901705261722410c3630e11203e284880f0bda188c76081892171204628485ed16e61fc62618e1d09d11db63f8898c8ecf246c4d241ab86ae0d441aa86030c0216bc0d58989036223f45228891023a27fc36a8a711e26356a0d8c5091af640ec2f68e1d1dbd06ae2d781ab0bbe1d9c0d884f709d205243b6894f0fe31adc4ad476d8b5e337439e87450d961c643b687bb1ab6277a3ddc36320051db62d78d5b14191d9e4fa88f112fe3fcc44241ab91f6223c0d5811d131506c62d7870919ba1d1438c81b11eba0d8c50641b18b5e277c7ae89f4835727f451189ab1e4a262a039c5d900e60fd47dd81ab0362152c36285a68eb33ab447c47578a223a8a2ddc5bb09d90c5e089816484fb09f418b4415882a2b8a21cc4391c691d4e1a887568e9311e4811468982ea1a223a0c4490c650a0e07b82828b2b11d48834313862616521d6c5f1075905461ab81508e7313d47c64735865238fa399c52f20d506b60d690468e630364828472f80724192396c2871a091cae2f8903080e301c480f472789e2139a392c0851635059e0c381668e3703ac844471389223f321bfc37f0fe11c4600e8bde8dff0f4c25e448989121bfa065c0cb15611c3e2d285ab092e2a72386c34d1ee9066e0cd82288df7039c71946f9891e39d41ff856d1f351bc602d8cda820705cc08146eb8492416a369c05907aa118c1fa46cd81b63532363cf2718951ade7db86b19aae3372353c3290c3b18a430e41f583ea06d2352c1f31d351a8e1aa82a91ddd1a7e535814f12051a6e35086b70d391a2e78e843d02c51a0e2df8e248cf316ac2d2828f0b9115ce06080bf0ae6172233bc241036919d614881f68ccb06241c9465f829e0d746768e49209d187630e86228cb70ddc30e8f688cab2a242d3833386b60cca325c629069a41d231ac5091cb1051642c900710ad01960338065028918be21e9073097902ee29481550aba2c9402b825d0175187631483c1077e3acc31046198ea61b2c3858cf08b7b01cc63945bb82be05940c584e68b7302fc6f345979afa188a2cac18d05220e2a2c1c35d06d228422bfc487088902c605884751e3d15ee1a8823b21423b9a2bcc76709d915de72a81d50a9915d6595844f180115c602a8ac08adf039c2b3c055014d135e08e81431f0a19fa267c1d503bf180c0ef8e7305e112ee27d8e7e891716cc2d7892488ff146438984d688e33d9452744318b5609ac2498ef6801b003421885930b2229ea218cf9314f910be0198243051e1a5a215c23b06a209aa205c329063910061ab8fac87cb0fbc054432586a6409c02d8324866708b419943b58bfa) (ReplayFast.packedGroup 6 0x141c1ad83510c02165c0048d5d05b617742ef86c10e32146427b86231409002628382750a761a542fd85cd05b21b04349871902d605bc71e85190a3e05d423b84570d9a002401346958e7a1d1434786bd0e3205bc834868d8a3e115c01345978a0e09d41a882450bfa339c39e87450d1e1c640b5816f0a32147c0ba804301b611dc22b87d90e95157e4cb89e489d713ac039835706aa04dc1a886010abe20d441d883d106e053c0b586950d261c7436d8fb7073621041ad85ed1efd157e2cb8357130213ac09b844b06ae01cc4bc444b829e33b4348868d0d2a1cfc33e8cd31a761c742fd85fd00ca051c28c851f0b96173421080e109fa13e426e83350672022c2258cb28357059401881aa89d70d5c458425f8b9e157a09bc07306ae04dc3e984eb022e0d441aa86030eee097c4a0893b127e250c49c876b0b26251c2f6876284bf180c1a8835700e6045c09b87b1097a097c1f487f1035717d418b81631b0e03440c58fa3031206ac20647f187ca12f41f4878519061a6c3b6cc83006a14dc5df425f8bea180c1aa835106ae01cc08b84eb0fa604dc3bb84bd1e32097c1fa801d00b205943b687f112d625bc4b685930ed61d8c4ba47f1833216bc4bb897f093e371458b84511792322c5e3476d86ae25942d7896284bf0d541ab87d3026e01cc301811706a213ac3bb8f190c060d541a8835700e6045c27587d3026e1ddc12f88af0b5e22b212fc1170c0612f41ea83d70b56097c1a88073006205941e985f51a220d541ab84eb0fa604dc3bb81990fe21db42fa811720ba0bf41808b7709a20d8c27b898512d2164c40b47f187aa0f5c2d5825f0b4a0d4401881650b7e166c0068bcb16551dde3d884bd1fa639ac1f987f10ef21dda3f8c199128224ec49f893d065a22a424f814f17822fcc25681628eef320c5df8e8d1caa1b640b180d1031610347d1413786aa04dc1ab87768f0f0d8c38447618e2a1b5c3b0839a8eff149c2a643338c0216fc779833320fd1d6603187588ed713ec41047638bfa1d1438c86011dc61d8680985188ebf1c647bf46b78b261644478806311e512c615b86910d1a33346698d3b1aa6136419c84b303463bc224ec6d70db61a3c385871902da136c28d847381ba11ca17fd009073504de3e982450fe204dc17f849d09621d6477144b189621d642fe44b186c20d7c39e87450e8e1b2c31e87190dba2a7c032851f0a3212c41cf449d85fe1fc409b87d3048a12742f085fb1ac61cf43a386cb0dba2a7c1cd835f06c217842fd87450c7a019438c851f0a3212c6071847719ed12763bf84eb022e180c25e8fd307e6018c45e87870bea1ffa17fc82b026f1fc41aa81990fa613ac08b807306a21804122811d0d6e12743b0875f109622442fa81370b2212c48098ee2826f21fc0a7884b111614bc7d58bbf02ca2f0417e830105fe2f0c5cf8bbb06be0d8409b475f822e13ac3e987f1023a0914039849d0ec21d7c30186011002018c08b876b0ec62132400c6b7022e164467784b11dc61d1427b835b0e32356c73588491e0221f23b0c75f0c061d8443788470ec73f4c25e85f507e61ffa24ec871056e164c2fe8d771dc61cf43a2874703720d7c1b0868f0d961c6436e8e3d0a3e0e7c24e84a11a6a33dc720814f0ec51fc63f888868fff320c6e147f1823a23d23e9c3510b2e217408e88cc8b2f0d441ab895089d70d541a883570fa61fc417a860109d6232463e87451d4a399438c835b0b2e2342275c35506a20d5c3e987f105ea1804400894d18fa3a94732874506b61ffc275480186aa0d441ab87d30fe20bd4300811d10b631f4752874506b600543ffc7190b2f41b42f6851909ee165a3f8c8c31292047442a47d386aa0d5c748877791b2257408e886884f309e40d282308e6f124c22247098736355c66b46d98bb21a6e09d81148a7f27ac2d789fa8a2f09cc6cb41bf837e072401a427384e623741b488b888e7115c239874a8a07053c08e85028a0f0e6c36b86d90d7a1cfc7294503a01a1b52275cfc312a90ffe4a48d4b12710a36146889687f338a404e433786ba413a13eceb7132109ce1b1835d1181099e5be8fff174d06ae1ff832282bf180c30081b0828b0d9c4cf4073828a10d430183510c02057c03985092076203c70e8bf91cd101ce0af81450c060d4421c8ecf03560f94039875f1f8e396429784f7110e21c444b84b1112501ce0af81ab028a180c1a8807306ae0d5421e90071cb216ec0a484f71f5614bc0cc81e3001a099c2fe87450e32146450f89f714f2177c1fc85b50b5208b419b4267851a2df212cca2113f61adc53f41ab828a180c1a8843d0af1057e1ab8355065a0d441aa860104b2051430181ab20e613b40548e1d0332099c78d815e84cf0204646877684b3142481d85ed0c4606242cb41ab887a05120afc38d002a2faa0a2c601028a01cc0d5835706a20d5430181b10332096425e811702be099c1398a3312ea164c600853f19cd09ce0cc8cdd0e7a1af413986d50d6e255a139c94b13ba0b6c2c9853f1801099e50a89e90d6e296212cc35500e6180c1a8827303560d5c300814503623b3c36983d507ea00647a8805304b2099c15182ab0882035428584e90292285c52f8971213227aa12cc35706aa0964115832d044a17d417f85a30bb509ce2bc85bb0343411425e414580e60d4430181a1022e)) (q (ReplayFast.packedGroup 6 0x4c607f8087002e1a146ef81308133338417682c500320264098cc3f0243063409f409985da0b141798ce1171e349400c8e1d17a61e4402b8b5702d21a246178eaf019e04fa00cc09900320bfc1794019803230dc04c8bf3175e34941ab835304c63bac31c8c151cc60074567828b1c2e2f4c0908e99187d04866b286430d52037c14c8c23155630bc0d18247045d006604c808d17e62ebc6928b8f04c2305417982ef1cc618041ab83531dd6175c2ec82c30c72006402c8fbf0516311c2a68c2f1d2e30fc09087670a7a0eec62b8205184504863108eb30c4502665f98d25171e2d5c04c8c1505e60bbc731835706a60b141618e1717a605a40908c371f7e30bc125889d113e22841ae8e97187d04865c78b5717e6349404c82ef058a385c5e981690bae0bcc1a983571cc630545d782d3049e04c444e889f114204841ae8183187d02660e38b8f17e62ebc6928099186e3ac40fc8c2f184609c414383bb187d0a1e0c183ab050e1cb41c582bf0bde0c7a138c20f051502665f98d2501323abc0bcc0bf019e065a04ccb57171e2fcc69282d3185e02640b48bd31c2e05fc08982ed06a6048415d8c2f04922e3c02080db0ca6027422382d317e602640b48bd31a4a385c08982ed0c0605fc0b18031003a2ebc033833318960cd40bc827102f631542728c511c46311c2a283f482f30bb41a98baf1a4a176c7d58178866b120423d8c5509ca31420bccc2f00ce0cd461f817910c24354241848118b2185c62a4335a12e0e2a199c113006200741908c511c26388c7dc8495188e1aac705856d07ea15147cd43219cea14bc43542bb8c8e0aec1908ace857705fc6a141219a860a2a04cc24901b62e3c0208baf01fa0264329866b02424254145405780ae0aec05242ff80ae0aec0e380a48577039c5f9413181fa036c02081210cce19ac3378653013209246178aab20a6308c0988c3e857304fc0c08bf284e302241388d28835703dc257414d811202145a241378476405a08fc5d70bb2160208cc46b020e119a03bc07714ae16cc49740778b622482039c5b10b5e247a021c1cb0ab900f629b81b480130024480800900e6112c1a8803d13f2136408e8888807b17740048073089600f40218077056e04742818f8706ba26f203bc077029e220a03bc33310a1010e01e85dd001201cc225813706a20d543018601048a17d40cc81ab0086220c3b788950ee621cc0a78ff5022e047c08c84bd05fe42641ad836106be226c311833509ee130c5e284b1093a2e7c1fd816d073e036c37640438c02047428186d51d0a1af43b08a6c807b01cc1a8800913e617742258601048a217c03b85d1056a0ae415d89a10bea047434a82db008600f436d4043823a1a5416d87df0fc20e6c1cf835b04ea1a4c38a87170d1e19f40b5816f0286053406d80430e9a34fc280867108fe10a431846938a3239c427b8623140d00f631e86930e3200f234ac6c10d7a1c643b08e71140d01de08e87df05b23e1c36086bd0c7a1a4c38c86d702d605bc1cf814d01b609d44f18d5b0a32051c27c80770e9519060d586d88bbb00241aa8a2a89b72564455814f129105960b281631b0e00c4068840d09a1112e0048357132104de004807306ae18042f8844b130625ec09b84f709f63b744ca413786ae00241a8844b12a604dc039897b029e0d544af84db0c8113ae0c5816289b7254c4af85f10c020d6c1b18edb1329112e1aa8009145601cc1a8800909b627cc4fc844b09d6281c2ee86c10e3239c2275c00906a2136c4fc844b0c0213ac2eec2d90566172e2978f5289d717c435e876089b700240398a69026e112c7fa44d99fea2992225c137023a002444b433386ba1b2419b413792020026199844b09d6002409b87750b22164c26c8355144d13661aa806314410cd62f683d30eae1032199c4eb00120adc09b80730c021b5435d8cd31a76136c34a83331c1a33a42e585dd0bc2298c0a783351c82136426e835b045a13dc21386231baa29d2199c44b0b221804039813709d6002426d86950daa1b0c3a386bb1a76334c15b877119ba172c2ee8a63029e0cd426c835b09ee188c1998a748d2b1b5435e86d70d861d1c36087190d2633740b5839b0ee214641ad85dd09ee188c34f44db89d604dc00486d50d861d1c22584db0d6e17f226dc4eb026e002436a86c30e8e1af4225860119ba1dc42fe8cef0bba1d643b088fe889713ac004813700e6180426d844b0fa21a5436a86bd0dae22ec1cd85f50daa1b0438c835b06c63dfc47246958daa1af436b86c10e321a4c300839b1f6e33b41ad89ad146e17d47bf444b80e60d5426d8009026e234c504844b10c5136e1aa8a0b001201cc26d869511bd136e26d807314c5136e275813700121b5435d8d3b056e0cd41ad87bb1c82334c34e8601045a28f42f6862309ee136c2138dce8d3b28e41aa8a1f09d6002409b86d50d861d1c6a78a7309d604dc00486d50d7634ec03988f506661a560a78a6286670adc80587bb137e0ccc53c43f982de09d41db8d1b0d3900261a8800913ed00f60a3814302d605bc28f80e1007a1d3422b83f880130d541a889d900e60d4427581370c020024463850706b61a543cf82d90bba177c360875f11a11a562e682b50bf622dc3a285f50e32146473884f70c462342004c4eb026e00242cbc39f1ac61b5c2e68f168013) (ReplayFast.packedGroup 6 0x160c47c892d1a4a045c5108d630bf61cf41298eb881bf160447c85c114f61784163898901be0ca4510888d023a358c2fd85071aba094439e835b125a1a3c79e8f0481bf23e44c485810b1e037c1a68f310c2e052453f888d023a301466e40df8b0223e42e0898914f61784510888d033204746b185fb16ea141c6ae8745097209d4128863d17da037c0a345dd84ea012a2e0c5dd13120c9c2e045dd83e60b1c2ee83291442223408e85970a0e0d6c841812b028619ec340868f0d7a1c740b790690d1a0b6a2eecf2906b60dc41c18a2114fe1ac41cd45c1994e0734182834f058e163c2c585f303e60c7c388849d0eca38047eb45818b1600342f9852f03e616042da8fd70bba27ec53f89db06b60d8c51084c70d49160e192800f024a12c47da45758e662aac83d437586a23ef21b9c5e70f220d341b9858f001a15d431882a906e90e3e16085ca816b10ec05a43738c6226bc1af86670b061cf435e87910bce15d41b987b112cd0dce11d8e8b069a0b04547846106b60dcc350838f086e3b321bac23b025a403c29785ab1d1607242e0843b06ea1b6a3d8c2b505ae1e7e0db90288f23283c3338e65135d18661b48fef09f6053c30c474f830632e40cb45e78bce2922343c36918fe34ec66c84f7209e052480a45e78bce1a1c33389af0e9e09f447185df200a21c23a7c9e1135e0af433385df0bce25944708ff110dd179e4f089af0d0e162c00686671d22179c5074687935e27841af8a4b06d2335c3a7873d0e7613dc3658c7f1a9628ec0a48fef202a28d233ec2a9207e33d2335c32b0349179e19585e706d20af42fd89db0e7616d435f82f903b6047c73d86308ccf0d7c52545838bf2335c2f189b08adb003462044f989f2268c27c858313a1157e2e08ef9091e389227cc55f06ba265c4d8435f94820d7c312835509f113f62f583fa89f30d7c3148de10ae90d7e5078a4106be0664524862506a2129411d800d0b363d845fb89af0d0e0cb21afca0f14822784333866b149217f43a287470e321b742b6867d0c6a1fcc3f78a3b146a1464771839f0a3e13f427c835f1a0d1dde08a83e500690a8e15182ab01a91dd62f585bf0c4d1dce28880d4889f113c3b8c771089a11245a94771988a11545aa444f96ae31442278c46886710cc0d5476fa0860fd2333c9e11492199c4d747178b36192e1138dd90445056e62984e680f30ddc19580790c963dbc0ad82af032d0bfe1578716813305841678f6c80f30ddc411809905820cac3258f6f1cf60a9c03c40ab81d202aa012c02505fd0fee01283fa86630094198476d804a1db2378c0250de106fe01281be8e1b0094386470f804a1c3a30ec0250c39133e01284ce880300942004577804a15da3b2c0250ec91dae0128f8e83bf00940ef4763804a34623b0c0251d1d1d660129024806f009401b4757804a42f23a6c02521491d2e0128fa48e7f0094851472d804a395238bc0251b291c0e01290608dd7009482441ed804a07b236dc0251ef50a9601282a4870300941c046d9804a3aca366c0251f750dd601283748d9300947d946bb804a3eb235bc02519051aae0128f8a8d5300947b846a7804a2dba350c0251d511a7e0128e388d3b00946cc4695804a327a349c0251b35035601280d4806b009401a46898a6a3b02343cea506b63fec31246858962391a33ec5af146119ae2c585dd0019199e7488a0e8cb70cdc31fc149200d185e2f786168c632904312c5b11239185e012837d0d4d17760f987328b73205464a86828aeb28c42b6c5af1481148e2ec82c715a2169a28bc23b1eb2074a280c3f31dca12f20dec025037a0fbc59244d989b20d0480344d9887a05542d4852f1b91055e01283f5200e05740ab44cd8bb612c60128dac895f073c72244a58b7e403a24ec0251f2109fe2df8ed082a709fc0a943cb87960f8a097c12f02fa18fa04cc2c10131120e27884bc88ff134c222444b99ee16cc38140af815e01ea214c5231f01105629785bf1bc50fee1a683771ee6196a1ddc92d0b6629521d5c1f90422373219fc33f15e24004637438b83fe424a1b0c5a50b560a3c82b433f90161054573433593c2127c4f5433393d216cc48943319ece34c20d3c52d034e152a189cb2902d22dea17fc08f190102de23c80b6857700241364299871638641ca4287810a022c58f427b8186363c1c842738aea301a138c4790949098e0e984931c8d092e29b82390b4d091e5c58ac8845f0d4411d8268834b0d5c3c8418d8b2a38c470a417583120cfc85c40df81be359c713415381b22aa2098c51704e6234204cc377069a0d0a037c17b174d01b6036804f20f1015e23c8d0680332e3c692801900de0d5c1a9809905ea398c02b8b571c3a2f4c0b48bf31c3a2f4c0c08ca10b7206545678eaf01ae03cc6178c370d121bac61f865306261a8467d8c22813301bc1a983570c02349400c8b8f01320444177805716ae04c40c684c31b0104c670e8bd302d203fc61f8175026234340a98c2f0d120cc413d8c3703f21a1c61141539c3a2f4c0438eb115563abc1478c37184609bc62c80db00d2198424284c318a904c670e8bd3187e05d46ef8153185e09cc757828f0c4a1334310409985720062037cb8f1a4a006470e8bd300de338417982ed1d960b1404c8c3704c23ac40fc8b57185e308c0208169034a01a409883c91f15))))) (q (q (q (ReplayFast.packedGroup 6 0xe5203cc2471759003e0cd82bf064a003c03c84f504c32efc09281f18f0a12c20f6c59b0ffd066e0f6807906560d4c3cb887f098a02a409283ad03361bc41738e0083370cac65b852b0586166c0cd82a70cd507b603c832b06a61e5c43f80a9024a07b40f881cf03821aac2cd819b054e0abc13083db1ae6326409f876309a217541ef43db887611a20f8c35306561e5c43f8ca7196e14ac2ec82c30d42179c2cd83df033610cc08241ed80f20cac3cb835310fe07c4298843b07bd01e603c81ed057e17d47008325001e409c0e08121024a3bfa0f6c07906a61f4c090859b00f2003c1a987d3060a129c3bf863082430afc2e5407983da13b473a81210f2e0cac1a9874f03820734449840707b6214403c8c970b492146090879709da0d4c195874f0382073444983d3039e084425388aa8e9f07b42768121054e1e5c1958353196e19ac2ec85bd0a9a166a276c1ed02420a9c253832b06a613b433581cf0e9e0bb43bf884b86e629223bfc4b902091d3e1958121054e07b4276866b039e129c16088b88cd732dc11382c303ed13b63cb88830b3507b63cb832b06a607b41d6c40903e314c47a982c50586212a0f6c79702420cac1a985311ea60b14161884b004207c40fc821103d907c61a9832b071e129c17984b90efe22f2090c4a706560d4c45d82f31a4a2acc0e085e703e2048442841f1995e0f1c1de8629111104861a982f3039a1e5c17686c908120b142ec85d7038219ac692874f03fe2aac0f883ad020a1d6427681210c3a375a090c81d024213423a7c35305da0b142ec85d71a4a0bcc42a874f0eb20d823a7c4bd0bfe0f141e385bf0e9d22ee19588d305860b9c11088dd0cea22ec0fb48dd91a60b0419582e7024e08ac3cb86c9094e166420485e709721b1a469c125024e1e5c195835305d632143b581c110a3166c0cd45bd90a216f2468c4b910b7216c17848c9910e302a463ca9915e22a34553878115da001e07f800691873c8c6054229918608a4209841d18c5230e6308ad7082e317a460c40d020922de45b8aa0899f3bd433c41df83be133a45bcbb7083a2ed2114cad9081e2b6a0cdc229033619d445d4887916e221a44ec89d157513be6c784ee917b1b1c2f348bb82f20ef245cc7ff0bcd224e3648892916f127c43c48ab8e5a179a454c4f508d9228645085550aae313a450cc1f0aa630a2445c88b157e154c562489f911236ec2d3489d983e105c611489b8006169a147c28f048522562d385a9012612c222ec45d1fb1222e2aa8ae8910b22145f94039807600e4000433f845219d41df4105820a0cfa396c72d1116108420d8aca91172b4c20e8c488fff1ffc44a46c78d8e222c79b8ace90ff12e41f4887e91070d4c55981cf11063c3a44acad318ae105c62645318bb214c4299889384fa0bb2448c49f14b9222e790840f159522260698d38910b10745f648838a8e200465b479b995e368a396cc57159e107c62347218e5a23ea35dc7210bf115de47c814f14cd133e7e984bd07e61aea183c35d1c9d0756267879b03aa15dc1838fd307e61b2243fc6a105d921f61f586c890f7018c0e5863690ef09d467c47738a261dca439d0b708262b4a37ccc7504410a1614281f68c6f09941368c75207d14ae72f90b10a5639aa2bbc357100e15dc2a685d902a109c607182708a2f0d4428b443989e610e2143c087050d10c61ec86f883c310c42d3406980d218da06dc0db03c1015e13b80568e9b02343a640b1882e02c2317c5e3200905de279862e800f05dc00341bd96d606f239fd0b30e7d133e3cd84ce8aef1e6c2bb46db9ee61b6a405c599101521be6248c4d081e315a431c0a1186921562f885d910aa1b2242fc62b1bc1216e170884c90b3020413647658bd61d9242bc1511f051d963b285da84f7031413d485588121622429c125093921460e6805d05e5213639c86a0909709f435582f28d430b0c13e83e50d910e161c383850d410e065448511070121263008264908f29fc2c68a828897178c2254841809a3aaa41eca6f0b1a29ca41dc0df138616344e34837856a267a0c9c38d0332064a41ac5e30bc22702418c911134d136e26d83fe905705d40c48e7905d9208e0c884d08e971d2c132482181ce09a2407c14f067102660c580989017149c7f1480187d60b0c13e47a799360ef2082c7a7020a2b7c20d8ae48fff2b34567841918951fce0758f1c89db13c427384ed0bb6142c85c460d8bbe18323f8c1fd04260c7a2a2c5450bb50c0e80b8dcf0b8a1112112c22b060608923f7c50909e22dca3f0c50909cd1f7e2c58dea8fb316cc4b845498a9214b23e9c1cf1451037e06f87618bea163c2c585291c8a37ac3dd8c6b1eaa1d643b082c706c114b60e881c3006914ae295852d04f91f4605f8de487430e846df47bb8a523eaa3d8c1910a2915261e985488e973c7413446b1926216cc52c444b8bf61d1c36e87450e32146428f8d63073611dc071817d04ea112a333c535177d15e627885788c4b02f406085148b070154136426b801209aa13ec1270b05037e06f85930cce238c2ef88710d6209f418286248e3b2ee424c8a908e2316c449946b1823a14ec6ae468d858e0dc46d48f308d0316c445345c18b6224da2c1c12500691606297874a81bf037c537450786e20ca479440df91f216042c785c114f6178406f8327060a) (q (ReplayFast.packedGroup 6 0x6dc1f0859b0bfa1cf438f85db0a4215042bb8bd502ce0d22130c24709ea051415f812704c10d2618e838902c50d0e5b584cc83f7126433c4145801e05140fd425993f616c448a41fb868604bc0fd8258868704bc0fd89fa85f340ec284815f05d220ac3ba42df85c2049409382de85db05d43ba42e989e2204216fc4b11d8108a60078327028a08a409782b193f6096674889c28453003c1938145025e07ee2d889151d2224320a2c14504520b041a7835b1a4a0d0c12080b5848e0d3c6c78127016a09f20a2c2c1069e08a41ad8345156a003c0cc801103f60964158800b042608540a281fd04ce16342c9883b107a207c40d844a85630b041a7835b068a052408b86810b6205ac4868e4d0d210966160834f068a2ad400781990292004444689c314de23e463e873d0e8a1a3c38c816b0a32045c27b800b0eea084c10a800d04cd08a60fd82290b623a9448642299d4a270a0fdc00f025d051610a81fb0e6504be12c8918816f122c52640238692054401140118022003c85a8229016e2a0451589cb150a280c2f28fb70eaa1b5c2da86cb1e1a405a05bc00f045200440e78e450b1602dc5028a2d060e273205bc00f015a004485a8f79039e39142c58229071a1cac294811f04360f8405b81450e1102de2fc873b0d7e31fc3a186f7141e289c4d489d90fce21a43f48b6d06d2336415e812f05f2156c21180b718750a1621a843d0cf108a600881cf0016003c1a78529058208a4395805d0ef204941f5803484b316c4510414586c60512114c677048207a40c9c343072605461a181890691047e73a8db30b4901861ab826c802302b4007801100c20864109800d0b36066412c838d023e0d5c0c9411f810218ac136839480c302b4008800d0b36003c030838d0bce047c11484a70a620a14263815084530e340cc800d0b3618ac27a8ff9032726745fd411f8b3618ac17082e9024e04946f084b9094e0414262886b1c0214dc77f4061801e18ac1a7801100c2002c0e3839480c30b041a78d8f0b3618ac0938125097201846f084b1094e21ac0828a4880c31e446f084b1094e21ac3bf4011815a08a400780ad00c2087c10c8213040e09642f3808105620bc42eb811f10be0a441c681930b8616ec136801110c10ac6403804f05c2067c05c876a84b318ac1a782c10016013c0cf80bd1cee042c05e8ffd02c1004682b80108327164c12c415198ce2b745c98bb30282221a030c0ad0452003c056838f0562054425385f10bce18ac2e582e105be3d1c2e5852f0906041418b8c95097e131c20487c306c2064c364870f013e0182158c00f10bd0546056800f02a213d46d5822985ba172a0a8c2b1048e02b410a8807001e08a46c782c102a21daa114c38d0bce14c425382ed045213e625a8daa84530e3411484830ad2325471242ed8be20b8442b856504510b963ac86ab05c714dc110429387e621f2001c5a1000607a40da40c3956a130c80a40ad81860d3c1ab80ad0526073c007899d0ad90a4e17185ca815b030c05686030f0a0a4c42682ee85270b9405680c30a56049c092859b0c9631d430181f1112a0a4c44d42e78c0640ac23742e581860b942e5422185da12c2056c0ad05de0b1416185d90bae030c1a78357048e39142cc855d10860b9c11180531f820882158c357048d02b627c80ad001e030c1a7875b0ad906be06980c111360ac40d782208adb0e342cd856c89f3030c1ab8cc5048d02b606182e506ae0d3c00784f910c221142e588310ec6164409381250c9602b463a8895002215cc6f747638b361d6e25c855c84f72abc13d8bec878f37bc1e38293044107de113864b03ee066a3a7c0d31d3d1cae0e7855c8df314d4217c42f054d1aae33c80d3044519d605f80c10b910a1656e8c67082e3192115c04d0df1089e1158285044d0bb604880c505d919ae3be875a8ccf16ac14785a485cf0b9c2ae41fd83fa20ca318c847150916ee0cc8bfa89df13bc44b454d90f216bc44645318ece16bc4da8a5f06d227aa277c593111913b62d789b4893b200472542e78d9a0d8213dc41317dd030e00782e71b1e09ec5b580c70186066428a8beb17ea1f143eb87d50fc907de05f81f6886703bc13642e785ce069400784b70c563fe205ac3e9016a37821edc885155d0bce01884f1088616ea173c00f05e607040e781cd11260b9c39c824685cf066417385cb001a166c5fb43c78562421a1ddc8010ab90bce00782f3096e36aa1cacde1048d0d4e2f685c51f110cae2ec82a70d910c96068867885db14d444a8ca50b910a9e21d85aa852329742d78a7c848f01cc1dd4243926a16c453e42238486226a0fec5b11119066e6c6819f009e0bca007c32b001e0d4c0cd9027064a0afc2fa81fd063e067c09d80b90cce12720cdc19b001e1e5c64281cf1566175c2ec82c300da0fac2a6419b8336003c1a981c7055221620cdc00f033607f4107805109de0d4c10b81c10446349417685d90d921cac3d38c9b19960f1c314889e8447003c0cd8217044617c485b84c51096003425c886e8447003c0cd805109de070417385db06a614d4449419b89de32dc007835305e6013c36482c30bae34cc653819b048e0f1c11183bd0c5219d41488b27072a10244114247801e0d4c6fd82f2833732dc007835305e6013c6998ca7041608742cd8855078e0ef431482951b3e) (ReplayFast.packedGroup 6 0x30f461f84171591000e001855d001209f427c40a78182029a149d09f00b210aa13ece450b32000c13e85291912427c174427d9c8a1664294855d023e000c64483eb0ef20c0c11c803504c217b47608009022213442898511054621ea130c00b0659000e7228599000508f609080770d0e297c2d989368007000c294855d07e61de41f586a91cbe071c2fe87450e32048403b823d1d22285a10cc5d70a520d84181844501a6415a100c43d1e5a19e433a848d023107b652785b3124d000e005820103da18ac294855d07e60fac3bc84b9096a3ebc302832d0432405c6e78675000603341e3423d8b6624ac6ad891c8453241c4538229121908ae03b85b3120e229c114c75d10650866120833b022a00d2100c55d00160d6427c81ed8a523b020e7ce4106720af44a241c78b163912065c17b019504860908914836b08e40f041af99f634b413c41a59cea3bf42d4419b88c205820afc04d0fe60412093c5c70b8a0352090c5b313d502d640b89f680ef24342d989b480e332c42708e1880db01c449a40618b6621e2008c37f1d5d002e005838f00160484008806100da057c00885091dae002c2f883ad01861342036c00f00ee045c03681ae80ef018405a81a503d9018600585f100c20b843fa4061802201dc76b8483024e071c1ab88d100c1049e005801100ee142481d806d02be073c17682f080ef01dc17081170022002c036800f024a049c100876480ef066c0e3835705e2004400580770f8621320cdc06d048602d685a800a80c3002c19380110bd616fc3e1907f00ee38940cd91010882110c03040778b7e16e40cd907e804717ac3fa400b816a0d3c00587d3060a07b2005c011016a0b041a78077036a071c00586350476008a05ac0b500220c140da40b5843206d417480b4844f3134624887310dd08660da8357043201da0dac06d036a073e0e78242836b06d40f6c06d048506d6295807682cf07b41af40ad820a0d7a03bc077036a02b4182824700ee06d4056830502cd07de0f581ef044502d60d281171cf60d5c0e3830500da003c0938201077602d20dac1f706ae01dc73d81c7034a06d409380b483ef091c0dac5290e561de40da41df8a6a0fd425e41d58b5616942e38eae816b0afc161859b03ed01de03b81c7016a01b4722829080ef01b403b84af016b01b405a835704361ef484d823903aa077c148420b8baa18442d241d580da0a440ea80b483bf08a439540b5841602d425c872a816b085405a82f10bae077c2cd420b80da01da0d7c901140606bc51541df816a14a411382150ef2077a100c7890fc61f3c3f5865f101106be4e5865f14d102d605a82dd03c6176a0c4c1630312062c31140b5864e17b400840718b662972036c0b5060a071c1ab80111da601b42df807105d606bc34b86a0835f02d41ab81c700e20c14008806d0bd616fc2528ed304021ccc2af85b91e160aac6c2850f0eea3b4441581ae840302d40388357060a0044036852f0b7e3b4c1008205075a378a100c0b5038e003c182806d198a3b4c008879106ae01c417581a50b7e1a0c29785eb04da423436980550d920f642c4820b0d8d01c605a8305002201b42df824b0a5e17ac7698357038e01c434b822b0e66080413680a308023e8401a422b80e202d4182801100da16fc7698357038e086c104826d014621542e54071816a0c14008806d0d0616fc83f85eb1da6071c0cd8733102a157c2dc83d900c301c4100806080e314bc2f58071044f0b842ed40718b7e41fc200809f00e2143c3ba8ed10afa06be2ff84e883371a0c29785bf0412378c2048c950c3e14242ff87750afa13a2036c0b506ae071c11582eb058617642eb81a503360c14769823d035e089c027806d065610ec1f4825b115108f605a8357038e08ac1828636845702d4182801106ae066c10cc1c71da60b7c42d419b816a0c140e38357043208ac15582eb058606bc0cd82268457086405a830506ae071c136822b2135088684f80550855086605a83050022086476982de835f06bc2cd4219801e02d41828ed3047a06640e3835705e212f42ff82c5001606bc00885e7001a166c253835304420a8c10c906d1a8a099c464423d801e02d40e3800b035e0c141ab82f10bce176408f82c5002200342cd822104320aac71984b51022129c0cc83171192099c18a8df101a22bcc77a88c3118d088605a830506ae071c1368841213506be05a872b06ae06bc1108ed30939088605a81c71c8a1cac769821b213608e411441af83aa02d605a90b5016a073c110852b02cf0afc0e783271cc61cac29485db0bde01743bc800f02ce0fac13e84cf0182067c0d7422987d609f2110c0b50a521cac3bc8011036b0a4c76041679cc6049409384b11452180c15f8ca7001e0bcc13e81eb036a08f40b38750839b248c35841c1896210bc01a41679c563f6c27441458b62228a05ac145057e02d42978bbe816b08a40b38d25194e070405a416782ce051411482610382073417782bf05ca04941108bbe85cb338430184bd05ca19047d542ef84c207040b3814504520afc0078247087a401c72c86671c3a175418f831d03de3f6a130c1450452398c092812702ce0b8c73782471cc6049c217827d03d61c5a0b3c145057e08a40b38d8f069e3494344885282cf05142f7822901be0afc123825909ea0be413082ef097a))) (q (q (ReplayFast.packedGroup 6 0x4c42c6858f016a05ac51385b11232052e1a8823b025a073415381ce8263049c2c985390bcd049e0b581310452052c0938d37036e02842f182210bf108a609382290296203408e80b510d20c1c42e4229824e02d446c83071199052e09385e3016a17e43a3813102d6052c45885b10f722574483823b01420a9c1ce81cf859e06fa0a5c0b5024e05ac45885e30bf21cf4365895d12a2196c15e8336824f2514098814b039d02861a8823b0856028c05082a7011a1aa436d8151070a049c21b85a8829702d42d888bf1352243425289c71a9e1cf43a386bd0dba052a0e7c131128a22fc4cf816b0c6a26ec281884e826302d40b58131039e08a41158d37036e04b42e0422b816a04c40e782290bc602d42fc85b10e8e1b740b58d37036e04b43f68918825b0d4411d812d08560a9c04680a30d521b6c3a782ea8453264c2f185f90e8e1b743f6895c839f273405a8131128a22fc4d48cd70e7a1d1c35e86dd047a052e0a582d905b60acc0db82be829704744274131816a073c12282290456178c2fc87470dba04c40a583070fda28120a5c5e30bf21cf439d86bf101a276451686cb0d7a1d7415a85e306d2419c6a58f7d05f609e40a5903d0d5904c605a85e30bf21d1c36e813107362362115c22b133e1e1c4e6422b816a26a2114c0b502d62ff42fc873d0d96251411482cd12a20cdc15e88b0845325841ff863f0455073e05a81cf0bf21d1c36e85b105ba24641838229122d0b76487890b1f6e2422166c65b12a10ac621582bf01461aa2115c4db12c1064e11d8192839f177c2f181ce816b02d42c9853906e502d6005822b02d613d465880b513260b3415889cc859b02d4115816b09ea32c44c989031f3205147f8889885631e7c69b427f86ee0b92115c201016a17042d8816b0c5213d476a8681028a24342f18ff1106508062d88906839f16c448741bd887a0bbc28b40b5801606f405a8cd70e7631fc39e86cb04520d540e78d37036e0aa40968265045a419c16f89f6839f22c44bc89810c323cbc7f782dd12a106f605a89bb137e13ec40b40b582d6335c39d8c7f0e7a1b2c2ef843d037a1c9c80384f70292183c305835b0b6a0dd42d4822d039e02d20dec16b037a14bc11541bd82d613cc66b873b18fe177c30382010a4214d429b90071cb213dc307835b047a335c39d868709e61cf435e85390b621c4412c89070bd20d340ae873f037a016466f423d8b622432115cf2d1cb216d47d3422999ae0886114873c82d714e40b541cd8476403c2e1819282d7002c19385af004606dc6aa89b4828b0adc41b40739b7a40d2011c023000601cc52a40b7859a0c52011c00b00460cac00180730456051405b823d048e066c13f89fa816f008c195800300e608ac0a280b714fe066c0398003044102de06f85b31252073466b87870e121cf43a2833306b61a3c35e870b0e320b1c158816b05b205bc0a485d108a2115c1a287fb0a36180c7e280b685630474417422b80e6000c123819b05610516039800311f1008e0118003144201ce0058073000608aa039c1450b5e0cac474800305c201cc29f827f8466140c2a6407380e608f611e850920760bb42e5422b8336091a0a2c5af028a01cc06f8cd70e8e1b74011822b12ae274c706811d10c9051603980df004609fc0cd8144857f390c671812c84ff335c3a386dd11aa3edc46240738016008c2d7831f142e26d44b882b500e614ec0cd863b06ba27aa038c4f706b61dd2011c003066a0c5c19a82bf0bd618a40058003048e1a0c154812d0b7e09fc038902f2096008a18bc735048d0afe19a82bf0e6a0c5a15fc003057e0c7641a800b0bf61cf435e831c857f0cb419a83170e6a000c2d7854d057e13b218fc32d0bfa1cf435e85af063d0cd619a8349000629fa1a4c31705520cd40058003064e04b4110433585c2177c19a80030b5e091c47482a9025a14fc7f9854c866b002c162432d80160cae0018327858a262218fc879136a1d7447442298d7a16c4114431d911a23e44c4875d13850c5e0018246862b14dc33b41e98a6607a2153c535054d0c1639c877685f317b43f742f1867a148a177c4d91cb10bae074874c85cb08ec3a98a9a85c316bc52f42218a9a177c29f8ff311f1066e11d909f0526088400e80210906098c2ec819b1cb9098e0e9826308890b7e4f884fb01690b761ad85b506e90b162d789708587412c77442c18a220a8a11ec4f105d214243f08f5b0b3a383a001c00300c714a43bc80630ab908ae7db89ea84330fcc1f5872083eb166483141e9859207d20d8c03508121342031c3f307d623ea030c7d9120d000e001806119ea018c351822d012a002c0e385290aba08ec71980c103d20f842fe873d0e761b2c38081b11f32133c33c8427043208ac52f89b520ce27aa115c459066a127c15b88711fe2238a10cc9bf13ee1a1c53c41e992e226044b385fd093e19a20d8c4b5196101867228599000601840ad81b10a52000c0ad855d07e60fac3bc800b038e17dc39e873b0d7a31fc278823d069a1aa433b80350e7e08ac784835b1cc2297a0d8c52918ea210c0f4889a82b713c431481b10a12056a030c55d07d60fcc10c8e450b32071c2fb873d0d7a002c1148061045601dc4b882bf8c5e23a210cc5290ef217b4760833104310af60a78978800715741f6800283c30d4411d81e084fb) (ReplayFast.packedGroup 6 0x12e42298c1c809f1e6c5ee400597ba039c0028c231ae6065a002cbdd01ce013c0028057157618e465e82a90331015e5ee80e7032e00140278bdd030606045d4819902820f147048b80800b01fc60f806b009e2f740738197033205c40bf818503060e5c5e78c251836021c00286391bd2091443b8c18800b01fc60f8bdd01ce065c0c08ba902fe2f3c0438183183605c4657819902f211d4035804f09362aec44e80e102822e042b78d0f1c12111c6588c1900ae09d46148d290b92349c002407f809e0204027849b17ba2aec079807f170201541278e750be20664297800f20b1093e2b784b708cd01fe03f8aba8407039c0cb404f809e30745ee8daf0405092606e8d590135080e0278c1d15762f7407384b91702050464e8ba881e712e45c0807f828203d2027cb3901ba039c22a804f081e107420d8c1f1576309c10b819f043a30340108c19049e0edc362865718521ae413b829c809f2ce422a8045009e03cc101807f012630841e683e280ff2aec22a80dd17ba0a646b6807e8407013c55d8b390dce080a079c04f1576306459c80f308aa194c37e87050e521d241248c29182e16843198c20809f2ce415f802100a2013c6068b8105de309c29e8455008a0c3437283e6861b2f743298b6903cf05a40f38bce85df115410e8c19076e194c32c8d270e0e1d2461486c50b2a307a15fc0e7033d0a6623c847718521b6461242038c9a1cba07ac4c71751039e07381e081e7191c39740e781ea308c0738c2708420c32073c31901ea308c06080e7040615a460e82bf1cea03bc0728c210ee2306459c82ef0c9e1b7c3a040e7863203041998335183a32442a884c71752039c60c80f317b902e605e80bf01721aa435b829881cf0d2459c80e717b90d2607a8c23185209dc612847901ae02148628eec866b03d4611841d061b0c3455d4333897e0c6607a889d061b03b45ee42ef876e085c60642df89862ea207ac0f517b90afe55d8c23113a10746488c1c855f072c0014285806241142418444844714a40e58e5e8423207438985a8840b047416f875c83f30ca473e41f589ca40ba0f2c5e10852353a0e7c00d10dd054e4e580b5138500f61778529015617d43dd803d02a60d8201ec5f50079054e055877905d60ca40fa8e7500c614b43ac843f07ba07fc3bc832903ea054c15f82ff06320ca40058063036e129c3b085290256374410b86c7078a12f408b8a49076a339c41c415386f20df42948329015600cc5df8223061a0cca08cc59b001a2e42055c34d058e42b430b83950652141c798837101560f1408c85a51fba130c1cd411986520ef40bf8675032d02ae8458f3106e202ac08c806d050a361c74d820503f239141214119a11602ac1a682c7215a185c1ca85071d02396c12140ab839e0abc1ca8329069a0b1c85686170a0e3a0c11f908b1e620dc406f83491f963a0434982ff092a0794271811901560cd40fc820f0422309c3ff8ad318ba31340a98b5a8693037c1948f3106e2316c108820500460c641428d86839f0ca40e78f3120fa0d22142c39506520d3416390ad0c2e141c279839b05090d2627b82af072a0ca41a682c7215a185c2838e83047e422c1b883c10bfe0e6c2d2834902320cd4036439b8baa139c34643959d06168c7ad41cf83f2073a1c9c281090a35c430486d0839f17d40e743858bda3862128c251073d07864718385149207840118a310b5e16cc52081cb123907860f08a4107da1f7c52481e114820fb42ae81b719ce0474438438f99aa1b520f0ca3b0a720d7c52480b51496037c66b873b18fe16c448e85df03c20d6c13c89e1056e3fc443841e1949233ac27b84fb1cb228d20aac529047615740f0815505250e16005896687072a2c5a2841716910dfe4598905119e3e7c46d437b86a208ec6ee4039807201ea1bac5d50bb23f7c7ee43738bb6328c0898758835306a400581d884ff18a413f41939cba17640e9413786a214a409b823b19820a9c36d86a9052a3e740c94367801206ac13643639e2a2ada1abcefb1b450d3e5bd8ab702822e921a4c48d0b910cce0e5867c865b39ac001432b997a0c7e2ff8ec8862f008c1484315983e120461243139cae357c134430786262f2216ec2dd07810bee410874a85df072c03142bd8bea0af2176c2cb0d350bae37c80350a5a0fc42ae42e18a523d6a0fac5990a4e3d8c0f98fd7092e07d415f82fe83eb07cc29385f30b323ea47eb854903e90b7e667816e85bb34541df42cda056129a15fc37b027a0c6215ec2cb1fd102c601c80b083d70a8439c403d859207ac6518ec7007909e61638e42847b29dc4488a4884570b1c1c18e4280fb13d403e41b3886e06ca114c59b0209088637083ca83f713d415383e90876097423641cf86e22a4a0dac537036907360ec81a91b7105ae0fd85a48297078c7ca41318d2e169c1208034816b002c05a4127967e156c5b040b5826205ac05a814b024e073481c80a0839b049c0a58f3f114e18bc4194127824e04c405a898f094a08020a5c127026214e405a883b0b62129448640b5824e14e405a81310b1e05ac0e78221029608a41a8823b025a0a9c0db822b0c6206fc16781cc84570ad41b3863a845317043408f5f0b6220ca0a5c0b5024e04c42c7816b131e16c40a589068443049c29c80b50262163c0b5883b0b62052c48641cf824e)) (q (ReplayFast.packedGroup 6 0x65c09d84b70c0a17647f382650b3e03ec09a41978f7a0a843788583025104d62ec8009096e18143de84b91bd617d4315800d06be189c11384c306463f9c10381ef057602b4075877281f712fc313862a80df002c037805b044901be0948225036e042c07d82a1096e12e4004824503320bd43028e5d032e40546978feb192a37dc0d2862b001a097409a835f00de22dc09c86710ca22cac55c82730e51065e0c886151fb631c418980d31e3a05dc28a41879a7a21720c1c3291ccd060627781e0826b302411e80df026902462c7808d0122023c197878d0f2505f62f085f90e7a1d0c35e872304be0b5a09ac5fd0e7a1d1435e87190a3204d44c04171801617f439e86bd05ae012a0b6c37d06520c6a012c0c70bda1c0c01285c70ee500de1e28037063d05ae0c2906e812f025c10241698b5e270a0b2c1111ea50416082821b0d8d058e0058122829f08546f541359aa627da063c0c1018e171401241338b9a049e06f85f8809f1de40274045881e0112091c04b1321046e2f881b08133026427541038a52077a07ac4eb02c903ce29782e281cf037c2fe40e1836e045c19640d98396088c00140d581be335a065c5ed210202ee8258688809f013c0aa40b3824e2d9a057c59103c1028e12a816e8137047447b407f9cbe000a03dc0ab016901ae47688ad118a334446a405786a209b442480a3046e00d2027c52903a607140eb90a1088600d2025c04b00c2013c4c4804b055d013e162804b9302015c4c480b501be17f43a28719009e25e410080091bc239c4025899280af0fb43ef85290aba02ec4bc89810bfa1d1438c8e6b197639c47608992809f02d472c84f701be205c4c0404b888e1ed43db86070c5226044ae804b05ea037c2fe873d0e8a1d1c34787190dba22c428c8ee30a3e0e7c0be827508ee038c33186610cba1b3c371865106de1414676814f107e046c0b682530139012e31480b5131214a44a2895d0bfe1ee474889510bda14040f5833080933b8c2fe835b0ebe1d1201fc0551d2500ee2f086bb0ac100e6019802103b100de0c1906e804b0e041c24013801205ac2488ef50a160a9406a82350e95001601f8b81004a2aec01d8013000a013c61180e1097e30946808036804b00945ee803f1702039c0408b39009605a402b4025991e004e5ee80130302080a009c0390026308460f83cf08f601ec0098c21183e2ea401c8049079e11ec2028025007e2e0407e806b17ba022c00280e7156204d454a8103210a05c417a8c25179e306c04786951142309c10b8c0d008e10b437e80170346305c3538d51068214340b14049802630841e7847b03b900965d48c1f0026308401f8b81000a2aec01d802500924072012c03f170200e45d480fd0026308460f83cf08f6001444e8025184a2a5403dc19d0ce1012637786f3195619340578ab0807300e46118447094d00e6223801318422f74226844916721bec60e402581ce3262009cbdd01ce009459c8013090e117c25440139846004c60e80050092190c7a68039157501260098c1d0dd219bc2ca8c1f097e00dc6124039804a020459c4025807e2e04012803903ce012a01cc4871b45009604a80850026307401f8b81000a039c55d80d9009205a45e78039091e0f6425f84c7004a30945d4826f006e03f40bd8cab0dda19242428d1d18521b1461340399576004c60e803f1702001460f87af0072190c374866f1ba602cc18a8ab105bd012655d80d9007e2e040098c1d00920014073804b090e01ec3d78d8b01e501ee025803f1702004c60e8049091212fc2238c25013638a401b401380f6004c59c407b80b2039c7a1404b9846037401f8b810082001403d8abb009630846908e9c8097004c025407b8266012e6118c1d007e2e04020804b00f6307a025c475009501ee01f8b810082001425f84c7184a2ea401b80fd024619c2025c455081e092201bc03f1702001426390911751004e01f8b81000a039c009807f097e131c6128ba902f62ac465586490e620882009c0131846116c13b4013802604cc55d4013983e00fc5c0800517b619b45ee80130a3a2f3a009c3d5183e032c06e8005007e2e04020807b0c9a1c1c23a86430dd20ff400980f51752061c2618c2500d6021404980e7156a065c24980d5006e09bc0258c1a832f307c23a8005007e2e0402080dd00f6190c374840300d6021461488a1184e065c60d82810095065e002803f1702010406e807b0c9a1c1c3238b831ba230642a1827117460d7c27f887481eb00145ed8cab08ea040c54a8bcf184a07d422384a28197126c07380cd113901fe25f80e7184a032c066807e8197123c07380f5192a134c06583a51845032e01f8b81000a039c23b84c71752032c25081971c662ce207ac48f08b6118c6118b3901ba11dc07a8197810a00fc5c0800501ce03f40bd86ed04de00945ee407f957612fc01f8b81007600145e78299088e116c2318c23032e2ce406e8ba902d201fc04d4299a02a325213bc48701ce12aa127c00b025108860668aba832f131c44e413381ce0332079c73101b2358203fce290205015e5c48bce808b16540228455044100fe0278c2300ae013c61184b9183a01fc00280e710da37e455d803f1e9a190c322866f0d320f2c1f183e7183e004c29c835f097e21d42638c2509fe04cc5d4407f81ce10746fc8aba80af) (ReplayFast.packedGroup 6 0x742f6800b00120ba41309059015212f425380630bfe095c1a9802d081a029a058c5290a5e027e0f1806b801a00de130819917ed007601280c50bda002c0098009003e00741688ec10b9600dc27a83e507de03ec0cb403780260314005801f003a0b44760852901620a42012c00919623b6401282ad006e027c62140378026031402e80c7001218a47fe8de1088a1a0c206800b19623b6401282ad0bda00dc2538269060601341af876f0451017600580ba806f033c0048cb11db200943148de11ffa017406380c50bda004c22280350d06103401b800b103a275c08880ca806f1a0c156800b1cb616941af876f006e09b401680eb045100de1568cb104ba00dc07283a700d5039631481e3067d00de1098036819f00240058cb11db218a46f080c7018a17b40098a8920da188c25385c70b7e0a9430e83c305f605ac34f859f04da3b0463482150392412c1af876f11810316004827f047612942f680130012031427a8de1026a02841538f4f0db6069430a80cf09a1031611d84a50026066c13080c5094e03940798ec10d1211842bd81e3034a05841af800d208a21ba079c5ed194600242ec82cf197605d40e98759097a17fc17240e58012004c25280c5019e08ec2f68e5d03260d1c64a82f109a1033e11d8d871cba0d1c1678387027d031606182f881630724011408f8a260b02035c4a701f1017601980438a6e08e40314013801601bc16580130252004c02e805b00aa010c27a88a908de10dc1b3404380de004c02d85d91dca0c5a009c0130392010a031c5a70e6e16aa021c01307ca01bc01185d919120a42009c06f05920b2c00480130f5200d439c8063062d00b60408433033d004e03785d91cde01bc16482cb005a0b1c005803503f6023c1798013097a17fc021806a814f1b1c0f0406b8bb20b241658035097e0f7c248800900d606640c286170a2901ae16485d9059600d41ef8491079206dc16382b30bea00240fc80b1019e02f425682f7033e3c74053806b045a169c1d5874a816312442fa80090a2a0a8c1af85d9094e02c41c58621205a0bf40e740b186be16842df82690b36057a009c4b500de176416482cb0d9a16ac12e822d011e00d4163802d05e6169440e8499001608641e981fb079206dc15980090c0a130c30986af1faa18940c2819f014e01ac3528012814f1e0418380b116f1023e03782c9059600d40fd802d202a06dc16385d90566002c2fa800901ca0c441878301018a086436683d30b4a16ac116823504ae12d430285b501e632c41de8caf1b9a162c14885fd0e7a1d1435e80a70e32023c2ef84bb08e2147a079c4a70c5616fc006859b02e208f462b40c580de03941888301000a0c3c06282c9059600d40fd802d058e0acc00585f5001212f42ff862305ba066402181b705ea09140d7806b138a09745f0406b86fe037c2fe806b0e7a16bc35e82d7115d0396016806f05920b2c01a81fb036e176400585f509a2046c1fb83d307b21bfc20385a50b5617fc12e86790b6a17d45dc8623094e066417e89c5089e22b447388eb015e05f2062c06f05920b2c01a85d9027a3e8c08d83d90dfe17fc192838920d9029e36586bd05ae22d44aa880f12f9023e16b8980805b01bc16582c9058e17d40478035005a062c09e8fa302360f4c24180f4805b01bc165802c80df17d40048bbf0b9614dc29a806f014e03940798fcf1cba08ac11d827902a206940818035027603146974103803a3d440b040f381ca01bc5df85cb0bea002408184f101ea0bb40e485350a5214dc77f8035194a1ef485581ab041a059c079410381ca029c0378bbf0b9617d400484bd0c0a017c081813501ea0bb40f840e5814e01bc5df85350a52172c2fa80090f52039426682ed022a12d41fa8605023203d409ac6350c550466115862a822b120c054909f01e90396053806f177e172c1f284a70a52066401181e3001a0392053c00b0b962efc294806f0156029c08a813b06520aa467a8e670102166c112411585da052409d85f5036e3f9c3f8832906b60af40ff800d02322ec45698141030e20fa053cbbf0a6a002405382a90f7a06fa053c06f0bea00243d484cd06520aa467a809f00b20cac25e406f977e172c00585f500de029c25b84b9055203ee094805b00aa09ac0cc85a308da008c29482ab03c6003416680e5847a302a053c009032d01be2fa800b177e14d408a85cb001212dc30280a701ca01bc30a813480df2efc29a85cb1a5e01bc0d240e58016172c5df84b7014e04ec2fa8e6706ea0c8c10480fa814f04ec29481e3001a060c1d083a317ed01be2fa800b177e14d408a80a7046a14a42e58d2f081a0344657806f01ca078c006832917ed039609d85f500120e441ba8fe704d901be5df85351a5e172c20680c11bf212e46578df70b46029c454813b0b3e14a42fa8a910c4e0d7c0f1872d00de0834011823d06c5029e25c801d177e14d42e580e51a5e12dc2068feb014d039625c85f500162efc29a81150b4615e429485cb032203940758625097e166c056419189722efc2d1856709ea3264233413583220e4472b8c711abe034c73c87b1200e1d2a08ac0091f9e397411d810b007e1bc413540c5801203147e78e5d047608440ae81bd0906133402f819a818b06441c88e57062631c46af80c5052a09942d481bf0d16045207dc5f50012)))) (q (q (ReplayFast.packedGroup 6 0x16627a86bd07de337c3858087011622a402a84830087027c2d8803b89ba1e62000c031000210ec1f4807c8003020c35e8825008213d401886cb153e1c2c38f80870116021402c85cf0ba20ad401d80431cd612f405983e101be055c053800105aa15045988b19100a16841a084df166a0e4c59740a789ea00ec25e8087011602c42318b7105aa2f32021c0830076090401a82b5010e022c08580431a1e2f1c41285a300fe3e842fa80b28087020c1208035021601741cb8087010a0a1c58e85a31eb6098201dc2b50b9e209404180a7016e010c392810b096200d403f803b016502de0418087011602245e885ab021612c2021c083086e118c2ae80b3007600d408580a519e602fc02140b3816e2092053c4f5014e02cc23184bc816f02d43e540b38116022460782d51709029e0428089165a0b54000403b904a037c041802f016e14dc0f4813103b6207c2da803a80b31af402e882505b2045c7358083008213d40188397010e022c25e8059014e118c05980b104c2037c2c0859b17ad02c60418241006a118c059823f104a022c19d8eeb0682043c6f081070162037c2c080b90baa0c8c1048c06817303042ed85a504161722059c08b1dd62fc2053c0830d7a20940208087011602140538b55163a16842d1834116ba176c5a884c116b218247ad80b51d822062053c083048200d435e805d05b2045c0208397014e0c1414385a306160982053c083048200d435e88250082022c0428341021e02c406f80a70bb60c8c2d1820916c902c602e839704c1029e2ea8f5a80b313d435e82d9022e12f40188059010a022c0448b470d7a0b6408b84f5097a020c02083211cd6055c6458725014e05840bf8b20814f0224042872500ba0e5c0ac8b21032a03b41c181e080b3022c04484631dd62f92020c2b305b2045c39c83e50d5100c602e87470dba1af4041823b00620a9c158805d036e0b5c159805880631af4412809d06a21cec63f808300623ff401181b71ea20b5c1598e5d1c8605741ad83430d0a18442da860d008100c64128031036e008a018c6bd013a1c2c16b85d10062027e043808b09ba201204ec155036e0b6c16b8117056639ac027857a8127008c412408f80161eaa046c5bf15110176412808d0f9a178c02e85fa811b209402e80e680c7022c042808916ca16845a5405d8fd21cf4365805d00c501ae3e58f390f65018e412881300f61f6c54f816280bb002c39e86bd007a20943db87cd0cfe045c79c81b7065901667708e42809b16bc3e540458f1e16cc3e34043810e0224392869f1779010640c85af100500c62d787fc805b0cdc3d54029903e02140448029005a2cdc59d85a10aa62d02014c81f005202140448b4b0b4202ca016c0850aaa155c5b185a1029900a6045808516be2cf2012cb871756050456340159c7a1dea003c19900260984003801503c22c8c00e8013048a129c5f9802517de063425c8bec804b2fcc06e8085004a2fb41ed8e150836193c5fb8df9098e12fc10e8f9717422fd45f38beb00ce1772012c3d31ead001e009826103322dd400a8b23000e2fbc0128bf1079e11ec0208245094e2fcc06e844d01920272012c0130332098400a800717de2c8c0128029006241142bf8bed008a2fca014c013003a00940cc8261002a001c5f78b23005212f45f6804517e6117425687d101e20dec13d85e6805336f43668ef51916014c06980d106f61da42f3402584c2066427880c3090606846de86cd0eb2014c0118f1b211e223a003c199003a004c0048245098e131425f80070126123c64a8e75050a172c2978483202a16f46de837305260b42003cba117ea05ec5ba80fd164602145f8847d000e370406b80f71f2e03c45f38beb1e3609d4376400797e22e845fa817b16ea03f40338b230082001c5f980dd08e61134137809d0ca619cc09c80250cca2faa012c36b06ca286a003c9c516ea2fcc5fa8b231782001c5f84015809a00542b78571004a12e41ed81e0804b004c13040158026098400e8013009a066400a81e107b609ec0758dc0802b0664026808d208a36f438d80591c661b4c01a80bd1f2e0f5c1e9813f1e36078413e81d30029007600980c500ba002400e80290f7a00b42df85cb1c4a14bc125803502ca044c086903b00863254054802d0b96007400980c500ba009400480290f7a14bc2df824b006a0594089903b0086002c712810d0bda325425f87750172066413082b307da118c13689c5036e363478d883f030235dc4164043a0f608d42df8e250012205420a8f4103fe40bc4318772805b0314174800900521ef400e8013004a01742f6800b04c2023c7609059008600d4088802d00c612d408f86051e82144430985a5191611141f6816680c702a425e84a70bfe029c1a9840c805b0984016821710f601aa021c013018a01742f68009008602ec05440298026031401285ed0016002403180b105d202ec0478ec100520b42047c529013d00a60148ec1023e04440478f408177328c0da40b1852e00740128013018a01742f680090b7e41ec2d685cb0a5e092c116825704b600d40b281131f4209840cc802d1e36271442e88290732209a031c01d00260314012805d0bda00240588ec100c616fc83d85ad0496095c12d8035005a05940898fa104c2066478d80a9138a008c41640638026031402e80250162) (q (ReplayFast.packedGroup 6 0x17642ea81e50ac6174c2da85b702020f442d481b300b2005c21e86b30d5a00b414d823109f6344c6158c3106b600aa000c04705ea00140d78e411b8e052407f80010a4a401c2e984b30059010680a802c807f002c29c80b501ce1cf435e85af04021a0409781fd023a0b6c07387470dba1cf434780df1dc60fe41cf4029823a028a00fc51914ed003600f800d007e072c10b85291fc600a201fc01f001a072c01f80298052007a01fc01f0016003401cc1eb09ea0fb40f08deb042a07440e5880b00fa3fac21b86c71b4609ea00fc01f0019006e02a803f0e19003605a89c3001a003c00d4037834e210a016c02d001600dc50e897913e229a401c81b7004601040228a670093004c05a4041838e41dc7354039856e354c31d86c306ba1d1c07389ba806f002c4778037137629a402585e3056a3fc4440403794d200dc115803703c217bc07387450e3200b406f8a1d14c601146ad85190a3e012452784f7093618047078cc90b423d8201bc2e1008a00b431582e11ca213d4119402d94d2000c535803701be02ac016803913e2249c70685b1022e07b47358a668073004c01bc03714d202d4533403794d200b44dd80392072071a016c00b12f1003600582f5001a02d446b895b0c5e219a006c2f5001a1544057859b006d003617a80b500c629fc016858b001a2054297907b003a3b042ba833d097e1dd2016c2f5016a00b453d82f51a6e06dc01185e3016a17e439e86cb0d7a01a483d822d18ee0104035885c80831f0c29780411d8101a617a80b500c629fa016c2f500c6002c05a898d130e00b44c0406380160bd405a88f902463d7c44640618832078202ec41f03c1014e20981e0807334dc070880c8067039c39e86bd0096354c12c402f8426087c2a5402d9dc601c440b4029836e002c0168060804306dc02e40158016012a008c09b1301000e00a80d9002a00f4001862900220d346f04011802a004400fc52900fd004600a81c30006005429485ed0016176c1688fa11cd5000e0ad80150006007c00885ed001614a40ea8303007a0b0a00fc015000617b431483770c423da41fd8585069a056c0058099155a330c16786eb029d005600a801f0e6a01ba00fc0150c520d546f04015802a02d4031831c803702d4025815311f218bc446401586fa2ee400d801f002a00a482f4015803e0df438e80df00c601a41af8629001600bc01c802100660f64648801508d100e603480630e3a007c06f840d00670df41af8329077a1ffc6d7886e805f037c011803900e60ca4206886e803f2a4438e806306be002c141801f004600e4039820f081a041200fc01b00a6007c01780330ed9014e548801b00c601a4055828f00ee02042ec871d0042103454882830b56020c31c805301de0b9c30b408382ce0ebc056408197720df438e85ef005700ac17f407795220a24141801b17720df438e85ef00c601a40ad862903120a3c37c81c1034a1adc01590df05da12e4056402b831e102a00dca9106fa01a4005802b00360d2c0ec802300ee0a0c857407786520242031c08d06ee01a42ba800b0c5201dc05a83551bc2018a03bc06917720df435284cb02d901a62cd806906fa2ee4548856b09863a6a034c06f0b3601a42f5862909ea0e8476d4069801602d42cd858b0bfa012c39e86cb0d7a01bc27e80691d7a0b5427a8cb104b216fc0f1865480d302d40058069009501be05a800b00c501ae4cd875d1195018e01181b700c501a66a98d551335018e1938d5502d226ca02ec05d00c100c64458030809f038c23b804e80bb354c0904001800201a202cc0010c59013e0008662802f000400b404d9e36225a022c9270b62299a021c30102221ad201dce7d0552004c1de8629010233d46c6822f19c900c65618ae70ab62bd2016cd5500ed00a60bc869c802b3bac65480a51c6e03a41e14001904a000439e80e70f9a000439e8c7d104900060058043002a0004163806e800300040db8043002a2094011805d072e028409640158d9601740438015005200b43d640158026010a000c001104a00c400a80430d7a011401d87ab0f8e0274026403b8d7a011400a8043000220942f18f390bf2162c05a87b30a52013c7f08262802b00ec02280430d7a01741cb8825010604dc00a40458086000435e8825045603540938c790f7d00ee0008825006300c436586bd00ba021c01d40318062049a021c00b008a010c3d187b70376204a021c045008616c4409404580021af4412852900fe06dc0058c7b0f6d010e00086bd104a1e2c79c82d702661e3a01dc03b066e2a7c047403b8f5a3ce43e040318d961af404380890b9a0ce416b87ac802b02d4035400180021a3c005801480030004014c6cb153e1f6a000c70b0d7a021c0458031000200a402181b705b60b5c08b85d1090600ec2d984dd0fed00ee043808b0075010e00080928053000401888250052000c02185b10b5e1e52014c3e105a61af40db81ad05ae3ce415980590086011479d882501be151c045808500c62d945ad84310f9200a4184854480b3209435e82d70b9e3ce438f85b10a82037c3c740438f3a16cc3fc40018062209416986bd010a022400081b71e72010c1f783ed039a06a405986d301be2d2c10a8b4280871af400081b705b6045c054400189ea00c435e800107de157466f8059087a1c2c043808b0085) (ReplayFast.packedGroup 5 0x300c0218dc2803300e47358063094e00640248b8e802f00e47358063094e004c0288017007e156401c8017002600fc25e8e6b094e018c2a1802f0742003c03583f31fa60d3c55a8faf09921c3408882d11d8e1a8c02c403f8072005c03584bd0a8639ac03184a7002600846d78bf280430a2c7d781110571005e01c8e6b00c6129c00b8547042e01ac10a828b098e01ba00bc05b007239ac02c80391cd600fc0108013003a066c00b405b8056016c038800b00260014091807719ea00a203bc09700d501c62ae80390c0617fc735801307e61f7437d8e33213a00741e1819b19c9016e01c8e6b00e100e603b83ed1bd61d6c03b821700b6049401c405b8eb6016c127407780b2072c3ad4073800a081401540718026129c031805184c206645f9403d95d613545774013802600f4009807100a2016c1f9855c80a301c400983f31cd6066403980510a9e018c10f84a717e501ce009807107e60664735806b094e018c5ff8ab7069e014c2638c0280e3004c00580711cd60664253806300922dea038c24f0f76004a037cc47159e014c62540138026012a006c14505b1000e006811d000501b621281e0808b10840f0403388220782016c43d00590086278802c802f00cc01080450c32005a000c00114f9007e000801e80230004008404d80020132035c001112d01a60008a8080c7000411e4059800201b202ac0010521012e000824280930004146404780022112022c001136d00fe0008a5080670004475402b80022402014c0011269009e0008a768047000454240218002298200bc00113d900560008a02801b00044ca40058002272a001c9050003003400b82e1000600140008021088e0034073873d0d1e1af400a812f004622940fe811d05b641a40b780270b2d008e001800d000a04bc00a80e70e7a1a3c00088f9005207f2010c003048d005e0068021002e0fb47bb90b10006008c2f785291f520baa011c01709ea0014001800b06b236aa010c0050002039c3a386dd0006002c097803304a224b200bc0e70e7a1af40018016800b0014055800c800b00840168003001a039c39e86bd002e10e400286cb0652002c01e8177200e012c12c83ef02923874801835b0ead0086001800d004200f4011402180060034073873d00161b2c000804b0042093401582591c5a23e2015c03d0019008e000892c8043000c006800b007a00ca00bc00b0042008a002c0030cd613d43c2400380260032000c0490b6200fc00189370bbe1e843d2800b024602d419480e70e861c8c39e86cb0d7a1cec06f839700f624ac48a904d1aa6011c2d781b9123e00040ed8aab03de07cc0fb89330a42))) (q (q (ReplayFast.packedGroup 4 0x401e8007001e00741f08123001a12d403581b70f061c5433d84b9072e091484a879b07460ecc032801b02562ad4261814300820044738800280370a2c012807901c609d40028023003e0a7c1b686b9009d003600b8001001a007400d400d8016048c006849b0026018c27a806b00560014013802300e61d7404a86c108d61c64738802c803716c40144007802e012c00b80070012007442f400d80160034017801304c2006c01c8047071a0d5c5f5401b801a005c00c84f5006e006a019c5cb0b35006e3158e510095003600c81eb09ea00bc009803f01523fb408b879b007a048c00d800d0d82186c013401b89ea394415482bb00ae006c1d4803317ed00fe017801908ca005c67a804a805f002c009806b005e00f40918cf5012a01ca01ec017009500e600b8037803a012a019c0170b3604342e5402f8026014200cc055002f005c01c8e6b00c6129c00c802f0426153c06680ed00662dea017c0391cd6129c0318013003209840358017005e0d3c1d883b900662a5c5cd805d1e8e2e52019c013003209840078048805f006400b80391cd6018c25380130992130c263802e80632a5c5cd8061172d00be55a8261005e2bc46378053181631b41d883b91e8d00be020802f006601845708aa507d600f423f8ef9092600dc0188068805f) (ReplayFast.packedGroup 3 0x161c38a8c3917622f5403381731cba009c0028023003e01cc00a851f08ee036c1b4838e800700f400e8007001e00240068013042a006427a81eb0f0a02a46f083a1037e32ec1dc810b068a2fec002802306d20052000c007001e048c035800d036e005c000801307c2017c25c87830dea000c253806307ea01b41e983d700ea008410a80490061000e25c84b5001a00f4003800f024601ac00480130c0a000c10982150772099c095802b09ae0012001c4b9000e00f4001801100760132008c003002600f4003800f003a003402f84b50f0a07ac55a84c9194600d41548111077a176c72e8ce5164e052a001c013002e)) (q (ReplayFast.packedGroup 1 0x1d74360863d0e32051c022851e800300640008003007a0074003800f001a005c00984f501523d3c08b8cbb02520aa4084810b0066003c09181b700d6) (ReplayFast.packedGroup 0 0x2009c00980050016048c035802b0092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25048 : (runProg 6 (evenMask 217) (s25048,get4 s25048 0) p25048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h106 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),Z5580,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1789 u43 43),(R Z7466 u16 16),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1149 7),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1995 7),Z3439⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5054 u56 56) u78 78) u120 120) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,Z6889,Z1370,Z1370⟩,Z2415,Z3672⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,(R Z7097 u28 28),Z1589,Z1589⟩,Z2661,(R Z4078 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4700 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5640 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,(R Z7591 u28 28),Z1837,Z1837⟩,(R Z3259 u125 125)⟩,⟨⟨Z289,(R Z4924 u78 78),Z289,Z289⟩,⟨(R (R Z1207 u20 20) u56 56),Z6762,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2048,Z3501⟩,⟨⟨Z461,(R Z5266 u124 124),Z461,Z461⟩,⟨Z1392,(R Z6934 u16 16),Z1392,Z1392⟩,Z2507,Z3784⟩,⟨⟨(R u1 Z814 1),(R Z5429 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1633,(R (R Z7192 u16 16) u28 28),Z1633,Z1633⟩,(R u117 Z2761 117),(R (R Z4241 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4798 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R Z7739 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3341⟩,⟨⟨(R u71 Z322 71),(R Z4965 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z6813,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 (R u107 Z2221 107) 108),Z3569⟩,⟨⟨Z548,(R Z5320 u112 112),Z548,Z548⟩,⟨Z1487,Z6970,Z1487,Z1487⟩,(R Z2584 u58 58),Z3861⟩,⟨⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1655,(R (R Z7297 u16 16) u28 28),Z1655,Z1655⟩,(R u117 Z2863 117),Z4315⟩⟩,⟨⟨⟨Z87,(R Z4825 u76 76),Z87,Z87⟩,⟨Z1114,(R Z5752 u124 124),Z1114,Z1114⟩,⟨Z1955,Z7771,Z1955,Z1955⟩,Z3386⟩,⟨⟨(R u7 Z341 7),(R (R Z4996 u78 78) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,Z6858,Z1317,Z1317⟩,Z2323,Z3632⟩,⟨⟨(R Z647 u78 78),Z5351,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1556,Z7020,Z1556,Z1556⟩,Z2635,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1712,(R (R Z7424 u16 16) u28 28),Z1712,Z1712⟩,(R u57 Z3020 57),(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4644 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1005 84),(R Z5590 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u107 Z1805 107),(R Z7480 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3231⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6716 u16 16),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2010 71),Z3447⟩,⟨⟨(R u65 Z415 65),Z5208,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,Z6893,Z1376,Z1376⟩,(R u107 Z2439 107),Z3733⟩,⟨⟨(R u71 Z745 71),(R (R Z5405 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z7123,Z1598,Z1598⟩,Z2665,(R (R Z4116 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4738 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1021 84),Z5646,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1882,(R Z7596 u28 28),Z1882,Z1882⟩,(R u126 Z3294 126)⟩,⟨⟨Z296,(R Z4937 u78 78),Z296,Z296⟩,⟨(R u84 Z1219 84),(R Z6779 u16 16),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2078 u100 100) u112 112),Z3517⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5292 u112 112),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1425 84),(R Z6941 u16 16),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 (R u117 Z2538 117) 121),Z3800⟩,⟨⟨(R u65 Z843 65),(R (R Z5440 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1639,(R Z7217 u28 28),Z1639,Z1639⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4802 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1079,Z1079⟩,⟨Z1925,(R Z7746 u28 28),Z1925,Z1925⟩,Z3355⟩,⟨⟨(R u71 Z327 71),(R (R Z4972 u78 78) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z6839 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 (R u107 Z2225 107) 108),Z3589⟩,⟨⟨Z599,Z5327,Z599,Z599⟩,⟨(R Z1498 u125 125),Z6977,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2607 u118 118) u122 122),Z3866⟩,⟨⟨(R u84 Z902 84),Z5502,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1659,(R Z7302 u16 16),Z1659,Z1659⟩,(R Z2876 u120 120),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5835 u56 56) u120 120) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z7798,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3413⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1326,Z6868,Z1326,Z1326⟩,(R (R Z2344 u105 105) u125 125),Z3642⟩,⟨⟨Z657,(R Z5362 u100 100),Z657,Z657⟩,⟨Z1566,Z7048,Z1566,Z1566⟩,Z2645,(R Z4030 u76 76)⟩,⟨⟨(R u84 Z944 84),Z5536,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u106 Z1743 106),(R Z7437 u16 16),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3033 57),(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4670 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1009 84),(R Z5597 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1821,Z7510,Z1821,Z1821⟩,Z3242⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4893 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z6735,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2018 71),Z3454⟩,⟨⟨(R u65 Z427 65),Z5222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z6898,Z1381,Z1381⟩,(R u107 Z2444 107),Z3757⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5415 u56 56) u120 120) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1603,(R Z7135 u28 28),Z1603,Z1603⟩,Z2674,Z4196⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4778 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),(R Z7649 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3319⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1232 u120 120),(R Z6785 u16 16),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3524⟩,⟨⟨Z514,Z5302,Z514,Z514⟩,⟨Z1461,Z6953,Z1461,Z1461⟩,(R u121 Z2547 121),Z3824⟩,⟨⟨(R u65 Z854 65),(R Z5453 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1644,(R Z7255 u28 28),Z1644,Z1644⟩,(R u62 (R u54 Z2790 54) 62),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4811 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1089 54),(R (R Z5736 u112 112) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1934 54),(R Z7754 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R Z4978 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1282,(R Z6845 u28 28),Z1282,Z1282⟩,(R u107 (R Z2241 u105 105) 107),Z3612⟩,⟨⟨Z615,(R (R Z5337 u56 56) u120 120),Z615,Z615⟩,⟨(R u126 Z1535 126),(R Z6992 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2613,Z3881⟩,⟨⟨(R u84 Z906 84),(R Z5509 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1674 1),Z7337,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2947 57),Z4368⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5842 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z7830,Z1977,Z1977⟩,Z3424⟩,⟨⟨(R u71 Z367 71),(R (R Z5036 u78 78) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u122 122),Z6876,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u126 (R u106 Z2380 106) 126),Z3649⟩,⟨⟨Z705,(R (R Z5370 u56 56) u120 120),Z705,Z705⟩,⟨Z1580,Z7062,Z1580,Z1580⟩,Z2651,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u84 Z950 84),(R (R Z5563 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,(R (R Z7447 u16 16) u28 28),Z1757,Z1757⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R Z5606 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1828,(R Z7578 u28 28),Z1828,Z1828⟩,Z3255⟩,⟨⟨Z268,(R (R (R Z4902 u56 56) u76 76) u120 120),Z268,Z268⟩,⟨(R Z1203 u20 20),Z6746,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2023 71),Z3489⟩,⟨⟨Z446,(R (R Z5244 u56 56) u120 120),Z446,Z446⟩,⟨Z1388,Z6918,Z1388,Z1388⟩,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z3762⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5420,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7158,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u84 Z2696 84),Z4223⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R (R Z5687 u100 100) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1902,(R Z7695 u28 28),Z1902,Z1902⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R Z4953 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R Z6791 u16 16),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u108 (R u106 Z2177 106) 108),Z3550⟩,⟨⟨(R Z519 u43 43),Z5314,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6961 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2560,Z3854⟩,⟨⟨Z873,Z5463,Z873,Z873⟩,⟨Z1651,(R Z7293 u16 16),Z1651,Z1651⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4818 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,Z5742,Z1104,Z1104⟩,⟨(R Z1946 u46 46),(R Z7762 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3380⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6849,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3616⟩,⟨⟨Z637,Z5344,Z637,Z637⟩,⟨(R Z1547 u78 78),(R Z6998 u28 28),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2629,Z3955⟩,⟨⟨Z915,(R (R Z5518 u56 56) u120 120),Z915,Z915⟩,⟨(R u65 Z1698 65),(R (R Z7401 u16 16) u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2962 121),(R (R Z4409 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1987 7),Z3430⟩,⟨⟨Z386,(R (R (R Z5044 u56 56) u78 78) u120 120),Z386,Z386⟩,⟨(R Z1363 u28 28),Z6885,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2403,Z3661⟩,⟨⟨(R u7 Z722 7),(R (R Z5394 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R Z7075 u16 16),Z1584,Z1584⟩,Z2657,(R Z4056 u78 78)⟩,⟨⟨(R u84 Z997 84),(R (R Z5570 u112 112) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1768,(R Z7454 u16 16),Z1768,Z1768⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1790 u43 43),(R Z7469 u16 16),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z3209 126)⟩,⟨⟨Z194,(R (R Z4881 u76 76) u124 124),Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5867 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1996 7),Z3443⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z6890,Z1372,Z1372⟩,(R Z2423 u43 43),Z3689⟩,⟨⟨(R u71 Z739 71),(R (R Z5401 u112 112) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,Z7102,Z1592,Z1592⟩,Z2662,(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R Z5641 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1839 u44 44),(R Z7592 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z3260 u125 125)⟩,⟨⟨Z292,(R Z4926 u78 78),Z292,Z292⟩,⟨(R u84 Z1209 84),(R Z6764 u16 16),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2053 u56 56),Z3503⟩,⟨⟨(R Z462 u42 42),Z5267,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1393,(R (R Z6936 u16 16) u28 28),Z1393,Z1393⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨(R u1 Z817 1),(R Z5431 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,(R Z7195 u16 16),Z1635,Z1635⟩,(R u117 Z2764 117),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4799 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5696 u100 100) u124 124),Z1070,Z1070⟩,⟨(R u117 Z1914 117),(R Z7741 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3351⟩,⟨⟨(R u71 Z324 71),(R Z4966 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z6816,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 (R u107 Z2222 107) 108),Z3570⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5321,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1495 u125 125),(R Z6972 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2589,Z3862⟩,⟨⟨(R u84 Z894 84),(R (R Z5496 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1656,(R Z7298 u16 16),Z1656,Z1656⟩,(R u117 Z2864 117),Z4316⟩⟩,⟨⟨⟨Z88,(R (R Z4826 u76 76) u100 100),Z88,Z88⟩,⟨Z1119,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1119,Z1119⟩,⟨Z1957,Z7777,Z1957,Z1957⟩,Z3388⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1319,Z6861,Z1319,Z1319⟩,Z2325,Z3633⟩,⟨⟨(R Z649 u78 78),(R Z5352 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1557,Z7021,Z1557,Z1557⟩,Z2637,(R Z4017 u76 76)⟩,⟨⟨(R Z941 u20 20),(R (R Z5530 u100 100) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1734 u42 42),(R Z7427 u16 16),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z3022 57),(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4654 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1006 84),(R (R Z5591 u100 100) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u107 Z1808 107),(R Z7481 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z6719,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2012 71),Z3449⟩,⟨⟨(R u65 Z418 65),Z5209,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z6894,Z1377,Z1377⟩,(R u107 Z2440 107),Z3735⟩,⟨⟨(R u71 Z746 71),(R Z5406 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,(R Z7128 u28 28),Z1600,Z1600⟩,Z2666,Z4191⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1893,(R Z7633 u28 28),Z1893,Z1893⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z297 u78 78),(R Z4939 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1220 84),(R Z6780 u16 16),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2079 u100 100) u120 120),Z3519⟩,⟨⟨Z493,(R (R (R Z5295 u56 56) u112 112) u120 120),Z493,Z493⟩,⟨(R u84 Z1431 84),(R Z6944 u16 16),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2541 121),Z3818⟩,⟨⟨(R u65 Z845 65),(R Z5441 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R Z7238 u28 28),Z1640,Z1640⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4255⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4807 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1082,Z1082⟩,⟨(R u54 Z1927 54),(R Z7749 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R Z4973 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z6840 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2233 107),Z3591⟩,⟨⟨Z602,Z5329,Z602,Z602⟩,⟨(R Z1499 u125 125),Z6980,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2608 u118 118) u122 122),Z3868⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1663 1),(R Z7305 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2940 57),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4837 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5836 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z7801,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3415⟩,⟨⟨(R u71 Z364 71),(R (R Z5010 u78 78) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1336 u122 122),Z6869,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2345 u125 125),Z3644⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5365,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1571,Z7054,Z1571,Z1571⟩,Z2646,(R Z4032 u76 76)⟩,⟨⟨(R u84 Z945 84),(R (R Z5539 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1746 106),(R (R Z7444 u16 16) u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z3055 121),(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4683 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z5601 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z7520,Z1822,Z1822⟩,Z3245⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2019 71),Z3456⟩,⟨⟨(R u65 Z430 65),Z5229,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z6899,Z1384,Z1384⟩,(R u107 Z2446 107),Z3758⟩,⟨⟨Z754,(R (R Z5416 u56 56) u120 120),Z754,Z754⟩,⟨Z1604,Z7143,Z1604,Z1604⟩,Z2680,Z4200⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R Z5662 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1898,(R Z7650 u28 28),Z1898,Z1898⟩,Z3321⟩,⟨⟨(R u7 Z315 7),(R (R Z4950 u78 78) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z6786 u16 16),Z1235,Z1235⟩,(R u57 Z2100 57),Z3545⟩,⟨⟨(R Z515 u43 43),(R (R Z5304 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6957,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2548 121),Z3825⟩,⟨⟨(R u65 Z856 65),Z5458,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1646,Z7263,Z1646,Z1646⟩,(R u62 (R u54 Z2792 54) 62),Z4291⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4812 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1092 54),(R Z5737 u112 112),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u54 Z1936 54),(R Z7757 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3375⟩,⟨⟨(R u71 Z332 71),(R (R Z4979 u78 78) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R Z6846 u28 28),Z1288,Z1288⟩,Z2295,Z3613⟩,⟨⟨Z620,(R Z5338 u124 124),Z620,Z620⟩,⟨(R u126 Z1539 126),(R Z6993 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2619,Z3882⟩,⟨⟨Z907,Z5510,Z907,Z907⟩,⟨(R u65 Z1689 65),(R Z7357 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z7846,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3425⟩,⟨⟨(R u71 Z368 71),(R (R Z5037 u78 78) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1340 u122 122),Z6881,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u126 Z2382 126),Z3651⟩,⟨⟨(R u7 Z716 7),(R Z5371 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R Z7070 u16 16),Z1581,Z1581⟩,Z2652,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u84 Z952 84),(R Z5564 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1758 106),(R (R Z7448 u16 16) u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z3059 121),(R (R (R Z4503 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4697 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1014 84),Z5607,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1830,(R Z7588 u28 28),Z1830,Z1830⟩,Z3256⟩,⟨⟨Z269,(R (R Z4903 u76 76) u124 124),Z269,Z269⟩,⟨(R (R Z1204 u20 20) u56 56),Z6747,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,Z2030,Z3491⟩,⟨⟨Z451,Z5246,Z451,Z451⟩,⟨Z1389,Z6920,Z1389,Z1389⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3763⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5425,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7165,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4224⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4791 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z7698,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3333⟩,⟨⟨(R u71 Z319 71),(R (R Z4954 u78 78) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z6808 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u106 Z2180 106),Z3563⟩,⟨⟨(R u107 Z535 107),(R Z5315 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1481,Z6964,Z1481,Z1481⟩,(R u54 Z2573 54),Z3858⟩,⟨⟨Z882,(R (R Z5485 u56 56) u120 120),Z882,Z882⟩,⟨Z1652,(R Z7294 u16 16),Z1652,Z1652⟩,(R (R Z2849 u53 53) u56 56),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4819 u76 76) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5746,Z1105,Z1105⟩,⟨Z1951,(R Z7766 u28 28),Z1951,Z1951⟩,Z3382⟩,⟨⟨(R u7 Z337 7),(R (R Z4989 u78 78) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6851,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2319 u46 46) u61 61),Z3618⟩,⟨⟨Z641,Z5346,Z641,Z641⟩,⟨Z1553,(R Z6999 u28 28),Z1553,Z1553⟩,Z2632,(R Z3984 u76 76)⟩,⟨⟨Z917,(R Z5519 u124 124),Z917,Z917⟩,⟨(R u65 Z1701 65),(R Z7404 u16 16),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z4857 u76 76) u124 124),Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1990 7),Z3433⟩,⟨⟨Z387,(R (R Z5045 u78 78) u124 124),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z6886 u16 16),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2404,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5395 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R Z7077 u16 16),Z1585,Z1585⟩,Z2658,(R Z4059 u78 78)⟩,⟨⟨(R u84 Z998 84),(R (R Z5574 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1771,(R Z7459 u16 16),Z1771,Z1771⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4627,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1003 84),(R (R Z5585 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1791 u43 43),(R Z7472 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4883 u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1997 7),Z3445⟩,⟨⟨(R u1 Z401 1),(R (R Z5056 u78 78) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R Z6891 u28 28),Z1373,Z1373⟩,(R Z2427 u43 43),Z3691⟩,⟨⟨(R u71 Z740 71),(R Z5402 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1594,Z7112,Z1594,Z1594⟩,Z2663,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),Z5642,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1844 u44 44),(R Z7594 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z294 u78 78),(R Z4931 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1210,Z6774,Z1210,Z1210⟩,(R Z2055 u56 56),Z3505⟩,⟨⟨(R u106 Z476 106),Z5286,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1421,(R Z6937 u16 16),Z1421,Z1421⟩,(R u57 Z2515 57),Z3795⟩,⟨⟨(R u1 Z823 1),Z5437,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,(R Z7197 u16 16),Z1637,Z1637⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4800 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5697 u100 100),Z1076,Z1076⟩,⟨Z1919,(R Z7742 u28 28),Z1919,Z1919⟩,Z3352⟩,⟨⟨(R u71 Z325 71),(R Z4968 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),Z6817,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 (R u107 Z2223 107) 108),Z3572⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z5324 u56 56) u120 120),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1496 u125 125),Z6975,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2596,Z3863⟩,⟨⟨Z897,Z5498,Z897,Z897⟩,⟨Z1657,(R Z7300 u16 16),Z1657,Z1657⟩,(R u117 Z2865 117),Z4320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4827 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5821 u112 112) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1963,Z7780,Z1963,Z1963⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R (R Z5001 u78 78) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1320,Z6864,Z1320,Z1320⟩,Z2336,Z3635⟩,⟨⟨(R Z650 u78 78),(R Z5357 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1558,Z7025,Z1558,Z1558⟩,Z2642,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R Z942 u20 20),(R Z5531 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1735,(R Z7428 u16 16),Z1735,Z1735⟩,(R u57 Z3029 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),(R Z5592 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1814 u100 100),(R Z7491 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z6729,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2013 71),Z3451⟩,⟨⟨(R u65 Z421 65),(R (R Z5219 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,Z6895,Z1378,Z1378⟩,Z2441,Z3754⟩,⟨⟨(R u71 Z748 71),Z5407,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1601,(R Z7130 u28 28),Z1601,Z1601⟩,Z2668,Z4192⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4749 u76 76) u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5651 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1894 u53 53),Z7641,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3317⟩,⟨⟨(R Z298 u78 78),(R Z4941 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1222,(R Z6782 u16 16),Z1222,Z1222⟩,(R (R Z2080 u112 112) u120 120),Z3521⟩,⟨⟨Z496,(R (R Z5300 u56 56) u120 120),Z496,Z496⟩,⟨(R (R Z1443 u76 76) u124 124),Z6947,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u121 Z2542 121),Z3821⟩,⟨⟨(R u65 Z847 65),(R Z5446 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,(R Z7248 u28 28),Z1642,Z1642⟩,(R (R u117 Z2771 117) u125 125),Z4259⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4808 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1083 54),Z5726,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1928,(R Z7752 u28 28),Z1928,Z1928⟩,Z3359⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z6841 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 Z2234 107),Z3609⟩,⟨⟨Z603,(R Z5333 u112 112),Z603,Z603⟩,⟨(R u126 Z1530 126),(R Z6982 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2611 u118 118) u122 122),Z3875⟩,⟨⟨(R u84 Z904 84),(R (R Z5507 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1666 1),Z7314,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5837 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z7810,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3417⟩,⟨⟨(R u71 Z365 71),(R Z5011 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1337 u122 122),Z6872,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R Z2346 u105 105) u125 125),Z3645⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5366 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1572,Z7056,Z1572,Z1572⟩,Z2647,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z947 84),(R Z5540 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u106 Z1755 106),(R (R Z7445 u16 16) u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u121 (R u107 Z3056 107) 121),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4684 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1011 84),Z5602,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1824,(R Z7526 u28 28),Z1824,Z1824⟩,Z3247⟩,⟨⟨Z247,(R (R Z4896 u76 76) u124 124),Z247,Z247⟩,⟨(R u71 Z1175 71),Z6741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2021 71),Z3458⟩,⟨⟨(R Z436 u105 105),(R (R Z5232 u56 56) u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1385,Z6900,Z1385,Z1385⟩,(R Z2451 u112 112),Z3759⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5417 u124 124),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1605,Z7147,Z1605,Z1605⟩,(R (R Z2689 u20 20) u56 56),Z4211⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4785 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1899,(R Z7689 u28 28),Z1899,Z1899⟩,Z3322⟩,⟨⟨(R u7 Z316 7),(R Z4951 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z6787 u16 16),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 (R u106 Z2173 106) 108),Z3546⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5310 u56 56) u120 120) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6958,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z3830⟩,⟨⟨Z859,(R (R Z5461 u56 56) u120 120),Z859,Z859⟩,⟨Z1649,Z7270,Z1649,Z1649⟩,Z2825,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4813 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1095 54),(R (R Z5740 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1937,(R Z7760 u28 28),Z1937,Z1937⟩,Z3376⟩,⟨⟨(R u71 Z333 71),(R Z4980 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1296,(R Z6847 u28 28),Z1296,Z1296⟩,Z2310,Z3614⟩,⟨⟨Z621,Z5339,Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z6995 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2620,Z3886⟩,⟨⟨Z908,Z5515,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z7360 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2955 121),Z4392⟩⟩,⟨⟨⟨Z141,(R (R Z4848 u76 76) u100 100),Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5846 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1984 7),Z3427⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z6883,Z1341,Z1341⟩,(R u126 (R u106 Z2391 106) 126),Z3653⟩,⟨⟨(R u7 Z719 7),Z5372,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R (R Z7072 u16 16) u28 28),Z1582,Z1582⟩,Z2655,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z958,(R Z5566 u112 112),Z958,Z958⟩,⟨(R Z1761 u100 100),(R (R Z7450 u16 16) u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4698 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1015 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1831,(R Z7589 u28 28),Z1831,Z1831⟩,Z3257⟩,⟨⟨Z270,(R Z4922 u78 78),Z270,Z270⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6749 u16 16),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2035,Z3498⟩,⟨⟨Z452,(R (R (R Z5255 u56 56) u100 100) u120 120),Z452,Z452⟩,⟨Z1390,(R Z6922 u28 28),Z1390,Z1390⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),Z3764⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5426,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7166,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u117 Z2757 117),Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4792 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),(R (R Z5692 u100 100) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),(R Z7734 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3337⟩,⟨⟨(R u71 Z320 71),(R Z4961 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z6810,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3564⟩,⟨⟨(R u107 Z538 107),Z5316,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1484,Z6965,Z1484,Z1484⟩,Z2576,Z3859⟩,⟨⟨(R Z887 u20 20),(R Z5486 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1653,(R Z7295 u16 16),Z1653,Z1653⟩,(R Z2850 u56 56),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1108,Z1108⟩,⟨Z1952,(R Z7768 u28 28),Z1952,Z1952⟩,Z3384⟩,⟨⟨(R u7 Z338 7),(R Z4990 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1315,Z6854,Z1315,Z1315⟩,(R (R Z2320 u46 46) u61 61),Z3619⟩,⟨⟨Z644,(R (R Z5349 u56 56) u120 120),Z644,Z644⟩,⟨Z1554,(R Z7000 u28 28),Z1554,Z1554⟩,Z2633,(R Z3996 u76 76)⟩,⟨⟨Z932,(R Z5521 u100 100),Z932,Z932⟩,⟨(R u65 Z1704 65),(R (R Z7413 u16 16) u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3018,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4858 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1992 7),Z3434⟩,⟨⟨(R u1 Z389 1),(R Z5046 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z6887,Z1368,Z1368⟩,Z2405,Z3665⟩,⟨⟨(R u7 Z725 7),Z5396,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,(R Z7080 u16 16),Z1586,Z1586⟩,Z2659,(R Z4068 u78 78)⟩,⟨⟨(R u84 Z999 84),(R Z5575 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1787 u43 43),(R Z7461 u16 16),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4543 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4640 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),(R Z5586 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 Z1802 107),(R Z7477 u16 16),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z3211⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2007 71),Z3446⟩,⟨⟨(R u1 Z402 1),(R (R Z5205 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,Z6892,Z1375,Z1375⟩,(R u107 Z2438 107),Z3696⟩,⟨⟨(R u71 Z742 71),Z5403,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,(R Z7118 u28 28),Z1595,Z1595⟩,Z2664,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4736 u76 76) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),(R (R Z5644 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1871,(R Z7595 u28 28),Z1871,Z1871⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1213 84),Z6777,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3506⟩,⟨⟨(R u106 Z486 106),(R (R Z5289 u56 56) u120 120),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1422 84),(R Z6939 u16 16),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2535 121),Z3799⟩,⟨⟨(R u65 Z840 65),Z5438,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,(R Z7200 u16 16),Z1638,Z1638⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4801 u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1077,Z1077⟩,⟨Z1924,(R Z7743 u28 28),Z1924,Z1924⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R Z4971 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z6829 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u107 Z2224 107) 108),Z3579⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z5326,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1497 u125 125),Z6976,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2602,Z3864⟩,⟨⟨(R u84 Z901 84),(R (R Z5500 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1658,(R Z7301 u16 16),Z1658,Z1658⟩,(R u117 Z2866 117),Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5825 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z7789,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3412⟩,⟨⟨(R u71 Z362 71),(R Z5007 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,Z6867,Z1322,Z1322⟩,(R (R Z2342 u105 105) u125 125),Z3641⟩,⟨⟨Z651,(R (R (R Z5360 u56 56) u100 100) u120 120),Z651,Z651⟩,⟨Z1560,Z7036,Z1560,Z1560⟩,Z2643,(R Z4026 u76 76)⟩,⟨⟨Z943,(R Z5535 u112 112),Z943,Z943⟩,⟨(R Z1738 u42 42),(R (R Z7434 u16 16) u28 28),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z3031 57),(R (R Z4457 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4666 u112 112) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z7506,Z1819,Z1819⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4892 u76 76) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6733 u16 16),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2016 71),Z3452⟩,⟨⟨(R u65 Z424 65),Z5221,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z6896,Z1379,Z1379⟩,Z2443,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R Z5409 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1602,(R Z7132 u28 28),Z1602,Z1602⟩,Z2669,Z4195⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4773 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5652 u124 124),Z1044,Z1044⟩,⟨(R Z1895 u53 53),(R Z7647 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z3318⟩,⟨⟨(R u7 Z304 7),(R Z4946 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1225 84),(R (R Z6783 u16 16) u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3522⟩,⟨⟨Z499,(R Z5301 u124 124),Z499,Z499⟩,⟨Z1447,Z6950,Z1447,Z1447⟩,(R u121 (R u117 Z2544 117) 121),Z3823⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1643,(R Z7252 u28 28),Z1643,Z1643⟩,(R u62 (R u54 Z2789 54) 62),Z4260⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5729 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1931,(R Z7753 u28 28),Z1931,Z1931⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R (R Z4977 u78 78) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z6843 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2235 107),Z3611⟩,⟨⟨Z609,Z5334,Z609,Z609⟩,⟨(R u126 Z1533 126),Z6990,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2612 u118 118) u122 122),Z3880⟩,⟨⟨(R u84 Z905 84),(R Z5508 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1672 1),(R Z7322 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4843 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z7825,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3422⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u122 122),Z6875,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2347 u105 105) u125 125),Z3647⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5367,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1579,Z7057,Z1579,Z1579⟩,Z2649,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u84 Z948 84),Z5541,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1756 106),(R (R Z7446 u16 16) u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u121 Z3057 121),(R (R (R Z4501 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4686 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1012 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1825,(R Z7568 u28 28),Z1825,Z1825⟩,Z3254⟩,⟨⟨Z267,(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),Z267,Z267⟩,⟨Z1182,Z6743,Z1182,Z1182⟩,(R u71 Z2022 71),Z3488⟩,⟨⟨Z440,Z5234,Z440,Z440⟩,⟨Z1386,(R Z6917 u16 16),Z1386,Z1386⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3760⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5419 u100 100),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1606,Z7153,Z1606,Z1606⟩,(R (R Z2691 u20 20) u56 56),Z4212⟩⟩,⟨⟨⟨Z35,(R Z4786 u76 76),Z35,Z35⟩,⟨Z1054,(R Z5686 u100 100),Z1054,Z1054⟩,⟨(R u117 Z1900 117),(R Z7692 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3325⟩,⟨⟨(R u7 Z317 7),(R Z4952 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z6788 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 (R u106 Z2175 106) 108),Z3547⟩,⟨⟨(R Z518 u43 43),(R (R Z5311 u56 56) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6959,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 (R u117 Z2551 117) 121),Z3833⟩,⟨⟨Z864,(R Z5462 u124 124),Z864,Z864⟩,⟨Z1650,Z7285,Z1650,Z1650⟩,Z2843,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4815 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5741 u124 124),Z1103,Z1103⟩,⟨(R u54 Z1940 54),(R Z7761 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3378⟩,⟨⟨Z334,(R Z4985 u78 78),Z334,Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6848,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2316 u46 46) u61 61),Z3615⟩,⟨⟨Z625,Z5341,Z625,Z625⟩,⟨(R u126 Z1544 126),(R Z6996 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2623,(R Z3895 u76 76)⟩,⟨⟨Z909,Z5516,Z909,Z909⟩,⟨(R u65 Z1695 65),Z7386,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2957 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨Z156,(R Z4853 u76 76),Z156,Z156⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1986 7),Z3428⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5040 u78 78) u112 112) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,Z2401,Z3656⟩,⟨⟨(R u7 Z720 7),Z5391,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,(R Z7073 u16 16),Z1583,Z1583⟩,Z2656,(R Z4054 u78 78)⟩,⟨⟨Z969,(R (R (R Z5569 u56 56) u112 112) u120 120),Z969,Z969⟩,⟨Z1765,(R (R Z7451 u16 16) u28 28),Z1765,Z1765⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4699 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z5635 u56 56) u112 112) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1834,(R Z7590 u28 28),Z1834,Z1834⟩,(R Z3258 u125 125)⟩,⟨⟨Z285,(R Z4923 u78 78),Z285,Z285⟩,⟨(R Z1206 u56 56),(R Z6754 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2041,Z3500⟩,⟨⟨Z457,(R (R Z5265 u56 56) u120 120),Z457,Z457⟩,⟨Z1391,Z6926,Z1391,Z1391⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z3776⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5428 u56 56) u120 120),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7173 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u117 Z2758 117),Z4232⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1064 117),(R Z5693 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R Z7736 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3339⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z6811,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 (R u107 Z2220 107) 108),Z3566⟩,⟨⟨(R Z540 u76 76),Z5319,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,Z6969,Z1485,Z1485⟩,(R u54 Z2579 54),Z3860⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1654,(R Z7296 u16 16),Z1654,Z1654⟩,(R u117 Z2862 117),Z4311⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4824 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5751 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1954,Z7769,Z1954,Z1954⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4995 u78 78) u100 100) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,Z6856,Z1316,Z1316⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨(R Z646 u78 78),(R Z5350 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1555,Z7016,Z1555,Z1555⟩,Z2634,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5526 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1706 u105 105),(R Z7416 u16 16),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u57 Z3019 57),(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4877 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5861 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1993 7),Z3437⟩,⟨⟨(R u1 Z392 1),(R Z5050 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z6888,Z1369,Z1369⟩,Z2411,Z3670⟩,⟨⟨(R u71 Z733 71),(R Z5397 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,Z7090,Z1588,Z1588⟩,Z2660,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u84 Z1000 84),Z5576,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1788,(R Z7463 u16 16),Z1788,Z1788⟩,(R u126 Z3202 126),(R Z4546 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25048 ok25048)
