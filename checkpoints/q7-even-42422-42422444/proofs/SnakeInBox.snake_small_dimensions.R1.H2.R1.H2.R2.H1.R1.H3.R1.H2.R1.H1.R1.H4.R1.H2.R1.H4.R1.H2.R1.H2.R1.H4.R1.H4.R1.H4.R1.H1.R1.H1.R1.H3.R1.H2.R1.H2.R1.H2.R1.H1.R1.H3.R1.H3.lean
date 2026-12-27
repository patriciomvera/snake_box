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
private def s39888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 8191246163922941165590) (lf 57349)) (node (lf 10773348923200854310916) (lf 1008926169741606923) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833759) (lf 7822284278442500816950) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355))) (node (node (lf 9731907717) (lf 3211615) (lf 8560145027595900534826) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 12482723864) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630151028807) (lf 12885491776) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 116557561364504) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 864793387331960860) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 837756402512576650) (lf 98965106786356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 134702523695130) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 855785094202769428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597573) (lf 3522871) (lf 891813891624452122) (lf 1597573)) (node (lf 125906229436549) (lf 15436144742) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 9150539923744552026166) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821457) (lf 7453151213295266594824) (lf 17248821457) (lf 17248821457))) (node (node (lf 95117487743109) (lf 3309935) (lf 882809992917844030) (lf 95117487743109)) (node (lf 3288703013) (lf 981901273039798296) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013707411) (lf 139646432641035) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 12885426204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 139653412798566) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 8560181039900245147660) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 864791193073483830) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8264961099116549947444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108007568218308758) (lf 134702523793446) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260681) (lf 7674737328758622568468) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 891813892295540772) (lf 1409392645)) (node (lf 127005875298467) (lf 116553869918232) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 7047258211) (lf 8781325793804024987656) (lf 7047258211) (lf 7047258211))) (node (node (lf 385031) (lf 3219847) (lf 1071965575314260038) (lf 385031)) (node (lf 3288719403) (lf 16643981336) (lf 3288719403) (lf 3288719403)) (node (lf 120410282221763) (lf 1026940568519524424) (lf 120410282221763) (lf 120410282221763)) (node (lf 15168258218) (lf 7231799293808627335180) (lf 15168258218) (lf 15168258218))) (node (node (lf 83418980840614172431630340) (lf 123151744991243) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 1144030862041055260) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912791199888) (lf 1103512759717183496) (lf 114912791199888) (lf 114912791199888)) (node (lf 9445854497302812360888) (lf 6125012668180596998164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946361873) (lf 1026922976333217803) (lf 1946361873) (lf 1946361873)) (node (lf 855786745484361882) (lf 8412580087702768582708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 1103509463866605616) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 6272631657866327261206) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 1071957877524906022) (lf 7231862348606289805445)) (node (lf 15637880997) (lf 981883680853491736) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943860034904068) (lf 8265123232001670463546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 7305676339897124077576) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 9328361496) (lf 8781587032269226901566) (lf 1433759)) (node (lf 16040452267) (lf 981883680853491740) (lf 16040452267) (lf 16040452267)) (node (lf 5436448781) (lf 9150593979034708475980) (lf 5436448781) (lf 5436448781)) (node (lf 17114718383) (lf 7010501415318493364236) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 954857684640038923) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957911) (lf 1144050653250650140) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1103478675661520916) (lf 14698569923) (lf 14698569923)) (node (lf 141304358756543) (lf 7674584206371291693076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 123154362794056) (lf 11208532131) (lf 11208532131)) (node (lf 96114251522628260181950494) (lf 8412724202890844700724) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 1103509465208782916) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 855785094336987158) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548869) (lf 3178801) (lf 7305649328194964455450) (lf 548869)) (node (lf 99517413499043) (lf 14630871130) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 105565330604086) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587343) (lf 828739306377019400) (lf 17114587343) (lf 17114587343))) (node (node (lf 221195) (lf 3440993) (lf 7674755355251759988778) (lf 221195)) (node (lf 12550774955) (lf 918839882200645656) (lf 12550774955) (lf 12550774955)) (node (lf 12027736546106405347334) (lf 9150503900445091135552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 7674737322161552801800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 123154362794008) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 981886979388424220) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 136354072559706) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 909828289194442764) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539877081226) (lf 954862086377865268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 8412697176895033917484) (lf 12416639157) (lf 12416639157)) (node (lf 2023647) (lf 1103475378200330276) (lf 2023647) (lf 2023647)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7305793443383040573466) (lf 1204363)) (node (lf 56628540203047) (lf 16643981319) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151792) (lf 123157516910646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778806339) (lf 8781316786604770230280) (lf 6778806339) (lf 6778806339))) (node (node (lf 774698310208405636) (lf 3391859) (lf 999903583229689918) (lf 774698310208405636)) (node (lf 103915460059301) (lf 14227767320) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532530700077023300) (lf 9150611986836148224064) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621361843598311496) (lf 7305577262904345001996) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14161207443) (lf 98959536390155) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 125351037042716) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040845519) (lf 1103464381204840456) (lf 16040845519) (lf 16040845519)) (node (lf 2089207) (lf 8781695091172493295628) (lf 2089207) (lf 2089207))) (node (node (lf 6375858207) (lf 981884780365135883) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559979) (lf 9371765743541136310324) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950549) (lf 1103503965637296166) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 8191264177221939052564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7674737337554715590692) (lf 4630683653)) (node (lf 11208532105) (lf 126450682527768) (lf 11208532105) (lf 11208532105)) (node (lf 14161633475) (lf 105565599039546) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 7453178234893030866952) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 1044957171689521246) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 819749693805658140) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 1144037459110920264) (lf 14698537163) (lf 14698537163)) (node (lf 630829) (lf 8191029985643268849676) (lf 630829) (lf 630829))) (node (node (lf 116558232961156) (lf 229387) (lf 116558232961156) (lf 116558232961156)) (node (lf 9002857884217955877012) (lf 14630469660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1103473177566429196) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7010456383720266088468) (lf 2007261) (lf 2007261))) (node (node (lf 6509797393) (lf 1144016568389681163) (lf 6509797393) (lf 6509797393)) (node (lf 12953559221) (lf 9371810779537410097204) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253867210) (lf 134703463465030) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3342673) (lf 7305793449980110340134) (lf 319495)) (node (lf 15637815433) (lf 12080021528) (lf 15637815433) (lf 15637815433)) (node (lf 125908377247941) (lf 123157785346106) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 855785093397463048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187857) (lf 98965106622488) (lf 8191246189211708604484) (lf 1187857)) (node (lf 1450033) (lf 12080021532) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 136353133035596) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 6272640659568023879692) (lf 974931) (lf 974931))) (node (node (lf 1677910025) (lf 1008900883859898412) (lf 1677910025) (lf 1677910025)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647124) (lf 1103496267847827476) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708850118878) (lf 7305658332095684329492) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11476983971) (lf 981896874993221643) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117051) (lf 126455917625396) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451359) (lf 1103503967784779846) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 7305658335394219212826) (lf 286739)) (node (lf 11611185285) (lf 15033491552) (lf 11611185285) (lf 11611185285)) (node (lf 4362592305) (lf 1144014369366540342) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 5682263782215928414216) (lf 6510338129) (lf 6510338129))) (node (node (lf 1269899) (lf 3359079) (lf 909828291610361904) (lf 1269899)) (node (lf 6862972516324592599178) (lf 12885426200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503843527) (lf 9150539929242110165056) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394278) (lf 8560226073697495678984) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 125353654517784) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1116994970222805020) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 126458870415456) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1071957875780075532) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 1026919677798285323) (lf 1946329101) (lf 1946329101)) (node (lf 12953526453) (lf 9150611975841031946284) (lf 12953526453) (lf 12953526453)) (node (lf 2023575) (lf 1103489671851704356) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3326271) (lf 8560181047596826542106) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1144050654123114616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294659) (lf 126456051843126) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 6493929528659879837704) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828891447050372) (lf 3375481) (lf 909834889216999492) (lf 918828891447050372)) (node (lf 103915728511117) (lf 14630469656) (lf 103915728511117) (lf 103915728511117)) (node (lf 50032947060803) (lf 136352327729216) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 8559955859918876213260) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1220629) (lf 9060286492) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 1117004865827602460) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553310987325458780586000) (lf 134702523547656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 6493929535256949604372) (lf 2023607) (lf 2023607))) (node (node (lf 12819095703) (lf 12214255627) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 8412553066105004310580) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1103490771766001706) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8781587009179482718228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 7305703377987562766374) (lf 11074084997)) (node (lf 15637815463) (lf 810742494416699416) (lf 15637815463) (lf 15637815463)) (node (lf 46734143692867) (lf 1026922976333332538) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909316706469) (lf 7010501413119470108680) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 100064618266635) (lf 8191237178713918963774) (lf 1433745)) (node (lf 7449468967) (lf 1026915279751708700) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 15435874376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493358686254) (lf 6272586616372495335436) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1237015) (lf 810742494416699403) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 15033171996) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1103490769752735756) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 7674539170375017906196) (lf 2089087) (lf 2089087))) (node (node (lf 6510092313) (lf 1008911878707740736) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 8043735278220454035508) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 134705745166440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3473749) (lf 8560181054193896308774) (lf 1368199)) (node (lf 1044931881714614408) (lf 864791188308672536) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026937276964839618) (lf 9371981919621785370682) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777123) (lf 999900281473581064) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5435957261) (lf 105557411430407) (lf 8560199086184591867974) (lf 5435957261)) (node (lf 1369121227842879504) (lf 864791188308672540) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301381) (lf 119860995244116) (lf 121510062301381) (lf 121510062301381)) (node (lf 1666396739890462770) (lf 8560036924712169029644) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738724379) (lf 11543085063) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 7084387488397454164012) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 1103473178237517846) (lf 14295916741) (lf 14295916741)) (node (lf 1148553160883421374) (lf 6494019607249497178132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15235113123) (lf 13690830859) (lf 15235113123) (lf 15235113123)) (node (lf 140200686117039) (lf 837769591081353270) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357382577569822) (lf 1103509465611436106) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 7453250302382673575962) (lf 1106053)) (node (lf 15369281669) (lf 15301640203) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389105) (lf 9150503894947532996662) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 828743704423596040) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217805837) (lf 3162479) (lf 7305793455477668479024) (lf 42334217805837)) (node (lf 3288703019) (lf 125351037042712) (lf 3288703019) (lf 3288703019)) (node (lf 40136939708425) (lf 119859653066816) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 136348502523928) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 954868679756480540) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 126459138850916) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 7674728317161321299980) (lf 8523800679) (lf 8523800679))) (node (node (lf 253975) (lf 1116991672963498036) (lf 253975) (lf 253975)) (node (lf 1116998273120780468) (lf 6863008549512073887796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577716423) (lf 1103503965503078436) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 7305793440084505690132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3440961) (lf 7453250307880231714852) (lf 872488965)) (node (lf 15503515811) (lf 102258473926680) (lf 15503515811) (lf 15503515811)) (node (lf 6644359235) (lf 9372062982216054931510) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 7453160220494521352200) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3473785) (lf 909835988728627270) (lf 647185)) (node (lf 846773498580123788) (lf 1144037459110920216) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500754599946) (lf 1117004865827602504) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 6124994649384040972300) (lf 15235375275) (lf 15235375275))) (node (node (lf 29139004465157) (lf 116557292929052) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 1026937269984591900) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573325) (lf 1103492968507588616) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 2080612377) (lf 954865381221548043) (lf 2080612377) (lf 2080612377)) (node (lf 855787295844221098) (lf 7527136372163099492404) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558295504352788506) (lf 1103489672657010736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 7231817313704694988822) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 909828290939273254) (lf 13221601413)) (node (lf 12416589989) (lf 837768490630152216) (lf 12416589989) (lf 12416589989)) (node (lf 55531042086981) (lf 9150503897146556252218) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 7305658325498614562824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 1105931) (lf 7674737351848366751806) (lf 1695883)) (node (lf 12819243183) (lf 837768490630152220) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7305604284502109274124) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256524826167014998022) (lf 837764098019508268) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503578646) (lf 1144039658134208540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 1103512759985618956) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 6272631656766815633428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10625756967207314849808) (lf 1116998268757737479) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 69823216705591) (lf 9150539922645040398388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1103509464806129726) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 7674611229068567592982) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 891813892698193962) (lf 9739988966106397196292)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 918839882200711232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777095) (lf 7305766411889671651336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 401425) (lf 112155286503435) (lf 401425) (lf 401425)) (node (lf 12953460911) (lf 1035927976698888220) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 126458065109076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 819754091852234763) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 9150449846254446313516) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803989) (lf 1103490770423824406) (lf 14832803989) (lf 14832803989)) (node (lf 17249018081) (lf 7674611227969055965204) (lf 17249018081) (lf 17249018081))) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866551) (lf 8486340043499488362550) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321375) (lf 1103509466953613406) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8560181045397803286550) (lf 90117)) (node (lf 11611185315) (lf 1026940568519524363) (lf 11611185315) (lf 11611185315)) (node (lf 7084410014100092207262) (lf 8265006136212335362102) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 6051162634893771505672) (lf 14967070879) (lf 14967070879))) (node (node (lf 79174032212100) (lf 3277151) (lf 7453376411968333201450) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 1116994970222805016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12027628456416746422278) (lf 1144019866924679232) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 7674728314962298044424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 119855827861528) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 102259413696540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 123159932829786) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 981871590588432522) (lf 918833285130780683) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651826838) (lf 9150503889449974857772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 1103490770692259866) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 882806691967041556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3359035) (lf 909828290133966874) (lf 1204359)) (node (lf 8412526040113556504708) (lf 15435874315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 9371900852629469298742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 7674512142180183867400) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112709673787525) (lf 3342703) (lf 891817192172601406) (lf 112709673787525)) (node (lf 3020201997) (lf 1008922871206674456) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 139647305891864) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1116998268757737500) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 139654620758136) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 8781541968785162420236) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 864791193341919286) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 8412535051706494795828) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843413) (lf 1103489671985922086) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 8191246162823429537812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7231979450987862016036) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 119852807454744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 8265006138411358617658) (lf 13624729795) (lf 13624729795)) (node (lf 6778806341) (lf 6272586614173472079880) (lf 6778806341) (lf 6778806341))) (node (node (lf 385055) (lf 3416479) (lf 936859785516154954) (lf 385055)) (node (lf 3288719399) (lf 17046683672) (lf 3288719399) (lf 3288719399)) (node (lf 13758980291) (lf 14630469704) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 7305586270103599759372) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117110136283283) (lf 125351036682251) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1008926169741606940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 1103463281961631756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 6272586620770541846548) (lf 2105589) (lf 2105589))) (node (node (lf 4362313753) (lf 12482723851) (lf 4362313753) (lf 4362313753)) (node (lf 12953559227) (lf 8486367063997741006900) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1103512762401538096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3211601) (lf 7231979452087373643814) (lf 1105927)) (node (lf 15637717129) (lf 1008905279020367896) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289283) (lf 119859250413626) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 7453250292487068925960) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 94567060045848) (lf 8560289153779092930622) (lf 1695903)) (node (lf 12819226791) (lf 1008905279020367900) (lf 12819226791) (lf 12819226791)) (node (lf 5167947789) (lf 125358016593996) (lf 5167947789) (lf 5167947789)) (node (lf 140203773452495) (lf 7453223273088327909388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003734659206) (lf 954857688331354156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 7822230229749414133804) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 134702523645972) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 8191093040436098662420) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11476967587) (lf 1105992) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405495) (lf 123157382692916) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 1103512763743715396) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 882806692101259286) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7453223280784909303834) (lf 155659)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588483047582) (lf 9150449851752004452406) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 7305541231908302716936) (lf 17114587295) (lf 17114587295))) (node (node (lf 352267) (lf 3490145) (lf 855785096081817648) (lf 352267)) (node (lf 11745452195) (lf 954868679756480536) (lf 11745452195) (lf 11745452195)) (node (lf 12027736546106338197510) (lf 8043735284817523802176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 936845489248239752) (lf 123151744958475) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959873587) (lf 1008908577555300380) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 139652607492186) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 936849886958714892) (lf 2007269) (lf 2007269))) (node (node (lf 1946378261) (lf 981883680853491723) (lf 1946378261) (lf 1946378261)) (node (lf 12953526455) (lf 119858310889516) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 1103478676735262756) (lf 1826967) (lf 1826967)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8560172040397571784730) (lf 1335435)) (node (lf 10846928735012479320070) (lf 16644104312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231119024) (lf 8486529194683838267446) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024067) (lf 5682272789415183171592) (lf 6913024067) (lf 6913024067))) (node (node (lf 918813498284261508) (lf 3424627) (lf 1044939579503476798) (lf 918813498284261508)) (node (lf 95119232770189) (lf 1117009263874179096) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532530700077006856) (lf 9371972915721065496640) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257893) (lf 7453151215494289850380) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 98965375057948) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 589852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 1103472077786349576) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 5682272796012252938260) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579287) (lf 1008906381149601846) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 16644833492) (lf 1103509463195516966) (lf 16644833492) (lf 16644833492)) (node (lf 3244301) (lf 8560199058696801173524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 15637733541) (lf 229400) (lf 15637733541) (lf 15637733541)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 8559982879317617229832) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187979) (lf 3441023) (lf 1071984267011932264) (lf 1187979)) (node (lf 4228243499) (lf 918828887084204060) (lf 4228243499) (lf 4228243499)) (node (lf 14698504387) (lf 1035953265466703944) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8559964867118130970636) (lf 1957999) (lf 1957999))) (node (node (lf 116560313360530) (lf 1138716) (lf 116560313360530) (lf 116560313360530)) (node (lf 9002857885867424645268) (lf 1117012562409111580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1103475376589717516) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 7231817312605183361044) (lf 2007229) (lf 2007229))) (node (node (lf 6510092317) (lf 1144016569262653498) (lf 6510092317) (lf 6510092317)) (node (lf 12953559213) (lf 1026919677798449204) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 134703731900490) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 7231871356900223533078) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3375445) (lf 7674728331454972461094) (lf 581639)) (node (lf 15637880969) (lf 1116991671687872536) (lf 15637880969) (lf 15637880969)) (node (lf 117111747289221) (lf 125356808634426) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 882806691161735176) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 98965375057944) (lf 8560181070686570725444) (lf 1140957193)) (node (lf 35737416622125) (lf 1116991671687872540) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 139651667968076) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899))) (node (node (lf 1677893641) (lf 1026915282100977708) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 1103503964429336596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708850118846) (lf 7674593213570546450452) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12013854883) (lf 1026932871938015243) (lf 12013854883) (lf 12013854883)) (node (lf 106115691372719) (lf 136351522422836) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 1103509465343000646) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 6494019610548032061466) (lf 548883)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028272) (lf 7822338321638029361206) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 6051198663690790535176) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1400971) (lf 3457383) (lf 1044936280431722544) (lf 1400971)) (node (lf 1417261) (lf 1116998268757737496) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 9371900858127027437632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 8781587002582412951560) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422724115) (lf 126452897726488) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 1144016568389681180) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 7231979437793722482700) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279038238836817932) (lf 12080021511) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184565) (lf 126455380754476) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967005383) (lf 1103490771363348516) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 7305766418486741418004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3350935) (lf 8560199061995336056858) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 94560953008152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730115) (lf 9371981917422762115126) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 828744803935240200) (lf 15369789603) (lf 15369789603))) (node (node (lf 139275) (lf 3408249) (lf 936856486981271620) (lf 139275)) (node (lf 103915460010125) (lf 1117012562409111576) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 139650862661696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 8781316788803793485836) (lf 16040878283) (lf 16040878283))) (node (node (lf 29139004497941) (lf 4832067595) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1144026463994478620) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396576851988690042896) (lf 1103486371437723656) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 1116992772475125814) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 102266661453876) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 1103503965905731626) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 8560289130689348747284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 855785095410728998) (lf 13221568645)) (node (lf 12416508041) (lf 954857684640038936) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 12482838586) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 7305649318299359805448) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695889) (lf 105562176487435) (lf 8560172060188781084734) (lf 1695889)) (node (lf 7449600047) (lf 11543085084) (lf 7449600047) (lf 7449600047)) (node (lf 5436448843) (lf 16643981384) (lf 5436448843) (lf 5436448843)) (node (lf 1648386740299874350) (lf 828747003226963980) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 30238247673875) (lf 810742500255236140) (lf 30238247673875) (lf 30238247673875)) (node (lf 65425170161687) (lf 1144037459110920220) (lf 65425170161687) (lf 65425170161687)) (node (lf 1745107) (lf 1103496267310956556) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 8191048004439824875540) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6510092305) (lf 1035933476472012864) (lf 6510092305) (lf 6510092305)) (node (lf 35738356244535) (lf 8412670159695316156468) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 134706147819630) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 8560036930209727168534) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3490133) (lf 828759099868315690) (lf 1630343)) (node (lf 1044936279761125512) (lf 1008906378532012056) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 954875284410613892) (lf 136351925076026) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643271) (lf 1044936277747367944) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 139273) (lf 105562176487448) (lf 8560226107782356140102) (lf 139273)) (node (lf 1369129474381430800) (lf 954863182198259740) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724033677) (lf 123159530176596) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 8781397853597086302220) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 11543085067) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 102266124582956) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 1103478675795738646) (lf 14295916693) (lf 14295916693)) (node (lf 17249067257) (lf 828755799856988180) (lf 17249067257) (lf 17249067257))) (node (node (lf 8338730055520019054755) (lf 1144026463994478603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200686117023) (lf 7822257256844736544822) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321435) (lf 1103512764146368586) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 8560145016600784257046) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7305703371390492999706) (lf 1138821)) (node (lf 99517413499013) (lf 15301959780) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 8412670160794827784246) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 7010429355525432049672) (lf 17248821471) (lf 17248821471))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 7453376415266868084784) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 589848) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 9150566950839874437184) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 136347495104523) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 981890277923356700) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 136354743648356) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 8560172032700990390284) (lf 8523800631) (lf 8523800631))) (node (node (lf 516127) (lf 1144013269854748683) (lf 516127) (lf 516127)) (node (lf 1531963) (lf 7084369478396991160372) (lf 1531963) (lf 1531963)) (node (lf 14966907031) (lf 1103509463061299236) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8560054952304818077732) (lf 1409359877)) (node (lf 12282355879) (lf 105557411463192) (lf 12282355879) (lf 12282355879)) (node (lf 13356277955) (lf 864793387868880954) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 7674521149379438624776) (lf 1859779) (lf 1859779))) (node (node (lf 253963) (lf 3506553) (lf 936857586492899398) (lf 253963)) (node (lf 846771849111306380) (lf 15301640216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455107) (lf 14227767368) (lf 113813212455107) (lf 113813212455107)) (node (lf 15973761226) (lf 6272568601973985820684) (lf 15973761226) (lf 15973761226))) (node (node (lf 46732801187861) (lf 116553869918219) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 1035944469373550620) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556881) (lf 1103496267042521096) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924200) (lf 8191029990041315360788) (lf 25233924200) (lf 25233924200))) (node (node (lf 4362330141) (lf 981886979388424203) (lf 4362330141) (lf 4362330141)) (node (lf 855787295844221082) (lf 7822284277342989189172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765570287405265141786) (lf 1103490772168654896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 7305604289999667413014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 936849888703545382) (lf 11074183301)) (node (lf 11879620745) (lf 864790088797028376) (lf 11879620745) (lf 11879620745)) (node (lf 97926090784102505085681668) (lf 116560715481146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867796758692) (lf 7674593206973476683784) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1302663) (lf 1879244807) (lf 8560181067388035842110) (lf 1302663)) (node (lf 16040468655) (lf 864790088797028380) (lf 16040468655) (lf 16040468655)) (node (lf 5167996941) (lf 119860458373196) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856673923078) (lf 918828887084204043) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512780695877238806) (lf 15435874332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 1103464382010146836) (lf 1794259) (lf 1794259)) (node (lf 141304358953199) (lf 6493992585651732906004) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2617548835) (lf 1116998270033264704) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9371900851529957670964) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1103490773510832196) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7231916392896497319958) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 999900283755282474) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 954865381221548056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026937276964839556) (lf 981890277923422272) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777063) (lf 7674701293364533772296) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 663569) (lf 112159514787864) (lf 663569) (lf 663569)) (node (lf 12953460909) (lf 12214255644) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769868) (lf 136353669906516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023651) (lf 7674611223571009454092) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 837768490630152203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 9371810775139363586092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1103496267982045206) (lf 14295802005) (lf 14295802005)) (node (lf 17249018049) (lf 7305703368091958116372) (lf 17249018049) (lf 17249018049))) (node (node (lf 29140078338053) (lf 14227767307) (lf 29140078338053) (lf 29140078338053)) (node (lf 140200551866543) (lf 102266795671606) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 1103512766159634536) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 8560172038198548529174) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 8560226081394077073430) (lf 155653)) (node (lf 12148056227) (lf 1026940571136852058) (lf 12148056227) (lf 12148056227)) (node (lf 9371810785588751548590) (lf 8412580088802280210486) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612367) (lf 6272523563778688778248) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1138699) (lf 3318163) (lf 7674737340853250474026) (lf 1138699)) (node (lf 11745468587) (lf 1144016568389681176) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 8560172030501967134728) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 119852807421963) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 125358956118106) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621706) (lf 954862086109429812) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 1103509462390210586) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1044936278955327514) (lf 1335431)) (node (lf 1368103) (lf 15436177510) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 119858981978166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3482023) (lf 909831590682116158) (lf 112711552868493)) (node (lf 97318390292645) (lf 1026937269984591896) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 7010429357724455305228) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10403111059) (lf 94567328481308) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 1144019866924613660) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 8560199054298754662412) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 918834384642424843) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 8486322028001467220020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040021) (lf 1103490771497566246) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8560145024297365651492) (lf 4630618117)) (node (lf 11879637157) (lf 123151744991256) (lf 11879637157) (lf 11879637157)) (node (lf 14161600707) (lf 8412580091001303466042) (lf 14161600707) (lf 14161600707)) (node (lf 7047258181) (lf 828747002958528520) (lf 7047258181) (lf 7047258181))) (node (node (lf 647199) (lf 3359103) (lf 999913478834339920) (lf 647199)) (node (lf 4228259887) (lf 1144050653250650136) (lf 4228259887) (lf 4228259887)) (node (lf 14698520779) (lf 1026943867054456904) (lf 14698520779) (lf 14698520779)) (node (lf 827469) (lf 7453160222693544607756) (lf 827469) (lf 827469))) (node (node (lf 117110136283269) (lf 125353654517788) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1026940568519524380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329751184) (lf 1103464381473275916) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105565) (lf 6493947549655459119124) (lf 2105565) (lf 2105565))) (node (node (lf 6509797401) (lf 12483387450) (lf 6509797401) (lf 6509797401)) (node (lf 12685107381) (lf 105565196386356) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 134702926594110) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3244369) (lf 7305766428382346068006) (lf 73735)) (node (lf 12416589961) (lf 1026919677798285336) (lf 12416589961) (lf 12416589961)) (node (lf 125907840311491) (lf 9371927876426256826426) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 828759097586614280) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695919) (lf 94567328481304) (lf 8781695118660283990078) (lf 1695919)) (node (lf 16040452263) (lf 1026919677798285340) (lf 16040452263) (lf 16040452263)) (node (lf 12248998395249496195084) (lf 9150611993433217990732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910037) (lf 981879282806915083) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 98967589650476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1103489670777962516) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 6494001592850987663380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013838499) (lf 1138760) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405487) (lf 9371954894725486215220) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 1103492972668338246) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 6272640667264605274138) (lf 286731)) (node (lf 125906229436579) (lf 1144034160575987723) (lf 125906229436579) (lf 125906229436579)) (node (lf 9371806279240076607646) (lf 1026920777310076982) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161129118) (lf 8559919828922833928200) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 614411) (lf 3514795) (lf 882806693846089776) (lf 614411)) (node (lf 12550791339) (lf 981890277923356696) (lf 12550791339) (lf 12550791339)) (node (lf 13893165251) (lf 8265096213702441074752) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 8560181037701221892104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 123154631229464) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1026922976333217820) (lf 3959840803) (lf 3959840803)) (node (lf 6375989323) (lf 125359358771296) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 999900281742016524) (lf 2007253) (lf 2007253))) (node (node (lf 1946378253) (lf 981883684142137396) (lf 1946378253) (lf 1946378253)) (node (lf 136902151184567) (lf 123156845821996) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 134702523777060) (lf 2023623) (lf 2023623)) (node (lf 3293443) (lf 1044936278552674324) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3244351) (lf 7453376403172240179226) (lf 1597579)) (node (lf 10847144907794593103878) (lf 16643981323) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 125356540198966) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504023779) (lf 6051207670890045292552) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 1071961177267748926) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 1144030862041055256) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 126456722931776) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7674512144379207122956) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161240211) (lf 102258473926667) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 1035940071326973980) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750412361) (lf 1103473177297993736) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 6051207677487115059220) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 1008906378532012043) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648939) (lf 7822257255745224917044) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 1103512761730449446) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8191291198819703324692) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 828755801064947750) (lf 9463472261)) (node (lf 12416589991) (lf 136347495137304) (lf 12416589991) (lf 12416589991)) (node (lf 8338874188302428700867) (lf 9371810782835944980538) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 6272631650169745866760) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187975) (lf 3539327) (lf 7305793463174249873470) (lf 1187975)) (node (lf 7449468971) (lf 954857684640038940) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 15301640264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 6051225687487578062860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 136347495137291) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 1026943867054456860) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 1103478675124649996) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 7305604288900155785236) (lf 1810621) (lf 1810621))) (node (node (lf 4362280977) (lf 105562176553024) (lf 4362280977) (lf 4362280977)) (node (lf 12685058221) (lf 12080185396) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 134704134553680) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3391829) (lf 7453376409769309945894) (lf 1122439)) (node (lf 828759099600830600) (lf 1144013269854748696) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840311429) (lf 9371972912422530613306) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 891813890416492552) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139277) (lf 100064886702104) (lf 8560226106682844512324) (lf 139277)) (node (lf 11215908654132681342992) (lf 1144013269854748700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849541) (lf 8265123246295321624660) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1026915279751708683) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531270608053633044) (lf 1103509461987557396) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708849987774) (lf 8191102047635353419796) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15235080355) (lf 1026932874555457612) (lf 15235080355) (lf 15235080355)) (node (lf 106115691372703) (lf 139650057355316) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664121374) (lf 1103512763877933126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195173) (lf 7231979443291280621590) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 828755800259641370) (lf 548899)) (node (lf 12148056197) (lf 1117015860944044043) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 8412634131997808754742) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321437) (lf 6124985639985762959368) (lf 15101321437) (lf 15101321437))) (node (node (lf 1663115) (lf 3228009) (lf 7305766433879904206896) (lf 1663115)) (node (lf 26941055131685) (lf 1144019866924613656) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 8560289124092278980616) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570207763) (lf 1105944) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 105557948629020) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 136354475212896) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7305766414088694906892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 12080021515) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 136350985551916) (lf 16711622837) (lf 16711622837)) (node (lf 14967005335) (lf 1103492970386636836) (lf 14967005335) (lf 14967005335)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 98959536390168) (lf 11745419427) (lf 11745419427)) (node (lf 5033746499) (lf 136351656640566) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 7231799291609604079624) (lf 1892579) (lf 1892579))) (node (node (lf 253969) (lf 3424633) (lf 1044942878038360132) (lf 253969)) (node (lf 846773498580123812) (lf 1026943867054456856) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175202411205714526218) (lf 9372062987713613070400) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 5682272791614206427148) (lf 16040878251) (lf 16040878251))) (node (node (lf 46731190542357) (lf 112155286536203) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 981901273039798300) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396644407632502292496) (lf 1103489669972656136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 7231799298206673846292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966841503) (lf 1144014370239397942) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 9371783757939645825076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1103509463463952426) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 6272586621870053474326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 882806693175001126) (lf 10000375941)) (node (lf 15637880999) (lf 11543085080) (lf 15637880999) (lf 15637880999)) (node (lf 55530505183301) (lf 1144016568389795898) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099005867797004484) (lf 828753600028393480) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1302667) (lf 123154362793995) (lf 8781532989073698357310) (lf 1302667)) (node (lf 11879702699) (lf 1144008871808172060) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 17046683720) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 7010456379322219577356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 30238650343447) (lf 819749693805658123) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 15301640220) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1103503963892465676) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 8559982885914686996500) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10625612833327407104016) (lf 12885426183) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 69823350956091) (lf 8486457135990288580660) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1103489673596534846) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 6494019608349008805910) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7305703380186586021930) (lf 1122313)) (node (lf 1044936280432230536) (lf 12214255640) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1026932878448541828) (lf 139650460008506) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643239) (lf 1071957875511640072) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473609) (lf 9060286488) (lf 8560289158177139441734) (lf 3288473609)) (node (lf 11879702701) (lf 1008906378532012060) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 125358553464916) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 828755799320117260) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 11543863340) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 9371783753541599313964) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 134702523662358) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067233) (lf 7305676346494193844244) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351717) (lf 1008922873824018516) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 8264979114614571089974) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 1103509466014089296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7453277323980437848090) (lf 1204357)) (node (lf 125906229502117) (lf 1117018061242564708) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 8486457137089800208438) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 7231790284410349322248) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000833945388945089052676) (lf 3260783) (lf 7674737344151785357360) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 139646433034264) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 9371927879724791709760) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 136348770959384) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1008911876090232860) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 139653278580836) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 778271) (lf 837769590141796363) (lf 778271) (lf 778271)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716375) (lf 1103512761596231716) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 8191237155624174780436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8560081973902582349860) (lf 2483101701)) (node (lf 15503581351) (lf 4832067608) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 7527136375461634375738) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 8191029983444245594120) (lf 1859747) (lf 1859747))) (node (node (lf 385035) (lf 3539321) (lf 999907981276201030) (lf 385035)) (node (lf 846773498580074636) (lf 1117018059967332376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 1117009263874179144) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973761194) (lf 6493929530858903093260) (lf 15973761194) (lf 15973761194))) (node (node (lf 46732801122309) (lf 116557561364508) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916265447573) (lf 14227767324) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329751244) (lf 1103503963624030216) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018041) (lf 8559964871516177481748) (lf 17249018041) (lf 17249018041))) (node (node (lf 4362330137) (lf 981886982677020730) (lf 4362330137) (lf 4362330137)) (node (lf 855787295844155546) (lf 8043645206227906461748) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350219) (lf 1103496269726875696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 7453178242589612261398) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 999900283486847014) (lf 13221666949)) (node (lf 15637815461) (lf 98960878764056) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 9150539925943575281722) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 9059926040) (lf 8560199081786545356862) (lf 1433735)) (node (lf 11745452199) (lf 98960878764060) (lf 11745452199) (lf 11745452199)) (node (lf 5436448837) (lf 8412724216084984234060) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 7674539165976971395084) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 918828891312324652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 16643981340) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 1103472078591655956) (lf 1728707) (lf 1728707)) (node (lf 141304358887647) (lf 828752501322055700) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2885984291) (lf 1144019866924613643) (lf 2885984291) (lf 2885984291)) (node (lf 96111964126363120197550110) (lf 8412697181293080428596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 1103496271069052996) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7305703369191469744150) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 1044936280029069354) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 1008908577555300376) (lf 32438613270563) (lf 32438613270563)) (node (lf 1630279) (lf 1008911876090298432) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 8560145008904202862600) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436219409) (lf 116557292929048) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1116992771199516700) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 139652204838996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 837768496066019380) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 11543314476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1103503964563554326) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 7453277320681902964756) (lf 17248821441) (lf 17248821441))) (node (node (lf 55528894341157) (lf 1117009265149542484) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 9150422830154240180278) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 5460866824533992112136) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 7453376400973216923670) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 8560289131788860375062) (lf 286725)) (node (lf 15369281699) (lf 14630469643) (lf 15369281699) (lf 15369281699)) (node (lf 9371810785588751548574) (lf 8486367065097252634678) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202699612319) (lf 6493884492663606050824) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 106507) (lf 3342687) (lf 8560181056392919564330) (lf 106507)) (node (lf 11611234467) (lf 105557948629016) (lf 11611234467) (lf 11611234467)) (node (lf 12027736542807803314182) (lf 112163071557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 8781532959386884407304) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 119856096296984) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 954865381221548060) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 891813890684928012) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981886983751221386) (lf 954862082686615563) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827015) (lf 1103473179177041956) (lf 1827015) (lf 1827015)) (node (lf 3227907) (lf 909828289731313684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3440955) (lf 8560145018799807512602) (lf 1597575)) (node (lf 56628540137507) (lf 1117019160485757030) (lf 56628540137507) (lf 56628540137507)) (node (lf 1153027620231151800) (lf 9371927874227233570870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 8559955857719852957704) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3359091) (lf 936853188446388286) (lf 112711552835717)) (node (lf 97318390292621) (lf 1035944469373550616) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 125357211287616) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 7231790286609372577804) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013723795) (lf 98965106622492) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 123151745351708) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040714439) (lf 1103463281693196296) (lf 16040714439) (lf 16040714439)) (node (lf 17114783975) (lf 8560226075896518934540) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596055) (lf 954863182198259723) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 100067638165556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2040033) (lf 1103496269055787046) (lf 2040033) (lf 2040033)) (node (lf 3178765) (lf 7674755343157132083220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7453376408669798318116) (lf 2483200005)) (node (lf 12416508069) (lf 125351036682264) (lf 12416508069) (lf 12416508069)) (node (lf 15235342531) (lf 8486367067296275890234) (lf 15235342531) (lf 15235342531)) (node (lf 7047258149) (lf 7305604282303086018568) (lf 7047258149) (lf 7047258149))) (node (node (lf 647215) (lf 3383707) (lf 1044949475108126800) (lf 647215)) (node (lf 7449485359) (lf 810742494416699420) (lf 7449485359) (lf 7449485359)) (node (lf 13893198019) (lf 15033172040) (lf 13893198019) (lf 13893198019)) (node (lf 827437) (lf 7674521151578461880332) (lf 827437) (lf 827437))) (node (node (lf 98966046916740) (lf 1105948) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 1035947767908483100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734800) (lf 1103472078054785036) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105533) (lf 828747003763834900) (lf 2105533) (lf 2105533))) (node (node (lf 4362313745) (lf 1116994971498381370) (lf 4362313745) (lf 4362313745)) (node (lf 12685107373) (lf 9150449850652492824628) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 134703329247300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 8191093041535610290198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3260753) (lf 8560145025396877279270) (lf 188423)) (node (lf 15637881009) (lf 1035926877187244056) (lf 15637881009) (lf 15637881009)) (node (lf 125908377182403) (lf 8412724206189379584058) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 98959536357383) (lf 7674737355146901635140) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1035926877187244060) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 126457528238156) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712428351662) (lf 8781388846397831544844) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13745439023113) (lf 981879286095626284) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 6863008545114027376684) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681647172) (lf 1103490770289606676) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 828753600833699860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235063971) (lf 954875276826345483) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405471) (lf 125356405981236) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1103496271203270726) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 936849887629803542) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 828753601236353050) (lf 548875)) (node (lf 12148121765) (lf 1035951068658057312) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 12214403126) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3391845) (lf 891813893100847152) (lf 1155211)) (node (lf 12550758563) (lf 1026926274868150296) (lf 12550758563) (lf 12550758563)) (node (lf 15503777987) (lf 116561118134336) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 8560199052099731406856) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 125353386082328) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 12482723868) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 1044936278015803404) (lf 2007221) (lf 2007221))) (node (node (lf 15944730714125) (lf 1008905281637974068) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 125355869110316) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 1103486373316771876) (lf 1630359) (lf 1630359)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3309887) (lf 7674737332057157451802) (lf 1335443)) (node (lf 10847144912192639614982) (lf 16644137080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 9371972910223507357750) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 6124994647185017716744) (lf 1876195) (lf 1876195))) (node (node (lf 918828891648401546) (lf 3252619) (lf 891820490707484740) (lf 918828891648401546)) (node (lf 97318390243469) (lf 1035947767908483096) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 9371981922920320254016) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 8191020978444014092300) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 102263909990428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 13690830876) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750395977) (lf 1103478674856214536) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 6124994653782087483412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 1026920777309929483) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905947) (lf 1103478677137915946) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 8560226080294565445652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 828759099599880230) (lf 10000343173)) (node (lf 11879637129) (lf 139646432673816) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 1008908577555415098) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 6493992579054663139336) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302673) (lf 9059893259) (lf 7674728344649111994430) (lf 1302673)) (node (lf 4228243495) (lf 981879282806915100) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 1117018059967332424) (lf 1679437) (lf 1679437)) (node (lf 1648386740300070958) (lf 6125012663782550487052) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 116560313360516) (lf 136348770959388) (lf 116560313360516) (lf 116560313360516)) (node (lf 30239992635415) (lf 1035951066443415580) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 134702523580428) (lf 5704933395) (lf 5704933395)) (node (lf 140753864720572) (lf 7453178241490100633620) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6509764625) (lf 954868683179196480) (lf 6509764625) (lf 6509764625)) (node (lf 864795044787683500) (lf 112162266251316) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 990912328639266970) (lf 134705074077790) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3424597) (lf 7674737338654227218470) (lf 1237127)) (node (lf 1044936280432230564) (lf 837769590141796376) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377182341) (lf 126456320278586) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 936849886690279432) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473613) (lf 102263909990424) (lf 8191264204709729747014) (lf 3288473613)) (node (lf 1369129474381430828) (lf 837769590141796380) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 112713566560397) (lf 8412697198885266473044) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 1026915282369413164) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 9371765739143089799212) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 1103472078725873686) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061708313116862) (lf 8560036929110215540756) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12013887651) (lf 13691314252) (lf 12013887651) (lf 12013887651)) (node (lf 140200686117047) (lf 7084387493895012302902) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357932668928030) (lf 1103496271471706186) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 7305766419586253045782) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7305676349792728727578) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 15301927012) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421873) (lf 112162400469046) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 6493920521460625080328) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 3309929) (lf 8560145030894435418160) (lf 1155085)) (node (lf 26941055131661) (lf 123151745351704) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 8412697187890150195264) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 5534689831825006821388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 196619) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 918839882200645660) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 139653010145376) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8560145011103226118156) (lf 8121147447) (lf 8121147447))) (node (node (lf 253979) (lf 12080734260) (lf 253979) (lf 253979)) (node (lf 16711688377) (lf 139649520484396) (lf 16711688377) (lf 16711688377)) (node (lf 14161600663) (lf 1103496268921569316) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 8560145015501272629268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7305658340891777351716) (lf 1089541)) (node (lf 12282290339) (lf 100059182235672) (lf 12282290339) (lf 12282290339)) (node (lf 5570617411) (lf 139650191573046) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 7305586267904576503816) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3449251) (lf 1071964475802632260) (lf 385041)) (node (lf 792728653582860428) (lf 15033171992) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175256455500821782538) (lf 13690830920) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 6051207673089068548108) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801155093) (lf 116553869918215) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 1008922871206674460) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396644407632502259728) (lf 1103490769484300296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 7305586274501646270484) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 999903581552459926) (lf 918836583665713163) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 102816351084699) (lf 864790089333997620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 134702523875376) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 828747003898052630) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 891813892429758502) (lf 11074117765)) (node (lf 15637733513) (lf 819754091852234776) (lf 15637733513) (lf 15637733513)) (node (lf 55531042054213) (lf 112162668904506) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 7231871349203642138632) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1433739) (lf 126452897726475) (lf 7453376422963449479230) (lf 1433739)) (node (lf 11879702695) (lf 819754091852234780) (lf 11879702695) (lf 11879702695)) (node (lf 5167996997) (lf 116561923440716) (lf 5167996997) (lf 5167996997)) (node (lf 13503584176538181550126) (lf 7231817308207136849932) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84022336846697872777953286) (lf 819749699509993516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1117018059967332380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 6125057704176870785044) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10625756948515482959888) (lf 12885426187) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 69823350956087) (lf 116560312827956) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1103490773108179006) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 8560081977201117233194) (lf 40133852209157)) (node (lf 1044936280432214152) (lf 1144014369366392856) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1026937276495052932) (lf 9372062984415078187066) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726957799) (lf 7231979435594699227144) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957257) (lf 112159246352408) (lf 8560289163674697580624) (lf 5435957257)) (node (lf 106114751783085) (lf 1026920777309929500) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989769924) (lf 9150611997831264501844) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007251) (lf 7305676342096147333132) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 1103489670912180246) (lf 14832804037) (lf 14832804037)) (node (lf 17249067201) (lf 7453250299084138692628) (lf 17249067201) (lf 17249067201))) (node (node (lf 29140078338083) (lf 1026937269984591883) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911309471) (lf 8412553067204515938358) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114603743) (lf 1103512764549021776) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 882806692369694746) (lf 1335429)) (node (lf 125905692565637) (lf 1144039658134208523) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 116560447045686) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305041) (lf 7305577260705321746440) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 8560199074089963962416) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 13690830872) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 8412724209487914467392) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 139647037456408) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026926274868150300) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 136354877866086) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7674737324360576057356) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595991) (lf 837769595577647158) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 8043600170231632674868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577519767) (lf 1103478676869480486) (lf 16577519767) (lf 16577519767)) (node (lf 3227913) (lf 7453376399873705295892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 855785095276511268) (lf 4630585349)) (node (lf 15503646887) (lf 112155286536216) (lf 15503646887) (lf 15503646887)) (node (lf 14161584323) (lf 7822284280641524072506) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 8559964864919107715080) (lf 1876069) (lf 1876069))) (node (node (lf 647179) (lf 3187075) (lf 1044943977549987910) (lf 647179)) (node (lf 1433647) (lf 15435874328) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 1008926169741606984) (lf 13893214411) (lf 13893214411)) (node (lf 15973564586) (lf 828744804203675660) (lf 15973564586) (lf 15973564586))) (node (node (lf 83418980732527781374738436) (lf 119852807454731) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1117009263874179100) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322190992) (lf 1103509461182251016) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712016057) (lf 6051225691885624573972) (lf 16712016057) (lf 16712016057))) (node (node (lf 6510092319) (lf 1008908580441292858) (lf 6510092319) (lf 6510092319)) (node (lf 846779546229620890) (lf 8265006135112823734324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 1103503966308384816) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 8191048005539336503318) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 1044936279760633894) (lf 13221798021)) (node (lf 12416491657) (lf 918833285130780696) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 9371900854828492554298) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 828755799051681800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 1879244811) (lf 8560226103384309628990) (lf 1695879)) (node (lf 12819226795) (lf 918833285130780700) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 6272631652368769122316) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159251) (lf 954857688062918700) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 17046683676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 1103473178103300116) (lf 1728659) (lf 1728659)) (node (lf 141304358887615) (lf 7305649324896429572116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2886000675) (lf 1144019867797536832) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608588390430) (lf 119858847760436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008927827197329612) (lf 1103503967650562116) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440925) (lf 7674638250666331865110) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143287027277830) (lf 3162463) (lf 7231979454286396899370) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 1026922976333217816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56629748359235) (lf 1026926274868215872) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 8781505937789120135176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940489) (lf 116553869885451) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1144014369366392860) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989720716) (lf 9372062998708729348180) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023603) (lf 7305703363693911605260) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 864790093561856052) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 1116987273641525292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1103509462121775126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1157564758855778496) (lf 7674638249566820237332) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10773132750418740527108) (lf 1144030862041055243) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551833775) (lf 864791188845625398) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 5534653800828964536328) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 7674737329858134196246) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p39888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e28e5d1cb019146a616491a8a4d704248e65269908e21564608854a39b024c16a80e68f67019406487b3117e1e6c03e8007247d212606491cd02b11ede06487b30f6e22fc457879b109201ec0048482a4c303243d987b7117e22bc3cd884924c2120a933c3750819499603882d701cd498e2518530a4bb0684044925ca4c3002403e525f86a246ca92ec11724b70d448fe52598072027a92bc79f1005495607a850b248549462818065086a4942929c06524a31274242524f81ea14443319242a49b218429947bd8f7a03221f0c75307c1492e06487b3117e1e6c03e52498af616aa923c06502d20562922c79f10c9490e24f878980ca1e22920c7b30191468e8d182f2a47f46ac11648a9918622a4378523b80ca48ea91ec79f101901fe032807ea47700f403c523982d203cc16191b2a46f01948e1523580ca00fc252807aa467104417951d78c2214da8d9c06523ae22143fd822b0022001c8d951d780ca1e8c3e591d6a397472c11852318f8e1f4a8dbc017019246dc3c24807910a201a3ebc1a101121f5a917c11d2411213e419884e8faf0f740bb882f110a1f5a8e4d1c901911ed63da80c8a37303248dc8176a45b47fc0ea522b8f3e1eaa914c2d9081109fe045827ea44f0f542095225919220964618824a4471f1c3f44805913e20128f6c86910661ec2157c08f02020abc8f6478f8f1e21a23c6c8850f1946562a591948f2b1e5443952218e261cda90fc8c910f3230c43c48b5916e22d23ddc7bb019121b6461886ca29b0594194483586120ca23ffc7ff229a0bb2411c413106a208a90ed181064d486e1848326a43306b42065217903620f445e9102a42b1c4c909c81b107a22f439c521186160f641d048c5918e23148c3520f8742208c46388b10e6d483628e80e6a41714a4306479181fe1e428cfc0cf01aa467a904c06f03620d940b151fb861247ea903c281240b03248db8800a40722fc3ff52018192472c8d447f7915e1fda8ffc7e90f3f22bc3cf51ef80d247ba8fec067019247340ae51fb864e47e68b883a0a3ef231c41151f581c610328f9d1810e6d47c6400880b05e147be01d8078a30b461439b47a991821ea28d2d1a505e147b602b80a8a3b7022c03481df23b60a048f5c7f523d3230440051cba3961fda8f3c06923b547960cb818d019202748e4c7b3117e1e9a3f9c0ef053e0bc23c8c08f009a02a23c7c0c90f221ef23c1c7f30ff61e0c3c7879b109a47228f1c7b701911e2606487b30f6e1e0c3c4879b109247268e4807ca3c322bc42451df8ff6221442651dd90220bc28edc1df0459476621a848aa3af01e40028156a3ab026c17691d38f52202e460880aa3a3025428b80e6a39f473406447c7915e1f1a8e6c7c7239722bc3db48118f1e20428e4c0090909471e047919e8f8722fc3e151c580ce00f40798169238701e48d0c0c923421e6a8e0c89f0fa946be8d787f2a37f067c0ab51bd917e1fca3e8c8c10fa1211645f8844a37703248dcc7d1236f23043da48598faa227c42c47e58fca075a0c2c091030946d608e81628f931f2444f87f8a367055c03c91b18f8646be45f879a8f7f23043df51ad8f1e1fea8d5c7fb01921e3c3dd4189812206228d4c1df045506260928188a34f0bb48d2c0c9234720248d0c8bf0f65467e02a80a8a33b033c068840ca337442439a510d842e4552410c0910311101e389910c880b101c07084048f2f1e5c4105199865245c68b88822a32f07ac0f68706a32b15a48c9c8730e721e563ca88baa3231e648ba518f8e26461c3ccc799118946361d086ef0b69462e38a86a10e69462643983090f2a206419451878e261d628b4d16910454616194918191662056461881490731c3c8c04793916a1e4c41c84128f331e644588738a3070ba42095181861e0d128bfc131065145f63778328a2f71c4c39c5179a27200d241ac799106945de4378568a2eb1c6c3ac481d918e20728b9c8c522e3231c409516f860e0ca28b6c5d70e9d22ae45586f090df22dc437516b825a04ac3834877918e21da8b4c8c711612b460b88ad0a2cf1e4c40f8358a2cb1f7c40bc8b7102d458e16f82909113175c26284f68a8f184c45a88b7111114f629e80d30a8d19563858654a2c31dcc3a0515f8e360f5c1ab515d803a00c423942a983c60aa4148515b87d20eea8acc59b0b2604ba8abc3390242051a30ec4430c394556387839107920d0a8a9cce319d21a74673515185e2453e3f9914d917e20228a5c3c7077d45263bb914787961d3a8a2c0730e5a124a8a1c84b2283227c3e4513f892619cc33e8706a27b0f141888342a277036406f8034a27307940f38706a26f1cfc2d551358a52039a899c5db09f544c62818534a25f01b4041487f917e21fa896c11d029144ae2ed84fe96f32de41e38c4aa253146c2a2512785b61b9a30ec0950a3e133230bc61d0c2e1d3a892c51b0a8a033c3064221812a10f411051238a324486039843b0925447e28c8544a23b01b428c8492a23701b408380828443139c28b84cc841b08841068034a23307a4148488f9186223a88bc6f7222b176c3a751138bce16ec2878754a2231a2c87c510f8e261a5434c869b0d96443639b910b8eae44264589107918e2312882c12d0305440e38b8738a203155c2ac8034a1ff1ce487ec6eb064d43ee18583d3073d43e60f482dd0485) (ReplayFast.packedGroup 6 0x77c032808b007647bc087879b0f3a1e048de92030f7e46a48f382830e3a0d3c1a8862b23f60e840a088270a9a22629a6c55b0ba617cc2e4534b81e2011426f809ea69306040c2812d0b914d1e14a934583ba47c29a1c52708994d0628d92c8a52318f4948533f8d021a1c383533d8e1e1d3a99dd1e7073a4ce699887f4a66f0b641815335888e11143835333909e120a902c08b05960e749025331a3d20a0a997c105265b013c89751afa35e08b2995c351021e46a43e48156a653110423953278a32124a992c7c702b14c8e2a585b2a643076c91d91af04554c7e37d8740a63b0c3c1a1531b8a0e22328e3c101238d4c6603781b101cd4c5e20f874ea62b1ca43ba85f70ed94c4e01c84a309be01ec915809ca62306cc0b1530f85b60c0a3f2c7c30fc94c36317865485630ac418152c18592077c045806923c61eec3fb880725814c2e075803900f14c263bb876aa60f17743a7530587ce039a981c2d9036a49f289ac1b5226949760ee828124ba0802980c1d70fd6005a97fc105225d4bf60a4814f02420d0a97dc6e725f318d436052f78862120a97ac8330ff94a4e0d8806f25254bce0eb809d25e31ea43f352ef888211da916c039031a48b2976c22d002a1212971c52925c54bae1bc83710e0d44d61739134a5d318bc36047c18f821eaa973c6350d2942e62c790b8a5cb183c2a251ffa3fe075a971c76725994b86184839ea5bf01e496ec79b0f86229a96dc4df01394b6678e86631e494b5e1938815106e104a96ac1592282005a20dc41b0e9d4b4e21d8472a5a300cc23a52cf8e121d3a8a8c2c30cc24544116524d911a4932966c2e70dcd4b2e0178222a59318642a252c786220c7c0a352c582b248c40bc52b1a562100a961c6c10c5e18f411152c184560a0c1a692bf8736100a95ec29301514aee89c8222a573149c890529981ea0b0414a9298a56f1c3c3848398a56b1e2c40952b380a244ba958c2e70ed14abe3948768a55b06c48da52ab8a4e039a8f8c2c123e20a02954c76705ce102a953c65308ed46fe3e191bea54b0e6c2078402a547001c950c79f00f14a7e08184f301594a76329929b887611da94cc1dd007a0a0492b80788fff022c14a81dd0ffd1106220843f0e0d4a260d1888ca50301e48d891bea4f30b9c3af840aa4db1dd439485f70ed1498e40e8812a4bb1fbc401525981de010c14f91d4a4ab1fe48a0815ca4a705a48df524f820602a21c1c73106f90dee1bd86ff070549068ef8484a47f045c0ae47ff85821ffa8eac08723a948e60439278a3cb01a491f51cb80d2472a8edc0ed23c944fe039913ea3b3023492a51d78586493a3c1c06b0f0547160cc91c4918f03dc93148c38a0e475a460c2c5246522fe046926c916f0b3c92e48af8a1a4762456c199251122ae0399280914f066492348a5833248e2451c50524a522860439258913f0b248ed407d80ca01f203cc06500f101ee032807a845701a4115409f810e027a140c08b050105e6044817882f702240bd448780d6121a242c06b0909026e043809a896b023425a448380d6120a245c06b091512260358488845f01a4117423380d208ca118c06904610576033815c82b3019c0ac415b80ce056a0abc06702ad12ce04684b2896f023425b409d810e0272141c08b050512e604684b8913322dc455481f916e207a42ec8c310b91f7646187dc8f0f22bc3c34895915e22523f7c8af0fdd1f0645787c0911b22fc9204781917e1e02429c8bf113120f645f8852907720f441d482b907a20aa40dc83d10351f8e41e87e291172234445487d911a21f2439c88d10e51f8644687e091272294449485f914a217a428c8a510a11e2e463878a9123231c44848339066228a443c833110d21a64198868908720cc4214885910a228244bc885112d1fc644287f09107227c44147eb913e1faa3c2c8c10f09210646088408fdb23043f646f1915a1bc23c5c8a70de1005e3c580168f0f1e1c00b47858f0a005a3c0c781002d48b6079806524594a5e1ce81a105960f728d4c069235146fe08b8067237d05de0cb8176a2c7024c8b151618e1245828abc05b22ad0aa604982a8899b025426640b1811e02c2056c08f0159195e3858656868f1c3c1a343498e1e0d22888c0712221090e03882428523024c148511981264462249c0730925058e03781628157023c05540a9811e02a2057c08f015d196e385865a8cb31c2c32c457f8e1a15fa1a2c70f06890d2e387834a86871c3c1a147418e121d02882c0912209060e0488182830302440c041878122061a89ec70f227943e603890f8a52b1dd43a7529385ce48323ffc7ff050148b69168078a36b01bc8da4177811204440c58176a52318ec01a528f8efe1d3a8f7c0f523dd202e16280f908220bb2400c80b10014a36026912e8107013403680ff01054a2e0118031092520be30688058ab6173a3eac8050fa910ae442882e884710ac3a3842290b720cc42d47cf917e1f3a3fdc08701de0a7c021809a8f1b005c3c687faa513043c0b28156a50f02440d7927ca40b481414151a380a6446a064d1a3019108b6034822c8f731ee40645285819e036c041528380d20d448e55281821249fe28c80e6a4fb042493dc51b01cd49e68e4809ea4ef2bbc1eb8b00a4eb0be40735273811647f2938c8450f3549be3e88846a447488c0ec526d886a)) (q (ReplayFast.packedGroup 6 0x24c97448e592ae23944b1830b0e2e2442492cf47031a3a8a488c09501261ce4459891112ba249445486250d81249604a80910a92152c9b8896691cb168c49288e5038a25a24a9c8b3102a20d2257c91112b904e61cb89fd02722714a2b89570722254c472830b095e24924a2c47709f9244604a8093122124be909832892231b14974896e91f726d4a25839d1e5523ae1e5946089630c1c099832882730e5c4fe8139133e0e44477897d060e24bc257c133242e0ca213ec6d5110a1eea09cc09501262514014801b0722051c1499441012a023c049802b012226d409c8f4503223ad40b288eb25d2088c48881fd1d9904e61c8813902e251144c681710052006c0a38293012a023c049802b120e4ba40998223140a07f413dc18d1d3504e6014801b028e26d413e827b2882035c06a8095011e024c0488139073a05c4a1e86bf0d8210343b387010ba2282209cc0290036051c4da8095011e02140488f45120217642ee81911db63ad49fe80670332059448688fb11d6072409c84af1256241a257c4af096246da7a2c08f01223a6414b829b1e8a096479f4f4187b2101a795c08f01223caca254a319166205490d4a0b812a02442fa85cc936b26d40c689b5011e024c0c58e9e93db025404986c713d926262a585689257025404885d528b92406495898911d604ec4804989826a04cc4c4492b91c224ac09b893c93fb271c4d98f41129e05c4505946b0baa27f4a2f830b012a024409d83291026441ca29855b146217441ec9458a8d7271c7a0894f02e2511450554698a9604dca33c56928cb0ca4a31c81b10e93d067a0894ea8c3023c04982b8a8bb15542e74f43811e024c15d4f419e82517404780290036024c0488391123a051c4cc81331d323cfc14d8f42a8bb023c014801b0126024412c8391123a051c4cc81331d323d1414b8f429e8325dc047809328ba25dc1e5808f0126096415c4f2b9e820d4479581911d69517e1c88998a8bb0bec15b545b8eee1db2338c6710e0d513e1e6944ea8b317848ba4f41811e02447a081911d9d515e1e5808f012651424efc09501264ba43638a1a936b023c04980911da206447a149a393be26d41ea89a293bf0f4c1ec89dea6d7142c9b554558126023c3a69450928b4ba4363894493db4ba44f65453812a02442ad86010ba1514617d82b8a89f083c15d544b811e024476ad43d1da9459e38b944a9197459c46547978f2e0d62a26c08f01223b4c0c88f46a8970d6439c87978f2e22f29d7c70f275d51262a284faa88f178c2da5445812a024440254438d961afaa20c02901aa058a76ec19103163b72a1fc3cb27b93d263a6842c9dab3d240c88ed4a87b062c0c68ea4937b178c4de543ba362055aa1cc1ef03e21c1aa1bc08b05821eeaa1ac50b086a122c934d269097150ce28784350cce122aa18c667091150be08b8848a85b0234286888ca8570b3c0d491e2815b040415380aca85306b4a13c3b50301509611085cb0aee187c2d5542385aa0a94a10c1e30521507e08b819f23f950763518cd0a8371a8434e8ccc918b23144585419a1f209c2a0bd3ff01ce02441df541589aa13447535359a6b2120aa09c5270ed15046282849d26cf4d9c244540f8b0e111c3b486810925503601c84d50139502e2d884b2a813016c0a654078d16090aa02c7790e9d500e2d2814ca8034a843d553ff81260b7c07353fd821e045c74c484980ce212292bd25704fd4fee0ef827ea7f3017c01a53f78806101417385f727eb1dd43b453f38c6e4fc63978706a7df0bfc1e580a50571200616082ed100209fa9f6c2c103ba0a5414053eb8a26197c24253e9a3a60bc223dc51f08f5473e0cc91cf02b54f9e0d683b505be100a9f2c5a308e54f8e1f18317077146461ec9190a7c30b6420653df8a52449a9eec2fb08594f6e1078342a7b317643a753d78e2646529eac55b0b95053e08f81808297053c00e814aa7a70b7c20553d185c20aa223dc443092511c6238802108f54f3e08180aca79b016427793cb887a11ca9e4c7030cb14f1e262934ca78b0c441df53c390da159a9e0c5550afd4efe1ea83a2a77b08741a453b38bae1c4c31784c50b924ecc35d53bb88d215fa9dcc7310b414ede398837ea76b0f2410b834aa7671b2c2f08754a7630c1c1eb8358a75f0f243a753ad861e0d1a9d5c5e1230d4ea62348658a74f209c40b8834a74b0a248a553a38bc2172a9d0c86f104d4e7e31786baa73b175c26285c8a73718cc01a5177811202349bc854b22ee21ea9ccc2df08114e5e1078348a72b18cc3188034a7271bac39c53918aaa17229c7c70b0e9d4e361e3874ea7171f849c4c13b03254e1e10b8342a70b0a2435e53838c5e195a9c0c28907714dfe18483a4a6fb0bec212537b916a1ce29bcc54b0b71486616f83b524314dde3948770a6eb01a442691e1235a478c006822ca6e70234287888ca6e3175c2e7536f80b202aa9b6c7a9108d4dae21a849f26d312149b3d27100f94d9603388af228605729b1c7c30f4d4d860c8809a87bb0b1420883dca6bf00fc07a84a500f94d7631a86baa6b70b1420887bb08560f729acd27100f54d5e2e985db030600740555355809a02aa9a9c02303054d462ff855b0b914d3e0d5812503014bc62e19104a533197c368489981364bc40eb462b8356058a2a6c1a506a2055a0a0d2990592) (q (ReplayFast.packedGroup 6 0x66474b54bf8072470aa5ec1691fc552ee2528499217d52e685d94b7893242ca953c02700324a9aa5ac00f091552ce83c8297211d52c601c940101391f060c887c09db306440c58ed8a95f1f0c0ab54ad8aa64eee2ee93baa9571c4c3aa54a9898a1aea8e7c351059e473a4a3c915038a251aa53c1db28f552961ea9186a93f10d4259548f833e50ba9a9c0db26a5522638285a0a90b037406d8415081523460318351059e23448e7495392a61cea47ac8f51bfa063470848f58322062c70047c1813a1f0409f48f380da23cc47a873f13c65214a44849d092a39ac2bd8a171229522639f948f12295216039806d004e0064a448e6d290a5272a44c06d004e006424e8495291127e6a4e8e6c91eb27e447989150b4a23d40118019293e52840b294a3029a0e54039806d1cda126c73954a380e601b4713849b1c3d4da600a800726d15286039806f00da38fc24d8e36a93f01cc03784a7093a05a480151618e3e4582a44d4851cd546de03991b7093a128c7cc51b780e601b48b6ce1f092a387250bc06f00da45b24fcc5a5291246dc01380190d5e11dc39f89e300da27e450b84571cd546de47994890d5e1cfc013801908ee527c4f1415382aa054c8db549f80e6527624e84a3215d526e3cd8845090552669b6809ca92f1c941c689c4a9271c8c3a05491893a126c74a54898e46485aa43d23b0f3608a444652d7860e4b5aa01d23d05e123ce037806d122a169447989cf22db273470c806f00da27d60b28e32939f008c00c8148939b05a40b58f3291e723cc48a80df139a16944e780cd13ea15148b65255a4aa08ca8b6c73f00de01b41cb9403218b38ec0b28e2293eb008c00c833d0299273e06f80db0c1a169438489cf0e7e1cf44fa839722da009c00c8473218a500e039806f02d2524447a50c580e601b47488e891d06125c47a49f581be03348b6853e939b16944e649e18af21d3a4e9c33d028d27364e690c4939f037c0668545290d273648a802300321cfc4e781491399273e1cb816900e601bc8039001093e23d24e6c06f00da38f40b28e2493430e540a6497f8e462712479c71f29121cfc90b897f121223cc0e588dc92ff525ca44838f0e3e1cfc90b839500e601c40368023003226844bf81d1131e274c2d2814d139e52644e68137292638943b3869693a701c4037806d004600647178165280638524bfc71f29121cfc90b9497072a01c40368023003225fc4f089d30b4a05344e789f5293301cc0368023003205344e781371c3e198c71349e1a9120e5438f873f242e25fc1c789a1292e01cc038806d0046006434b85a5029a273c09b8e251c2a1d9c4e6c06f00da008c00c814d139e04dc70783511c3526864d581d1134123d64f088f503a22732a4bc023003252241ca85a5029a037c066806f0a8a2454a4ac16902d63ce2a49ca0f122607444e954919ffe127c80249f5826e3852474c92711d1273e47e89f503a2273aa47c07300de01b47f281691cd9523610e948ba7920d0aa44c0df019a151448a948780de01b47f381691cdd52163578476a18b4314a41c0df019a1512a40c7a110961274241800900f551fe35b86b90d1d0f760cd83dca8fb46c40ad547b858647923c1c783045951e6380870503e551de168822ca8eb44ec24954738a4e124aa38c6350d8551be36d86350d1d499e1719266a8db13bca35c43d0999063e088818f02f1519e395876aa8bf0b1c07791e2a8bb16c40bd43e183520b4c1f0523f833e48faa2dc067034e1eeaa2cc44b0e0d4fde2e2861ca6a30b2411952c5834a057225ec5d7097a4d42505c19f022e062c0b292c490fb11bc02d865889af1c5493684d710fa1c5c38a931507f24fdc936487d8db231ba26bc71528ae2d6c98a926d05ce1c54a2b8a250e2e4fdc2008a210dbe039c5058d0707a217dc3ba86eb0dd205c41d08827105221bc43e85b928b2168c67c84d727c6339aa2cc7150dd217642ed8cf909ae339aa2bc6d924d9135e26b8566a7c714ec3114a0b873617dc93687150e2e282c9f192cf27ef1b6461853e38db232b2505d3150ba617dc9ea81ad0eea1c4420793f70c461c44505855b0bee49b49a693e328a71b6491653e3a4da148c98a82e70e2a1c441b893190a761acc383870b0db2339c3628d189673514c4144aa58db21daa4c2c3c327c524e649c8985148e04dc59c4985826604ec552493994ca2b9409a8bd291d3237447e813b11d1249e4c28927026e24e24c2c13502662612a29c87d0b6951361e1874ea8971c9c3b454498e2a1cd2a22c553287b1cc438353d18efa451a9e5c6e90dd6519a967c72b07de516a916c55b0b9211ec2d05217872e27128d7c62f25d24f4435d4f45898a13f2795c6570caa017c9e54eb5862a050c1a445b38bc616ca504c0590161281604a809325f127f685b8e75093243024f6ce5520aa126482b49df8e4227163bd8740933f267c09c49b5811e024c10e82ba933f023c04982fb041e0ada4c6c20f069525f68d7807c91cb41f47878297212504e64e288e5027228ba4aec3c9068504e62d2894b027200a400d895d029251340b88a0892df1dec9674969832e48b24b3c6ad0485258e06c80cb012a023ca24495d8ef604e406b80d5288a514c3a6840d084d251604a809325d2023c016801b12891bc637888730acd255e36489ec91cb277c4724911812a) (ReplayFast.packedGroup 6 0x37c2bd84750c9e194c06e802506920f341e2822785221b9c35e411980e201b470a86671c5101de7ce84cf03ee02642888903290a178406d807100c610e408c85db044e01dc515849f1f5e3dbc27384f30c423eac758874f011a03ac0b4898f239e3d547cb83ab269128ae267851100e201b40318e231c2a389c27386631c4222bc21a88470903215425a4077920610e4227869b0e7e01dc255885111721cec515407792061cfc0fb80990872089c0d3851100e2099c2408f2d09e613bc7b58f7f1f4e023421a80769e5b01c40318ead1d3a3a842738eab011a05a4a7344818a22133c11381a704ce01c4031808701d6120427382611e5e3d947ad8f2d02d248eca43947c9e5f03ac01c808700e2018c0b494e700f23d5c3ce829f0f52027a796c0631efa3d6c0b488af24e248ea240d4c51efd089e03684cf00de383c79c849f09e63cf474b819d044e099c798422780de01b470780eb0072127c79e80711e5e018c24082611e59046621c81f701321444481807100de3d1c24f8f9f0e7e520c79c8f6b034e4c5c75684ef1f4e10d41338f7f011a01de16180f5093e018ca7391e300ee478408c848b0022089c8fe5317a906133ca6294c28843108498b54c581d600e40388f6b00c61204a624f9f81be0334a634f4780da037c06694ca887307dc04c8511120601b424e849b1c4e3d1c23484390c1e44da21cc06d1f3e533c0378e0f034e133c031878f01fa10e23c7c78f0a693e7e043808d1bfa13bc7104f47804e006423b8f470b4628427a3c61103ed026648181f700e602647ce8fa10c223d1a7afc5770e9d3d1e039806d1c3e129c7d28f870e7e01bc79b81a70a0e03dc0388f6900c63e7c7a391e30fee53d4358865d04c208b40ed8f5ea9eb194c8e28f5e9f3f16b4039806d1c3e129c7d28f8700de3cdc0d3850701ee018c7cf94f38f7a53c644385ea9f3f03340398019010e02347548f9f29df13bc0554f8780e201cc7b482c304ce3dea7a3c0df00e6021c0468ea928da3e7a4e7c7950e7523de039806f03f71c0437d85a0813307dca418f9d0c3e01cc03694850c421d3c06d80cd00de008c00c8e1f1e6e05a44e780ab1d5207ec47b88dd030202641e388e2939f01b40398e1f00de3cdc0d385e101b6133c27384f31f3e3aa4046850d131e3d349a4806d00e6387c079806f1e6e01c47b480dd019a018c1cd83c3078e0eac1818f931ef60d449ad498f82d2263a481c90329e2273a481d4ef004e0064a78847309ce07dc06f80cd1f0e151450b934d26a6240c2d88f46a9e353bc06f80cd0b461512a77c07300da53bc2bd8e191f0a12747c454efa9de3e747c454efa9e201b424e94eea9e301cc7ce8f84a9df273c70c54ed8e0a1bfc2d054eb8f2a159a4c7c0f3131d53a606e80db0efa1dd420554e781ea0b0ca72c88d10921e6c0028078a9c70d3c20354e19bce128c6ed54df804600641e68146a3cf077c8f251ab8592479a469c2c30332018c1a884110456234c8d548c5918a4882a6ec5db08e5536e72394d9878e0602240c2c303b60a7c24054d7819a00640544481a472027c24087ab0fee08b2a6ac043247152c606e806d004a0a4c14894b11c060a5470254d38e2e53468f9916ea9630a5c14f8e4ca90b009c00c870d0e1611da964d2a70e9d484e01180190e1e484a953c0230032274a909c70d02993ece0118019028d07de0fb8f6d1c493eb60118019139e1c347d4c9d30e9d3e8e90988349f3b15ec4e74f6d8b46273a7b1d48302d23fda7a9c33d0e9d3cee31786589c4b251c5084615916620548b741f78c2a07dc039806d1c3e01bc79b894713a118560fb807300da387c30a8fa1094e128c03680731c3e01bc79b8fa302d23e947c2873f1232168c47e85f7123e4884509c8b310da15ba30ac07303ee3e8c30c948283f701cc7a681fb1d5107de06f80cd03ee127424f86151f5e4b247d9461583ee251c30a9483093a01bc79c89d182d2242230ac1f70932127430a49ab81be03342a0498f831a52c230ac07100de018c01380190b4618547d68f6d1e763e749f292a702d2139c7b180f32476233c9a68fa9007a076c3ce9353086a3d4c08b87848c2b168c03785f30c323ce47cd92a71ec24d4c7a880f3292a045c1aad2dd247507ee0c688dc83ef07dc2d388f283ef01b4712894700da01c470a806f1c1e349c70c85810b1207dc2fb85f30c2a186430d8e23033203eca518505299e4d4c3a78e110112045c45b91fd1c360d34a4241f780da01c470a806f1c1e386406d806311aa242450994831c46528c282849b299e534407d834f0f7638a440891ad06aa11fc1338e1704c2384c0fb81db13a208ac208834d2552386a0fbc8d500c6103c1c5839105da26ac4c781f703f6054a1aac8d506aa283aa68c06f00da0664707435580da3864a6780711c2a01bc7078d2700c60d3c1aa8e29060a19c2a67c06d00e23854161843984ce385a1aad1e323c2122c0098439086e47f41aa94cc869f199c16891e323c2122c0098439086e47f41aa834f299b1cd43c588b0a99715147114e83909647848a091e300160562334c4971d05046e316865682330b0c03187b50f7651ec3c291ad0cd2199408c811b04561e2c0a988b10e6a24628edc08923b55326167925ea98f15147d74697902a0cb2349c6970df61a4aa62c2611ec1530e1338f7ea983)))) (q (q (ReplayFast.packedGroup 6 0xbc246bc19111ad238e0668019055602a23c2c08b03be1e1246bc0ed01391f0601380190bb253720bbc06d00e601bc71b8199021e01c472c80dd01b6018c3e081d70fd21f9c3e387d1115a15341a68e79082a100c1cd83ab02ee391a3e0c07300da064470580db019a01cc03680230032062ca6d80a8869f064497941f7808203b43e040998e0215fa012c0df019a02642a28024839f198c16180f926ea122c007801528f5054e2d580778bba154c2bf402580ee0094039806d02a639b473584951cdd054e03b809903ee01cc03681531d1218445084153804a01dc47181530e7e07dc2f0807300de02642d585730b421cb4394895f033a1a6c038806d0a22243c0e784950c22395c7438667141d073e038806d00c6396c7498667141e244c51388d7039e0d3a4afc0df01ba1b9a0a9c07300da054c7408e8909423a320a9c6691d0a125474840998132183c03b802503ee01cc036819d02a634c470c8e6d1cd6144424a84311cde187c468895f1c1226844e7495f8f62037c066806d00c6008c04380ed008a1ef416782c90a8239a472f84cf013a0634469d4291c89234603680731cda144406f80dd109e221c24585ef0cba199c3a886e71ce9054e04c8077004a07dc039806d11a2257c0a98e811c3e25ac74692a711a6273c03680731c163a0474484df09fe27ba469c06d00e601bc71b85e11342273c3118e890efa141c07d826104ce394c73381db11a639e4a7483891f65273e310874e9343537ca6b496b80da01cc2508e890c424b220a9c02500ee054c4afc0230032187c2ec814911c5243e037806d1c6a23de24a8e3a8cd3126c334415383ee009403b88d10132054c3a786211eda238e03691b71c452346036802300321c3c386814d1a4d054e037806d11a2054c9538e0e91a301b424b88e282a701b40a9833b04c23ecc71341538bc21d343a386230a220674066801911a2054c13380ab09d623dc953819d00da018ca678e171c4203e404691a491ef033400c92bc91a301b47b68e2682a7054c133806d254e385a0a9c06d01f20b0c468815311c74a9c70e415381b601b403180230862238c1e383cd1f6606047098dfd1c22076c0258087283e054ca1748e391ee168c32c895f08ae25aa468c06d29620f147d98e13053e37f204cc077004a01cc038806d0046006472c8e551c2a395c24a8e5b0c3e18844e9806d00e234b43a7407780e601c403780770132128c252890f20ae3da47e6906f1b4a41c4a4188d10c4205a43a7807100e6537c13094d704ce238c81b8eed053e4142487c099007e129403b81f701b601cc037890f1342183c30f862101e606744e78f851fca37243a78fb3068244f41e6814f29ae240c810818d1e0d273e310861f00e6008c00c89cf1bd63ea47d249cf81e6188430f860f01ba036c039806f1f5a359c79b8f870e9e05a44e78a2104ce3dec452925f1f260d3420183c513a128866b38421082a3dec4c78f9293a301cc066801901523aa40378f3702d23e1c07983cf1206497c0c68f9307563d324e7c07300de3cdc0b48f871ace03cc06e80db27a20f1c1338f7b114a497c1a684031f252686a41890f813212942518077004a07dc2f0807300de42ec7d08fff21e6069c39f826104ce4274468890f0b5615cc47b85a10cb21cb4358498f86a22292487c2c301ea01bc0398fff01ba036c3118169114a1df43ba925f069a102c86c490382d223f68ff807891a3008c00c8579029115ae3cd80788a9f0a7c04f409980ee00940fb80730132439c253856b00e6439c283806f1fea05a42a7456b80e6439c0378ff50c22274204cc0df019a1514039802500ee42bc7cc806f1fea008c00c8169013215ac48c85a9134115ae34d86a10d46244c487862d0ca90266012807700e601bc7fa81690a5642bc87584a90e7e214448c88b90e7501de012806f09320264a5e856b093a126401280771eda3e6a03bc09909320094037807702d23cd203bc56b0c4201dc2ed8fac8ad7026424e8499004a01bc7b1409980ee127c24e849903ee009406f80cd00e6240c04c94b90a8a14442a7409983ee009424c849d093e01dc481851101be03342a785451f36009424c849d093e037c06681f70a2201dc481854f0a8a43b42f088f711a202622a7c1a70c1e169c2d1891911fa1cec459886d0ad6153c2a58159123f17ac44387cc91a3484c47b807300e201bc39685a10d2a15cc39f88d1139e2462481c0df019a01bc01180191fc63fdc79a85450bb618840a38d771ea523460118019029a23f419988f70e5a15ac2a4870680ef127424c802500ee037c06685411f3501de0fb85e100ee127c24e84990a220094039807100de26ac8598ff720d61cfc0d38f6d0b5615cc2d087310e52018c0798169119e246446894e3123d026639f86b104c2196203bc49f093a126401280df019a1504876402581be03340138019013201dc239857b004a240c24e849f02323eba481c06d004e0064239857b01be0334a518e2302334f9429f40258032009c03b84750ca6240c39f84730af615dc2b88099290a07dc2f080df01ba0334039806f0b46168429f872d0e621ca4012839908421b9c4c781191441263e288807100de127479c8f6b1ec23dfc7d881a703b603d421cc2c30cce235c8f2402583ee1784039806f004e006403b84730ae21684394872d0dfe) (q (ReplayFast.packedGroup 6 0x251e04480870116036c0368023128e380470283af0301251e044808d019a01b400c8785015613ac7244903858e2232471c73b0a9653aa469c5b1141523460cc80f30076240a08cc0250262285c471806d023239bc0a08505004a01bc719810f119e066407d8947264a01b40378e33033201c472a806300461fa48f181d7059e0b240c58e6911a6397a08cc06d00de238c71980711caa050408c8e6b0862274c3e681992906183c30c88d11ce1274e03688e3004a01bc4e88e3282330464267802500da238c46e8e09008201bc719810f0332235c99287aa8233037c066802700320462471c0f3004a00ec4718078921310d425a48e391c62424012806f0f361f0c0a0849d1fce27460cc89cf821e0562484c02500de52143ce87a90076037c06689cf0a7e133c279890911ae3afa4e7c7a10fd60094037860f0c42187c30c874f12123fa40ce81d70322062c75f87851f6d26860d381589213009408792dc91c71e6c3e18141093200940378fe3021e229a46ec0cd003213cc055452d853e026a158c2b10946129487942b1a1ce129c87542ad84b2195a0bbc4a51bb505060128177007601cc038806f01e605ac1588141055a14b406180c50332066c7f28fcd1ffe3f7425184a7128e47bc7fa90030f361e743d2873f237a1efc43488dd0aca04fc00881130456459c48c48dd804e006423984cf0a6914b60bb802502d603cc01d894711f90ab60a0817701e6009401d807300de251c15689d11fc90ab6156894702ee129c0a0802501e600ec4e8807300de099c80142ad856205dc012806f00e63ffc087816b01e600ec96f4141856205dc012816b01e6036c066807300e201bc01180190322062c0a0906f1ffe3c7c817819901520604149839b055a0abc1539049210a48ec0ed82c924ad0ab601180db03020e6c03780731ffe01c4837909d139e47bc92f879b21b2480ca1493fb21090506012819102ee05ac0798073019a01c403780630032128c25388dd02823f947e68ec31fea400c05580a909de0a4c1338ffd1fba273c046850323de1e6c3d1888d102206ec17641418046036c01281770946129c46e818103220ab403980cd00e200640a090571dda41a483880ab0152099c277905120da0234281852d11c60ed481b9065058a4712296c26704c20ad20a0c199004a008c0bb84a3094e23740c5819102d603cc039852d1e0e3c841338eff139e497c78a942902823bda46ac5d709f514b606d802303060ab4158817700e6009409880cd003202ac05485d70a5a0abc15388d506963724484949d0e9e23a430d84ef0ae2172246ac4a7094601cc4d089d309de099c46a904b210e02344f749d3894e128c039826721d5268603985070a06235427785c521d12356039826721e114b629689cf019a006405580db0046060c2eb8199094605ac079807309de1714a70909921d21d3c45286110a0e497c1a689a1219a53a446a452d939e033400c80ab01b6008c0c185d7033206040b580f300e613dca42874f13a62684283852d0a0643bc30d8a1093a7022c0469083076a497c86b49cf80e6008c16182cf05924254a149074934306640b580f30076018c8e148dd831605ac0798073019a01c4037806300323b6480890211f7640a481880ab033213bc8168267011a140c80d82b3a3de0b0c8d042ad856205dc0128073019a01c403780190e8e1d34484862311ba273c0c589d30946268476c9011205202ac05484ef055a0acc8169017201202342818fbb13df0b248e249d380e63c7c3c2902e93a3066448149cf82ee00940b5890905621d343a386230c1e03cc01d807300de268403c87a10fd6075c0cc81971f7526862f9935291bb05dc012816b03222372484c177004a05ac4a3890892d71ea404d495f833203cc481478581b60334011801929b202a2158c0df01ba036c066807300de0ac40cc8197033606747f28fbb1fde40043c29353082a0eac20485f50a891e16158819900de01cc0ce90011af2185ca4142b181be03342a28177004a05ac079803b0f0a0ac2489c61f139d1e1695087e88563183c0bb802502d603cc06d807300e201bc01181d703220ac47768ed91d8606043c283ab075e3c549958ef68f0b036c0118073004a05dc1588ed90306174c0c880731aa2273a158c18b01b6033401180190156176c27984eb05621e140c180cd003202ac27585db12261bdc30c85c89227033400c80ab0bb6273a3c2c0731b06273a158c0cd003202a40c5816b01e600ec06d807300e201bc0318023055a0acc1e38181205a402480b902920223eec219923b021e1e143ce417780e601b401280dd019a34dc736891312be3a2430f817701da03e47058e67139e108415841778c3e183c036807300de38dc0b28d3702ee273a4afc60f00da01cc0378e370332043c0b281590f8e1fa43e688871a6e036c066802301f6075c0bb81910316382c723818326ae16b43a7861b1d16141c2f5491380da01cc0378e37004a0664087816502b21f1c3f494831d1203ec4a381d70322382c036807300de38dc0cc810f02ca05643e58811019a0064054829312be244c730495f81f601b4039806f1c6e0664087816502b21f1c3f487c523d201c472c80db0046022c16481df109209fc296839b03ae06040c58e469227033400c80a9052601c4039806d1cb20a9c73382c301f2) (ReplayFast.packedGroup 6 0xf8c1dd50e78e5e388286bc13b1f7542be02b80aaa13b0ba415a50998d3a51227ddd3cb1f75421e5e086c5177142160fa8326a0eb09dc47e82bca0e305b49ea506f8ac605fc2e5506d87f21cac3b6506ba2fa15b2834c213056938a6714876ca0cb0c5c1fb83b8a0a3452c825c3b9035a060a824c30724392776208875313b940de3948706a05f20d4194830717ed40b60e581c3156940a639686989f330f2c7cc501b82e22ca234bc6970e71405e8c0873aa0231a8c5e650098d462caa7b4cf69163d401e071840aa00b209c389937aa0070e2c1bd5001879625ba7fec11f028d3fee0b8937e9ff306b42044ff1806200840a64fe58e263f927f7c70928093f9e2ae80349fcb04dc8ca4fe38e360f5c3ab4fdb87f23f6a7eec7770ed13f6e39587709fa345c49704fcf87aa48848b492e09f9b20d48c092209f971c9c34c444b889610f432a4fc7860e4ad48b74fc586fe3efe0d5812503053eee39c8f45916620544368f449f731bbc2b44fb7a43a1cea7d9c6ab0ca93d861f48f609edf1abc7b74f6b85f63daa7d8c13b026e293a34bc69711653eb601a831f1f57157c3834fa98abe057c9dc4fa1827604dc51d4f9f8bc623127cec0fd24993e6e09a91949ec31ddc7b04f9985f60af27c9c6ab0cad185630a91029f1711b47c3c21f0cb13df65ae813b19f5291609b813b14893dee41290fa930300944c04f6f8426196a7b6c2130cad3dae10982bc9ed307145474f659f1218447c54931804a24c27b1c1d114693d8635b876e9eaf072c6584f5584220af27a9c2fd05793d1e1e884289e8b45f42b44f398e261c5c5d44f318b1a503a797c71b23213cb60d092049e3f03bc8ea406381f2018a1a7c0ed069d3c5607b94809dff021ca2f4ecb80d250aa764c0f728213b160d393649d87144c94c49278a56249a2a7c0430a9d19a624f86689d83068ca2e4ebf8bae3d1275cc70d28893a4e28994309d171a74a0e4e8781e24b6a73ac0f12625398607d88c2918303e44604e5f8a1e12e245fc50b117d22be03588ae8f8306bc3e049ef835e27ba0a0c1010281235e02088d6928b176c4a24e5b8362499a72cc2e5280d395e1eb91749ca706d49544e47820602aa315c1250c5539061c893b4915b019c45648a181d6228271ec3c322b538763bb8e1c9c2f0c4470b49b5879a26d271dc1af25e138e616e91189c67015c11149c19c5e2702718c6670f0538be044808b26fd38b617080e69c5745941944e298dfe0ee2712c2fb0851388618b837c9c3f0fa43b54e1d87de519a70bc3c507711ede3db8003001e4d6270ac7292611384e446800f090508be9b4822e9c231c0c34a4e0f8332382e0b494c89c0303d43c14d83a36201ea665c103015d202e14a880a8f074da43c14a2b8a5206d43b3860c944f077c9a849ab8c024f524a3c7750ed9249e24e82b092331cbc316868e922b333ca0d8cca921f076c167822a91fb03fc9aa48dd8aaa172a46cc1af029d233e31c80348eab1c4c8cd87549133103420583c3077d216633c947288bb012c250864908b91f0629085c50c191e1609292088ccb0f34a46452d8c76130c35d447f8362102a1d5c1e104850ace14482b4831f48c40bd4141854e046602c80a88227014c89740df8d3a533206ec66728ed00960128e2480c706442964025922a04640a0802501be044c24c8063122601bca428d7680c7127c30c80dd01b601c40378063018602d40b58197033606748038fbf1fe23f4413083ab082a100c7e3834d2641018e24f84990c3201c4037806301e605ac0c789ab05663fe47e58ffb1d82144413387851fb63ee416191ef01124682159c06f00e2018c46e84e71d963ae47648ec504ce144404682b31d79063e0b580f30076183c0c888fc8227037c30c806f00da24540a080251a5238f40ce8913031e251c0898dfe831f1444037806d019a006446e80ab0f0a38d426784eb1c5610c471c8111031616c4259885902f1044e037806d122a037c69481410232244c30c8e3d033a144430f860f004a036c011804101da06440898e3f092e38d423f8293078e0f349b08899124e06043d385710b5238ac3e79425031e16c471c447f80da245403780711c5e050433185111a52046406e80cd08fe38b4a538e3108420c0a23fc06d122a01bc0388e2f0282144408c8259039e38c2089c06d00de01c4717806304ce38c416187b50f5214b41308e2c81bf01bc48a806d022638ec08c8141121e52143e094a1004a099c71880711c5e098471681db01be1d3c23f83cd0b4623a223fc91502260504487806f00da38ec08c94a1004a099c71880711c5e098471681db008e03f4013801929ae37fc14f93e50b46133c23b854f0c7e10e63d587ef0401037e07e850500da01bc0388e2f0eea186c71e819d01be197446c947a81bf01b403780711c5e037c06e86e708723902089c141122a01bc08c80250262127424f90050e7e525407989150282127c037849d200a046448c811304ce3f7a089c8cf122a01bc0a0849d00e23f3c24f9005004a00ec08c8063058647bc3cd8261237a3f140ed9321045a1c5c23f86650e6a1e044598115022622a2487c06f121e126424e8ff6944317742bf4a178dee1bcc2d04a118a96159a507c54b27851e663cc8754922b00940b28914869f01041a742ad84ce0ab24f7c5c50305274e0cc80f91091))) (q (ReplayFast.packedGroup 6 0x56b6081851709d602ac01084ccab5718bc7b655a98c5e1af246ec5d511b950961e89424ab4f03d403e55a58c6a4e12992c30926493fa61e9959a9ce33fa40b48e70a483144c0ed9240ab4712b435d55a1898a4dc2acfc13b22dd5676183957cab370c241d0559982da4842876c49921d9565e09d856eab2b1c0c37d83808f170c243c555938baa1d3aac8c70d0e0e15cc1a45381878e4e02aa4d38505124af23c6c1db0f1a243a7b5c3cb1ed5018e02080629e2b141478a49d182ca27429b0c77726c10ace1e382b28a9f03bc2a755318ba655229adc3c52a61477e0cd935a9d07019c74142318cce50cc8ef8230a483199c92080dcab1f128c01f807aab1b1fe43d08079000e08b29acc1691e2a12748a088a7002600149ac558b8112523a17bc2ff05ee039aac4c05d22ba0522ac3c13310694f6e1e693da8dcb1c9c372876aab0b04ec41a5583879a1d3aac0c05d08e555fe184957d826624baabdc77527b155e61f983f101cd4d861e19360aaef178c8ba55758d7a38e434c5573811e025427e5571812202542e7556f88f64c9c27b556d82be0e02ab5c37f048e0e12ab4d51b2a45559e37e86ff025d55962348654aac718c42338654aac318cc1038237063207caaafc24d0709557638186fb06fd556e11b81f2aab30e041bf823b0811555e3e8879c804f1a2438340198032009c2394a6f87aa29baaaac1b50811554e3978694aaa301740a6552faa5e32d2aa7c58d266955362ae844caa97150c30654478e62511a1b6c36d0e0d55262f993d493eb27344fa8e18aa8f119c2ab857e9f571cb47d555458122024c1df552d812a54b2aa1c60d0f8255060da83baaa7f0f5c1ea8b66aa7b0f541d0553baa3650f62ad943caa7320bc2e6553785aa0b6c35e553585aa0a422a1c0cf0a8554ce8458f03053e40fa743c0451d0d54c61888344aa5b10f401a48318da620cc418444988921332a2fc70b2a5a1c2ca91945e8b5f209445485af07411f5e165839d0fad4ec638d93b0aa5f31dc1e98c38aa5b0c3ca1e552b89964e7a931d0ef24c64ec23cbc7130f2e45eaa85c72f2a361c1a625d50b189554a616b869097e30f545f8552788765482a48c38102521c1a87bc0d1019e102287ad0f5292243daa92c49b094e39b2a91c7311f55548618983150069546e18c951aa53f016494f551f86c21c1aa8ec5910b0a1c1aa8dc31b0069442e389910a8f331c4c3cc54e780d2539aa8cc2e50485545e37485669897312c1ec8c0aa44b0f543ac92250745545675a8349062600d2a89c7310abe0c6c38355118bc21d52a87c70506f92a161e98a848f6f01ac3db550d987e0f64600550b87ae0f545fe55099846317c87d8c92aa0f05849dc55058242048c3834fd1a4360f547e8550386120c1c5fa4f2d83be3cb2a80c5f902c21682a7fc7650e0d4c161f293049fef099c34a4ff58e5a1a4271acff71c6a12747fa54fd8e261c5c61b54fb8d3a2fa2a7cc0d1019e102aa7bc275256609baa7ac69f1a3d53ae9e18734a9d31df49d754e385b2102aa6ed4b10685531e1eb841288b31164a6354db87d24c52a6cd1ed0a69535e5ca81fd17d5533e1258380a9970e4c21354c788ae32e29aac3fb26aa0ee2a62c53b0a72039a3ebc1110fad530e3968707119f18dc46742398c7208e2a5cc4630afd52c610282150069528e2488698a43f178ca07921f22e9528641e87a6a92b18243b4548d842a0d22a43c0fd058e4692a22d4451025521622c8457196d277e1cb89dea907395c8b990ee92cf09b44b38276a903115c50852ab80e64aaaa3bc44108e9519609b91b6a217442c39c545f8aba0832a2ec2e11c295166393876a8a87038c2a154498aba40da4f1c02513c5511e2ae8706a88b21dc2da5085860a42129e9c3bf27a60eea90bc6af242d50c616a83b8a85f22e4449866c8c2714ac2f08612a85704dc4c4423984721a52a12c5e10ed9507e394932a90bf217c438541d8e2e464c5085411803e00cc23953f18e1618b49f8540f8a96511aa03c4650cb1307638b87151839284e9e18a130e695016183871706ad4fee9b283b8a7871c4c38b871518654ed631982070cb14e6e1dd83bd01264d929bdc09101260ef29b4c553206d4d9618e831f00694d861f48426a6af13f40818544a6ab0b843b5535387724d4635a8706a6571ddc1f4876ca64b1c4c49753178e160c743198706a627097432c53098e5e08fc31686ab0d2145fe2a486ef22fd3ece3168fb2a5e71c2c947517fa2fe15fa978c6ad0e81277e35689dea5bf0c5c1fc83baa39f1abc8b04f6187863d843bb91cea02f405c19652db82c6168296bc52f0c254b2618b8eb8a57b1c0c1dc4e2b860e04cc7158192a56b18cc1038656a5531cb438352a7862e0fd41dc52a181f2529a94cc5d50aaa499e02f805b0afd1e4e3c98736a4bf102c1dc45478a8e488292bc317078149361eb92d6a4631d340c183bea43b04dc34b521388ae159a902c05f08ed439e11f90e6a3ff04dc7dd51ef826a29b28eac6f30dea1a3a8e7c3e91c5146dea32856ea343225c426519b8e4a0e341be4891912222c28cac3070e3a1e2a5d2c7151749464632d865708da4e6a8c1c3d1230545f63978380a2e3171c3835165826e28f28adc1fd209341248815119871e1d02878c057016143be1838326a1d71124a2c496f878625ba874c3c3062e) (q (ReplayFast.packedGroup 6 0x4ec5284fa7ad723e9c26c8eacad73137c2688eaaad6f05a40ad56b588624faab59c7490e861c2438686230b555ac66fd8deb0cce36aab20c0590e161c3421e9640ad5f0b443d94dedad5e19843318decad5f36b432f8da4a3db47b429956ad80b258da8f7c43d08ed452e4248e830026120a59dd14b035a0ee2573ca49167604dc5734a6f94de29c27d8cfb123de2bb2b55c7030d6a22625fac3d507ae2fd2a9cc60d2a72039ab54c12b03015a9e083932c947f291c3628a3e97e30f5c5f84c5f9846317c1e98c92ad4b4ebc0a54c7998f21b1463f56a3893a125474256a19e5611c2b4fc55325515a7610b8f92ad3702540498091077a0f043a687050b9d5a662a581350ad15a5e881916921f5513e0478093289d5a562ee84692ae55a4e495802900360522b48c5dd2d1f025404784faaa73036406a8095012254e2b06c08f01261d1c15d4f5b85360a5c7ad54b387865512938c03924e258324cfce4d133d51c604a809328e13cfe37f87030d1d3b660b48fe085631a6c24f82b084f709ec79f4e4f8126024418b914a9c0f035c06583029c0752cc78349999db22662512ca251c9e380c14a8e069c9f0a5c14d8e4e8d3f244434f568d87d20bec09c568b81ae035409c84029c231bfc70856898196006c89756879d3619247535257812602441fc9256ad0b281406b80d90dce025404986bead071f6442d84b8ad03025404986c0ac4306340eb54518af611da9e2c72f278949be047809324de04e41e59450a4df024c048926ea6fb0f2c9be53c5847e1a54381837ca4df0f0c1de4e5da3ee566a726c09301220f149e248af915e49bc7604a259c0a393414f8e5c94371c9c31a96208d3f281451289e50d3e286a97dd2fb0d7d59fe23d932709f559f60198031064102662ee846901324ea2b3dc0310ac24dc4af585c8acf30f1c15382d9077e06b4073539b806a05fc9cd56778c5e00c4144831f270a4ba48a5852302fe13327c3c46f1f0d59d614483c7056659ce15d9671820202aab37c63304164ea21dbc3b70e0d59b61e6820f056959ae30092aeacbf34fcb2f8df4acd3148c966522ba4562282b28c49d09465942b33c49d1b2559963858709047e1ac2b31c6f90e96024c0479545057204e2b30c6990d615946b288deaacbf12746f5565da9f62f9ab2dc10f1341596607b80f51b79595e9328690a3e71c5c8f990eeacab49c4ada55f589d6040cafa565385122612b28cde100be58dab27c2d10586370ab26c1db2c970b0c11656499a7e591e1308d30ac8b13cc23856439a1a1b1466f564189de11e2b1fc4f326dd58f6121826cab1f03dcac7563b8df21d2c06b9545080558e6029929aac6f1c2c386929aac6b0e2c1be5633967e04dc575563199ea1a7467c40c981fa0322b17c72f070958b6a3985a0ac5718d435e56298c6a1b6435e509d87a643ec20982792139589ea828034ac4b1ddc1e583ef26f9588e9b888d991b21722b10c6d90d1d4b4600f92d0aad303d491d5119aad200d2392c7252231587e394860b0ed955060d79540ac3b1c9c36c8690ac37156c224561980ca019c0358e36a4931cfc924525988220b1492c523da47a48eaac9c70d2b2552ae2f194aaac2f064402080ed01361b2446b56158ba6060ab09c3d906160e7a8b8d171077d584614483bd07721c0c09589ef0d81583e08f81230b954c761c4931c92ef06444bb4ecf8322062c767550f8e1e1c1a657c6fd2a1d311e33195dc84731cb411c95cb0069301e6578c4707b2301a718c5131c615836075807c904743ec1e98822ac1708fc13752e78eee55e43b64f4d8716108a76bc18b03223b5a4ccc9991d513d2e97386e6943b06347a54999831a3d324bbc18b1da51fc650e897703fa266221cc043053e10e42a747af8fe21eba407c7eb101d58260178146822f045c0ac5607aa0a051ab02d4390521580e29085c528d558060d683b526913e967d7849d1f4957fe290946aabfb00e44af55fb886a16c425c55f98b5a060aafbd43922c548f691e82ecabeb145c2a055f3807201eaaf8c0cf01c61502af3c01d2bcd57be18583a0abdb2d9441a8b72abd706bc0c04ed18116022476847e78fa21f9aaf4c6512b9d032616380c89003077414a88008fff3a8474d87ff1d3d579e0188474abcb00cc0188321088156c6ad886bea4470664af1922302ad578e0b28ea2abc319740ed822c9087139c2a047b190861ec2aefc01d225d57769ba8485194b003c5a9c01523c92ae655c8ca5152a07145924ab9abba2d4c0e18ab8abbb07440e58a4e8daf145436b435b80ce01a41ad55db810609b2aecc7c7139d575e2e985f50b9557562ea89aaa80703d4a01807caba7191c82455d183ea4122ae7c05f04454c7e1ca82172b9e0d0c3a3931f0cad573e3818656ab9b0f141a455cb8c6e123c34a55c98e521da430095c78a421332440c5eb02f21f4444055c5847e1cbc31a8690ab87151425f84fcab730f24adc55c185f60aca7c9c62f1f2556fe26585c8ab7b277c1cb86af292e43e413755bb870e20e2adcc387263946e602f952c8003022400080052371498e38d92629c030b0c70048cb8e36232c8ba40178866012c00b524b80ca492a93dc10700da06d493d55b781260b7407355b58a1610d424155b38222065c0bc55b1852207c435d55af824a27ba9b1c1a702b922b646b93631159) (ReplayFast.packedGroup 6 0x5c960d98eaf0a1a5c8e35b8eaaae1f1f0c05c83ab1d3a0654b918ea52e1e3abc0d98e0b1d2d5c8e0d881ad1d2e4ff4453570f8a1a11ec75543abae3a0eac0ca816901e63a5c75181b1035606cc12a8247049a3a9474c8eaf1d623a6c75082c5011200f42c78ea9093e144492556c5ad8a3a7a1d5cea304a65c3c1d587c32e3f06540d881ad1d2e4ff40ac43ab8f360eacb8e5715858e0bca1d5c3ab1d6209441258ea12ad23a6a1d5d7192e3e038407a807f2476127c74d8ea907561a2c759858f2e2a3a5ab8fd53f1d365c64b808dfd007a0d3407a80790f361f0cb879713836206b4b898e96ad9f5b0c75246d5ad9e3ac22ccd7210b323ac475186d52467095474e46d5ae4205a474b80f3032a01940d88ea505a606ac74c80890f7622140d98eaf0ea61b5c333971a8b33166474e86d512fb05a474b46d585a20654079971f12f916660328075032a5c542cc86d51d2e3a940d58e99011203cc4468ea3101248cab90c5130a2a4954754571f893e5c6e2c78ea8ae2b5c6cb8a81692e3b5c046fe571bae0237f40b4970eae335c2c7505717a74e3ac2b8ad701036a3abc28a81ad1d3237f407985992b155c4e9298e98ae2337f47528411058a03cca9f8e9b007a48f414a8e9f222243e4754865d0d6e4dac755570f9bfa03cc752970b1d422304406953f0f3e5c3691d8e9aae1709347515233849a48cc75046d5836206b474b8e9901e605a4ac545999bfa02dc16982c71d4a3a840d881ad1d2e4ff40b4824506aa3a6a2b5c06505a219848f2888d000e15aa29bc2d10a02149428c851f0daa3abc7568eab094e03dc97a85e50a6d07ae1668eb305823a842cc81eaae13127c06380b7057e10d4b84865d07563a6c01e949b00f95c2605b936b007a5bb2b83c2c505a63a8475981090a3a4992117c49f0cc608bab82c503086612d28d0cea708624682b81c24f04ae3a8444a8eb0ae03094c75156ff84ce3a8ab7ec4a52df7124c21d8ea6adf33acc28480fd0cba0afc2c78e9700ce06941198e9d05ba3a7ca1b88850daa1d4c92ac5871d5d08ce0d2806706a2453c8f191fd0fee0044119514f8016003492a42f181fa0afc17182df1d3a3a7cb558e9b2356453c17856f78116077ca3d56ef857e0b5c16c8e9d1d4a077c1a882330f9248fab60d6f303b10dd674b83751d491666045868b1d5201ac07480d3019e034406585991bfa041cb728ead1d42141416082952d8246922ccc68b1d5219ec75880e9007a127c03e879b240616649f68ea08b33042475685990a0a1424754868b1d6516660848ead007a19742cc8ec91d511666074806501161a2c75982cd238a223474b819d2ddd07b60848ead0a0a141cb778ea883d704146fe803d02123ab407480d1033205a4b7b8e9d03d61664b7c41eb81d204146fe81091d5a5bdc74e8169033200f406881ed1d5207acb7cc243069a51f403c41ed820a37f40848ead01d24d620f5c0e9020a37f40848ead2dee3a740f581ed1a862dc22cccd430a0a141c75485991d5d5bde045816903320b2499091c529920d3428385091d463a947578eb32deb106472956f382d24a960b18e9684ff0b0414a923d254a09fab78c2e31a8600bc09596f10e0e548c3968242ade300bc17186832d86090ab77c59b1d5d5bb675182471d355baeb168e9aadd3004411656e7893a08bc32e86e6adcb01b408280e6adc7127430c8eacadc30e6c0c056df83360b1444656dd81160b2c8f1526b85860b24750926b1d3d4fe622093f8adb73a8c1b48e96adb3126cb6bcc451d615b56161850500d603f406985290a463abc755808d033a184444688612daa12540898ea6adab1414298811328295b4e14a8e9eada300f4b66527b8a2249ec75756cf84d23a82b66c0f700f95b2e75096c984ca3a8ab63c0fd0a6d5b1635b8eb285e30a5417853eb86d23a8a8d0c65f1d4e5a1c24b93eb23421a92b61c3631d45479e04591e6ad8306740cc8eaf2d7f162c74b56abad765aaab5ec01501b95aee07e82d1093a38c2b5cc295113d49ee28585051d563ab404a927a9137198416196b9001a226ab5cc2c300d21eecb57c8850da125f6330897d2d5d5aae6fe962d84be3a8a4bec003001a25f297ac08d0a061eca761c1a50b363a5a44dc6d125ea08b244ac2c70cbe141444a889b0da1225616380fd1d860bc432f849b112a1b1c3524ec3858e3b0c404552f9d420b1c07e849d1c623a74a97953f848e3a8aa97cea12a5e3ac424e82c701fa3a6c01e807d0f363b0e4298ec2aa5f0b1c07e849d1c623a749d3c2551d453f0e17387672d553af60928eb79d32068c655c58b1d5d31c60cb862b1d3131b606e8ea8988b09ac7514c338cce10c4289848a8cef4e9cacd46718cee19c2617c3431072016c0a449778aa658b2492c97712492fe654a8bf90d8e3012603cc0718e20f4c6194c05985e32ac1e98c6c97f31b1c5c1cb83180a0f646224b8387ae0f545fb4b7b980e0f5c1ea8bf896e316342c18706952b2a545b48b7107b22dea54ad53f16de0f4c5ba45998b2616648cb4a8594de2a1454a4a77875609da537ca6f14ed2cee625952e89db0f1c59d442189da10825b1cb6305360a5475e4b639d6e0a5c7e14acd99222c8c09d8bc6958f1b145c14aad9f622ab2529c59f0e0d2946a8d93b6946728cc5288acd026e2b1a528c133026a2d8a519ca531466))))) (q (q (q (ReplayFast.packedGroup 6 0x350c35a8d831d5e157c7d6859d025d360e74e82c91d3e0b4475986b71d560b3c7528a27076a3a641cd802310c23ab406380c3021a18442d88ec129e21f62513ce9d05863a840038029057e289c1678ea50046039c1648e9f05a23acc0178d4322c61ad417f95130805289e0118e9d10c23ab41648e9f05863a841678ea505a23acc05b82bf021a001c6a185291d5e289c6c1840d08120d3418d840f08321ad4308949106f2488c74b4d8385a23acc2918eab0a4e3aa421a85291d5e0b2474f82cf1d4a031c086839b076a3a642d896831d81289e16886df1d6521861688eb3000e1474935484b8eca4d4241fc7690df61aea3c2c2bf0a0e001c6a1878506ca482474c810d024e157c2c785911d521c1c24e883f1d5616c4ada884710961f444418ec10be20e6c3a8840c907f20fc75086b31d660b441268e9c907f0b1c16096c4905b06a463883651d4914de33082d1045a1ff443488330a6d0f7e3a88199069a03a40658ea1000e01d40b4810b1d460d8c752970708220f7c416879f048e5c323f6c1a500ce03ec3cd800b111a0b3c16297191d391ece01e86d5848a3a6a1b6c31b02520db222ec2c301f2149c0cc80690daa1974249847b0b0e10bc21d8eab1d5e3a9ca16941504d620fc22e8eb08dab0b0c07c819903b608b48d685871d5e141ca2d91e729cd1666331826b1d61153616d920c89030a548d243ab9d06120a06dd1ad144d001e24085991bfa036c0038ead01f61fb475483ab1d3a065407180cf0a0e4acc8978e9b0042014c2498ea70cba12842a694a70da9166606d80071d5a03ec3f68ea907563a7407184a3094e3a9c75891210b0e197433c858f1d5e3acc74b95dd0b320b44119958b1d4a06b474c40db800e3ab406d850709033abc3f682298b0e3aa206dc0db1bfa001c75687b31d4a06d4757861101f608a42a683ab1d3a065406792b3225e3a6c02981db1d4e47941688eb31f4e12023d9c0071d5a03ec11487ed1d521f3c1d58e9d000e3ab407d854d032a0b3c941454d800e3ab407d83ab1d3a022405e8e99035606b474b82331d49036e0038ead01f60eac74e80db0112000c0058e99035606b474b8ea502d2360c2a640db800e3ab407d822907563a740ca8e0b0f663abc1678ea501b601fc3d288691cc108a632e822910c237f27d3c3ab1d3a0b24431c6b71d3d12060038ead1d563e9c21985310902218a430c7ed1d52038c06784930ad7008489742298cba1fb4754819501c608a4249847b08763aac753808d10c108a61d58e9d059e08a475280db0ad65c4ab50c08b29cf0234b918e9e90c300fc92547ed87563a743f68e9703623a9416780071d5a03eca738dfd093a14143c186671d66001c75687ed1d2e03ec28281ab1d3202240ca83ab1d3a01a40d88ea5059e223443081b31d5e1844a738dfd093a14c426787b91106038c070865d0dce1d442f685ad0b623aac925946b007e3a9aa73c3ab1d3a01a40038ead0fda3a5c07d850503563a64044819503623a9416791e323c2033c89780531d4e447624a92f68fdb001c75680fb0a0a0eac74e8069032a4d646fe94e71d4a06b474c80890fda4474ac591e323c2122424d96871d6144761d58e9d05863a840038ead0a0a03ec9ac911c8fdb001c756850501f64d646fe83ab0fda3a72b43c26b2bc5539e0038ead0a0a03ec9ac8dfd07563a7416782330fdb198cb6b40078fda3a84003911dad9237f23f6c0e3019e1514af885db07563a7416194e71d62001c6fe91a3225e4accb43865b004200dc74d81db223a08b43fa87ed04020a5474f84fd0d6e1ae47fa8d18a23b1974331911d1d51577628895dd1d51539e00393e5988a37f2003d3e51d4a06c40d68e9727fa001c91ad141114d001e0038eb127ca3a940da8eaf01b606b407994e71d52577474c808907563a7403481950f4248ec74d92350f71577628a850d1d665a84755523587563a741619234a9cf4f9475281ad1d32022407981b51d5e06c474b93fd01b6001c75883ab1d3a065428889a129ce450475087a124765772b50c44310b14f969f28e9701e606ac74c808903663abc1d58e9d059e001c7588069032a3a8c2c78ea90a222234404826711823a829f2c16907563a741a882cf000e3ac4079898f26424f92aeec25d1d354f9674d923584ba3a82003c0f327ca0eac74e8195000e3aa4331849f2bba0b3c75280db2e3e15ae8d8807e800f0eac74e8e0b1d5e4f940ca96a11d56023400380db1d4a3b2c3fb856b0f9f163c74b456b859e0d44115801123f9036e0d8897c800f5a84755808d07563a747058eaf27ca065406d80d51a8615ac75987cf246a48ec03c8ea71d3600dc003843b22461cb42c1865d0d021c1c8f2947b26ca0b2475094231d3d1f3e04683ab1d3a01a40ca80e3019e1e6c3d0879f0f861f3ca1687eb1d960b241618ea5036206b4b898e971d3215149fe85b10c1e05ec41181d8ad43110c1d58e9d0d36038c23d91450cba5a84753803f094a01f43cd91bd23563a7cb87c6350d6e1a42b50c47b09ce150c2d186352d414f9607180cf0172382c757850d1d564f9425288431d4d4f96b908eb30172382c75785111d525c3c3cd850d1d56110c03e8037007e3a9c27393e50a85382e1d58e9d032a06cc0da8e971c163a92b87d1bd0f86031c1d58e9d2e1e19748d5822d1d3e0044b9288a71d2d) (ReplayFast.packedGroup 6 0x14647578eab1d5a069c04680fb23f91e2600e87891d5a1f4c88d8dfc8fa71f4c75080310abe124c0d08e97021a161c75781a702ba45040b480f90cba068474b8a271a86563474e86750d1604ac7598e990a2a562a3e9c7891d5a00c424980230052001c084854d239a58aa3c4d25501f600c4249865d0abe068474b8a27021a350c0d3850723fa02248a78e991d3a04ac33a46d7ae163a722cfc5250a3e3abc2d88eaa89731f4c3fb81df090b0d4411541a1944e04346a18125024e04a474c808903423af42428eb305b60b9c17082e51d423a9474f8e9d01f20e7403484b91d52166c75787f91d563b0428691ba897306842428eb305ca3a7425c82e11d3e077c51382db1d4208b43318eb105ce3a9475181251d320e7407c82611d36104440044b98342121475982e51d3a049474c82e71d4a0b8474f839d03be289c99c44858342121475082d505ae3a7c74e84b90fea167c32e91aa8b3f12e43fa81a1090a3a8416b8e9d05aa3a7c0ef8c6d0342039494544b9824a3a640d084851d420b6475282d51d3e0e7416b8e9d03be289c9984485ae36121474e84b91bfa01940928e9903420b8c75280f91d7a022451385130f76204420880f92e2912e60928e990342121474e82e31d4a0b7474f839d1d4a104407c880104923a6a242c0f90b163abc28a8ebd00d2049474c8089144e45621bcc37901b9072601f96fa83435c6c0d08eb30052008c00381c901ce03a42428e9d024a3a640448a270cce144c0cb937516a50de600a848a834312e40e486e71a86001c09281270252068475283791d5612e432e933f0b3e3aa21bcc6b30d6e0de4383459f8052008c00381c901ce03a40d08ea5090a3a740928e99144e04342858cab00d202240d191cb0f720d348e0840d07363b0225cc0290046001c0e480e701d2068475284851d3a01a40928e99011204a40938a271a861d443b287670e0e3abc0d186b31d5614342d887b9110617c21bcc76506f222620e4c1c9090a049409480fb0bda3ab428d85170ba212e42cec0f31bf912e674c80fb1d5a145c755851b1d5e16c428c8eb301f23a8425c82690d2512e674e80fb1d5a14647548667168e070455741c983423a940e48ea306ca31c20e4c501090a3a7403481251d320224513801d0f76478c3de91ad23c2216c0e48eb30972147c28b8ea91d5a199cb5e80d31146167225cc1251d3202245138501090a3a7403487bd10b6072425c459da25e37f225cceab1d6614040448a2700d21ef442d87bb110a4e7c25c85b11d5e149475486670da112e62808031003a12e425b8433099e11d475341c98a02149c29485231d523abcafd8eaa8343121474e8069024a3a640448a27034207242f6859d0a02149c29485230f7a3aa47578eab10b657ea2cec1c9024a3a642428e9d0252049c6a1859d0cba1b5c2cf8e9e8daf289c0ef933a8b3f1ad4954459d8392167c2f681251d32121474e812702521e240348d430b3a1c1c35a88628b3f07242f681251d32022451381a1090a3a74034812702521e243de885b0dae47040868d431d5e294c75585b11d820e7474f86b50e0e12e421a859f1d51294e74c80690d6e218e7968e9e8f13350c3c48eaf0a2214347548eab0ff31acc52947899a86166c75492230a163aaa36bc031024e04a40e481251d3206840448a27090a3a7403485ed0f7214043c48eaf0ff2350c36b8ea90a163aac911865d2356218a911c6e70d6622763b187068daf350c36b47899a86144475486d7a67e51ca2f6c0230052001c07480fb01ce147475641c9824a3a640d084851d3a289c08680230052001c759878901d203ec0738ead0a32146c7548eaf0cce1d4c0e4889d0dad072607d8ead0a363abc28b8eab0b6202e48e0888302f207242f647899d66049474c81a1090a3a740348089144e1e248acd1e323c2163c754866716a72d4c2454789824e049428a85131d5e45647544485a7d61212346c5132e0637f4a97849d04a21e2432f8eb0890b04a4093802f1a86090c2428ea90ceb1a143468706890b350c0948127005e090c0138eb30cba049474c8a2724465c046fe86750a2603ec07a8ead1d42145c28d82511d563abc75884350b62127c9348484a507215425c4675ae0219d46fe52239a8604a4093802f0486009c75980230052001c07392231bfa5c0c0838eaca44700a4011800701ce03a40948127005e090c0928e99144e19d27d3c24b1d3519d66a180271d66144c32e80890e5a1c1c33a8eb1093e31c43c44a27805e350c15f8a271f4e3acc941824324463a5c0938129004d488e01482bf0046001c7d38eb3005e289c94182430db6039c33d8eb124463aa4061810d29e2548c9238dfcaa47094c0838ead2bc6126c54d54f180520afc01180071f4e3acc0178a272506090c36d80e70cf63ac432e92231d52031c05b87cd2282213c3d0935129cf126c24453519d5a041c6fe8169093e01fa941ca272e163a8416296cea447289c6a192231d564a0c7d38eb2a50700bc72c86b32a253e9e7d38a26a447289c91196cf0636350c16982cb1d663a7c35a9522a4ff0ed474c526b804600a4083927ea44712b451382bf005e090c72c935c9f4f0b1cb8c4e0b9d823aaa6c1c15d228656d2341c49d2db237f2013c683004d289e74e82c91d3e0b3c7528a27076a00c40148023003a4d941688eb3005e)) (q (ReplayFast.packedGroup 6 0x19c513802f23fa5b740078e9f09160b7432e93b704851e2634686d11d5204340d08e9726c61f3442781cf1d3a069c513824d09d23a8424180f9001e47f2346c1cf1d3a068474b81a70da23aa4513834d2e163a8475180f904a6091c2748dfd1d3600f403e87a50ff2492c427865d296913a612a82531d62127c6fe41cf839e3a843688ea90d1a3acc33381a11d2e289c751878901e613a23c4c1a709711a36b5081cf1d420b6c2f681a11d2e069c513810d109205a4af184e984ca37f20e7c1a11d2e069c3688ea9144e043407c84e91bfa073c758868d1d665a84b4388488d1b03e40d08e97034e1b447548a270be3199c25c44e981f2068474b81a70da23aa451384b90cce3accb5081a11d2e289c0d3810d02d2212225cd375194a122a1bcc4b906f23acc0d08e9701121b447548a27004600a400382db0bda13a407396e5021237f475681690a0a523a274c3791d66068474b819f01121b447548067144e1404291851d0f7a3aac756884f09d112e61bc8eb303423a5c0cf80890da23aa40338a271d4203e444c87bd109e12e4291851d1d563ab4274c4350d06120a25ccea101f2068474b819f144e022403388990f7a221c3da91e90d1a3a743c48ea306a23a941a684b906f23acc0b69567006200740118029000e350c4518eaf115e3a7c3e9868d1d3a077c0d08e9706f23acc0cf8a270062001c6a187510ebe17c42f785ad0b623aac26682830736100c20a874f0c2213a475648af83423a5c6a1800702da559c1bc8eb31d4212e43c4834d0d1a3a741a88ea511463abc07c819f144e022403388990f7a221c3da87d1021a22bc3a885f10b625c8a457c007081a1adc1cd8e0a914700a40118031003a00bc3b38fc31f5a103244cc1a11d2e1a3474e878906a23a941a68ea109720de4759816d0da23aa4018801d004600a400385110a163abc75587670d6e1f4e206936511311e2675084b90d1a3a743688ea903423a5c3c48ea50fa649ec4528dfc8fa73a8407c87d28f774b8c7574789897203e43468e9d03423a5c45b86d11d52068474b80230052001c280850501ce3ab4083898f1bf912e607c83791d661a3474e81a11d2e067c3688ea9144e043400382e705c23a9474f8351073a12e43e9817b0a2214142d68eaf1d5a1b8430c920a86f31a3474e81a11d2e067c3688ea9144e199c28983790f123a8407c88a306a22d4c752478986f21b44754868d1d3a199c0d08e9705aa5bbc74f43798da23aa43468e9d0cce068474b810d004600a4003878906f203a407d80f90d1e039c7568ea106a2146c28b8ea51d463abc7558419257e22ba1bcc6d11d52144c3468e9d0cce068474b819f0112019c51387bb0f7a46b4427837891471b44754851303423a5c0cf8a2701121a3474e866723951e263688ea90a261a3474e866703423a5c0cf8089144e0d348e5868f8da23aa40d08e97021a008c014800701d203ec0738ead0a36145c7578ec51d551a363688ea903423a5c0868023005200bc003868d0d1e03a407d80f91d5a3a8416b92650a9a49f412185171d663abc1a682511d563ac432f8ec48d1f05b4346868f03423a5c0cf80890da23aa451387891d663a8c12a82531d6237f432f92428f1302240d08e97033e289c0b6868d0d1e043401782e504860d348fe468f8da23aa40d0802f0a263acc1728243063631b2346c16d03421b4434693a70d1d1a363468ead02da1e2417188a303423a5c0cf86d11d5204340118029000e19ec28e8eb101ce4d44083879b1bfa1f0c923468d82da1e2417188a30cba068474b819f01121b447548067144e141434687bd1d66213c33d94e71d61228e36881a101f217b475082510d1d1e263c497168fa7068474b8089033e043451391fc8f1305b43688ea903423a5c0118029000e1a6c34782e50bda1e24280850501ce3ab49a88109020e1e6c7508dfd0f86494c0b4834d2e211e260d086d102da1a6c34782e50bda19740d08e97033e02243688ea9144e3a8c12992431bf91a3eab38f3f0d1e1c0409746d183423a5c03388a31a861f4c3c48e9d168e3a640cf8a2701123af43dd88850d163acc32e86d09d7b1f4c3c48e9d047a008c014800701d203ec07385191d592d1e095812d0ce91e260d08e970f12069c92a4789806200a4011801d03423a5c3c483511d4a289c3e9865d11462d4c1a680071d462d1c750841908064d944558ead01f6479c74f93e718db157c0974b4783423a5c5a38dfd0fa61974513810d01f205a4ac6914102b12d4e16c82df1d423a7c07c91e6968f1e240d08e97168e2abc00387d31146068474b819916a649ac75680fb0cba350c751826504be09ac7508e9b1d62529c44d80891d663a64343868122d52d4e32e82d9047a0b7c7508e9d1d3e294e07c96f69147228c6fe878903423a5c5298b479d4a0d44557d7011d39294e4518dfd0a021f4c0118029000e294c07393ff05ce58aa529c1070b0e3ab42838eae9147068474b8169017203143e9865d03423a5c513810d02b24504ac68e9d0d165c8475948639d4a4ffc74f480183423a5c0118029000e20023e9c0310fa6124a400d30302123a9493283511d391fe651390f91d3e022c92547d383423a5c513810d003a034c28085250a3e14647578eab1d5a069c04680fb109244bc0b48dfc8f13068474b8a27021a1e2428085250a3e) (q (ReplayFast.packedGroup 6 0x3acc28e80e705ca0b841738e9d1d3e3a948d587f7101a202cb7547cd9d5211747568c451d6258b48d191a08d1f041c6228eb10d3e01b400386630cbe3a7475982e5241911765578c451d62117474b868f2e360b0c282849b0cc65b1c43291e10fee4bb222ec2c301f23114758819908ba3aa4282849b188d11760cc8c451d6203e43e08ea31136097c759845d1d351f0628392548d1f184465546839d523a743418e9b0f823accb5d88950d1d1a0e161806b01f61404b558eb30a4614a47558eaf011a10d4341819d23c6478424147c18586148c75585291d5e1a0c04680fb0a025b546fe803d033a492a240ceb30a463aac2948eaf011a01ac07d850103c207a474d8e9f0582067424047899d4203e43c481e103d23a6c9a38e9e8f13147c75585251d5e149c75980f9016a090c1ba971d094e1e221bac1a703520dd23c4c065011a0b1c2808f9d2496505401b843b22750f761cd83dc8e7f05a4b6d46d1a6223aba346c0e900f913a623d86ba87bf00f416380f91c6201f474e879b00e2480c00382c727da38c474f95b71d390bc6758835f1d423a8c17882551d3a09840838dfd1d36147439f83df0b3213a475445a98d6e023475545998cf2448442c86b1088e1962274c73f058603e405a80071a8613a432e86b10c5e153474b8169238a48ec00592dc8a9b058c2c285912a3d13a60ed82c301f202d4003822d237a1e6c91d81692de63a5c1b28ea5033612e21efd5dd1d5e0094b5f42f19d463ac49198eb106be3a84751826b04c237f474d82c301f2147405a85450c323abcaee82f11d2e263c8e28ea506f3022c0448e9f28523a62178c51d0a8a150403480b5000e350c037816306f20d842c28e9f0ce20b841784379811602d4003858b02c63abc1a695dd033a48021bbc43b10b10bc617880e686bf5bfc75842f1922225142d486b0839f208474c41a1833a50b20aec1090a9900966fe816901720314063815d00e2009474e8ea11d46068475296f5069a46ca0d0c0b9018a01c40c7d4c91d3905760c7800702ba0b6c93e418f816a00ac00d802d012a1a7c7558eb10a163aa433c9474804b036c0b480b9018a02d4003807100e63a7475488a5131e142c012834d1d4a3aac03f8e530ece1e8420789ef081a1fac9fe8e9907365b04307818e82bb37f475080db0a02001c073815d1d3a068475282f107be18641a684111bfa036c0628501000e350c30681cf1d325adc3e5842b252e3a7c35a943d06be3a8a178cea5082237f40b480b9018e5c44a9f8eb11d3619ec91e90f92da5073e28087c11d56142c754868b0dcd06866fe815d1d3a14043b3861903421f04755850b1d521a2c96641a1800e1d9c06d93fd1d32063c1cd96c30819057606d81690172031406380b5000e22944c7834d1d4a1d9c729840d081e0e6c0ae93fd1d32063c30796c125c61fac32e958c831f031451585ad031e229a0aec0b51a860ecc4f78eab0a163aa49718e3b267d036e17282e71d3a263c75240b59a861b4475483791d3204ac09680b50a26144428585051d663abc7558ead0d661c1c3b186190f8102d61bc8e9903423a5c513810d004600a400381cf1d5e02d406d8eb32d4214a4073815d1d5a4a1c0838ea11bfa05a44e9415d816a073c75780db1d665a841bb84e91d3a1b4475481a11d2e289c086819926b212e44248dfd0b32578a06dc6d11d5213a474e8667039e3abc05a837703423a5c5138199097102d62748e9d0da23aa40d08e97144e1a3405a87891d66199c1198ea505b20b7c7508e9f05e246ac75687fd109e50cc6198eab04423a9a05ac0e509d23a740e78eaf0da23aa40d08e97021a02d407d80f91d5a3a8440082db05aa05747598e9f0f96199c06d478989d23a740d08e97144e043417382e11d4a3a7c0d2835124e51a362748e9d039e3abc1bc8e9903423a5c513810d0b8a3aac046868d0f123acc1738ea5034a496a3c4c3791d32073c75785c51d5616b42748e9d0da23aa433394348d1b03940e78eaf03423a5c08680b501f603e47568ea1100205743e288550d191a3e9f28eb089d313a416e8e9f0116289c16b8ea101f2068474b806705c63a940d291e30f8e043442488a72bc6094c6fe468d86f23a643688ea90b5a171445f8eaa89d3073c75783791d3204b409581a11d2e289c086802f1a860ddc2748eb3004e5a84121834d23fa0694b788ea489d313a43468dfd0da23aa4b85952e8d1b1b44b818ea889d3073c757837703423a5c0118029000e3ab428d80e70332041c6fe8169039e3abc1bc8e990da23aa40d08e97144e043442487b7011a12647558ea70b8a08821bbc0230052001c07480fb01ce146c75641cf839e3a741bb80f92e310dde1bc8e990bc21a341bb834d005e073c74e82e30486350c096812b004e17b474f808b0cba068474b81a70da23aa40338a27021a21243de884f091213a4af145eda7ce48643bb944a86ef073c74e868d05c6068474b81a70da23aa41bc8e99025a04ac513810d005e350c9b187cd109e17b48fe808b011a003c74f8eab0916197412186b906ee1c1a2f6c6d11d5203e42f6868f1d421f4c759468d839e3a743688ea9004600a4003868d0f1203a407d80f91d5a3a842a682d71d661a3c3e9c65f04a23ac23c4cea50f121b44754810d03423a5c34693630f9a213c3e381cf1d3a069c1bc8e990256) (ReplayFast.packedGroup 6 0x72416e8e9d058603e422e8dfd00ca036c0378ea90a3e3aac04687bd1066149c3698eb2896f072416e8e9d058603e422e8dfd00ca01bc754851f1d561494757942d10122302141c1cf1d5a036c0378ea903920b7474e82c308ba37f407c8065000e022c0ef91e7286e478c32e8807110a1e7c1ba8ea7087651cc2498eb301ca032414186d3081e0f549608ea486eb00fc25196cc839f036c0378ea900e6072416e8e9d058611746fe80f900ca001c28c81cf05e21a7c07382e11d3e022c1ba91e323ce1e7c32e935f22463a9a1bac1cf00de3aa40398519000e0bc434f80e705ce3a940d48ec31d5d073e0378ea90a3201cc22e8dfd03920b7474e80f9000e17c42d493ff1d3e073c32e91231d4e00fc25b88570f3e1fdc03c8375235112de0378ea90a32073c32e8493085e16747558eb3000e17c405a8e5f0b5a12dc75781a303063a6225bc59b2981073e2ce8eab00de3aa428c800700e617c42d493ff1d3e0b7474e81df01b6072416180b523561fd48f4885505060e6c2a084cf096e16b40b981ce8be31674755808d00de3aa428c80db00e6072416e8e9d058603e4003868323ce17c4431468383920b7474e82c301f21674755808d08ba37f403280db00de3aa432e91231d4e00fc2c7897d238517c606d81c905ba3a7416180f9016a001c3e991ca8b53066c752459d80de3aa423d865d05ba01bc75481c90b3a3a9406d8e9d058603e411987ce8b3b01bc754851901b601cc0e482dd1d3a03e400393ff1d3e11ec32e96f70b1e08a62c38e97034e3aba06dc2311d2e01bc7548073039211746fe80072e423acc1148eaf0a0e14347568eab01b64742114c06f045108c6b8d806f846203140374231816a001c118834d254a06640374375869a02d40038155254908c61ba8ead08ba37f40e480f905ba3a7416183df0ffe0bc4759878309323a9c1188eab0903145c42143df8cce1672037c48100de16a428585111d560f7c75745a986ea3ab40e482dd1d3a0b0c07c84b90be2167633182f11d650f7e1ba8ead0a3611746fe800723a2167424c96e307bd16761ba8ead03920b7474e82c308ba37f407c8e311d660bc417086631d3e46ac3fe91bd109e1e6c24380092b4d12061ba8ead03920b7474e82c308ba37f407c8e97090219742ce8eb305e21ffc28880248b3b072416e8e9d058603e42ce448183920b7474e82c301f21204759859d8a2617c2240ce9706ea3ab40e482dd1d3a11746fe82f10cc6127c5118e0123ae00960128eae87bf3a9c273853e86eb11f40e482dd1d3a0b0c22e8dfd01f2001cb5d8683093a141475987830cba0dd474f809305c2039c0378e97090216a41ef4481834a1674752437585ba3a7422e8dfd03920b0c28280f9093a1e0c32e96bb1d6611f434183751d4a0b9c240859d1d2e4c640488eb68b3b069c3dd448185ba3a74045850508ba37f424e81c9058603e41efc06524c10dd616e8e9d03be022c282845d1bfa12740e482c301f20194930850508ba37f424e81c905ba3a74161837504561ff48de879b2b4e00249994375834a3a5c1a68c7086bf480c9f642dd86be0b7474f81c901f254fc9a38e9a86bf01c400384811d5a4744755837506be3aa21bac4811d5a01c4003851901ce00b434f8eb10cfe4c9a1afc4811d5a01c4003835f1d5e146c073869f05e23acc758851b039211746fe85452dc60f7c7d3435f89023ab40e4845d1bfa02d4003835f093e3ac41788eb306ea0b1c07c845d1bfa01949b9879b016a001c1258e9b24761cfcb794537899e12d21afc50b011a12047568071039203e422e8dfd06be3ac41788eb3058e0674925803d1f4d0dd61ba81a725490d7e0e4845d1bfa001c34f80e70a3a3acc32f82c723b20d7c751448180e20724174845d1bfa001c9d38eb10d3e129c07385370f123aa444a8eb3090214a429182431d5e3aac1a683752db6360cada8005109e1e9411745379d6214dc2488ea88a6f072444a86db1d650d7e41681a71d2d07260e48ea0845f1274b6641c986be1b5c0e4869f000e19843318eb31d520b6c95541c988ba37f40e4807100e603cc74e8ea9093e3a8c12c8e9b03b600f403e879b108a46f411680c7091107261178eb30d3e1a6c22e800703921fe474e86930a6e47340738e9f0b3a0b6404591ab1d4a1fdc2c397211d963aba3fcc1c90d3e11746fe800724ca124475482451d3603cc3fc41c983921b5a3fcc45d1bfa127c01e850126cd07261178eb308ba37f400382d10a6e473474f859d235646f43cd81c91d52144c3ff41c988ba37f4b7e845d1bfa072403e453785a21a7c22e8dfd000e039428087f90ffe3aa445585250a3e3ab47578eab094e4bd429b81a30352077c74c8ea51d3e0ed4a1181db1d351ffe24f87828ff311742ce422f8d3e11746fe800702ba0b6c75680e701f6129c28085270a463aa47559251109a213c8d687a526d600f474d82451d3a11746fe80b5000e08bc03f834d2de51a3e16391e288bb5b2cb168c451d621fe4759869f00da11747568107000e1a3c28c80e71d362abc6228eb1057e03e433081db045a45443fb8295101a3a7c46082df1d491fe66228eb10d3e01b422e8ead020e001c347851901ce03e417482e105ce3a94208962d0ffd1f4e1a687cd86a24a921eec3dd03011a3e22e8ead020e3114758869f00da001c754868f0f9a)))) (q (q (ReplayFast.packedGroup 6 0x2d60c892588013141c07884d50b6205e43ec91c110b61eb42598009013901be0379077053640f2037c29f052e40ea012c0fb263500561e495ba802324547458cd2801b1b9c29186c0800f13ac0574005897e4d72001c0071d3a5c2c006834d000e3a7422e8dfd000601bc750810b058e0b040028eb31d3e3aa417890f92e121a6c344947f1d55003600a8e9708ba37f40b4800300de03a405a800d1d42042c16382c1058a00147598e9f1d4a3aa4178849f00fe50a43cd91bf1d3100360038e9d0006005474b806f001a3a7c0f586d4801b003475280071d3a005474b845d1bfa05a403780e9016a50a474c87b32501003603781091d5a001c74e80151d2e11746fe81690006031c06180e90f6601e43cd87ed295d001e7518003059e3a941688eb300de03344308ead05863a8400a8e9708ba37f40b480e9000e3a6c91d87a510d2099c75884a7001a5bd47308eae801b000c00a8e9708ba37f40b4806f01d2001c74d923b0f361f0c061834d02b5001e00182c304b23a82002c003058a3a941608e9f058e3acc1618e9d2d864442001c00308ba0724037810b001a3aac0c78ea9002a3a5c6fe80071d3a00143cd87c3237a11ec32e96e9114d003600a8e9708ba143c2868024800b001c74e80151d2e11746fe8169039201bc08580c50006063c75480e900f200340028ea72246197491a958c800f5bb400a8e9708ba37f40b481c91d42031403780e901a2001c91d879b0f46480c40881cf1d3e202c0088ea4839f1e8c408879b10a6072475080c50006063c754806f01d243e4888865d1d665c54460840f1d4a53e43a886ce8393000c037810903923ab2062c003069a031474e81c9002a3a5c037845d1bfa3ab408488a51d4103161a680c5002a3a5c03780e908ba37f4a9f8e9b02d251f491d41c9831e1f04754418f802a3a5c22e85050a2614447568025804a3aca001c0151d2e11746fe8169000505ee18895cc8023077413f40038006004405a83788023005474b806f033203a422e8dfd00ca5392001c0151d2e01bc074845d1bfa3a940d28169031e5c6403780e908ba37f403280151d2e3a940d2800323c61fdc3e3817b1d3a0d442428011258905ee0bd80151d2e3a940d2845d1bfa019403780e9000622343cd800d1d4e072401b803d1d36078403780d1019a032c22e8dfd016a090c32e80352a5a10ec755824b1d52476475841c982f6005474b8ea5034a11746fe806500de03a400180b5000e5bcc8e1400d88ba37f401f81ce800705ec75280151d2e000c00681c91d36073c3cd91bd090a54fc74e41cf80de03a422e8dfd016a001cb798078839311746fe800b002a3a5c03780e902d20d520bdc0151d2e3a940d2806f01d2033422e8dfd016a0d340bd8e9d0392022c046800b1d3e3aac0f481cf1d4e46e474d816902af055c8d8923a839f07240058003069a005474b81a500de03a422e8dfd039e3a840848ead094605a4a1d807a839f07240448e9900160d3400a8e97034a11746fe80b5000e05a40ab87cb08560f720e4c34d002a3a5c0d2806f01d211746fe806523c61f1c0e480151d2e01bc074845d1bfa019405a80071d5a0424750925323be5b8474c41c988ba01bc295970b021505ee03780151d2e089475280e9016a001c39888b7070a3a6406dc3170301005603780e908ba37f403280b5000e00540848ead01b621140f6817b2de61cfc7518e9d06ca163c7528ea903360b3c24e8e1282f707b406d91bd00de00540848ead01d2034c068845d1bfa350c0bd834d0e62072474e83012352073c74f831704520b441678eb31d4a1ad41fc87072dce165c754422983923a7406d91bd02f60d348d48e9f00de005418081cf0e6207b4074845d1bfa0194990822b1d36003412c888d1c42065c93f41ed80de07b400a41cf83923a7406d91bd02f60d348d48e9f10fe01bc00a81091d5a03a422e8dfd28463a6c990890f03da030c1688ea51d6643dc3b387511d5e18442f741c9a7d605ee00a86d72e36036c422806f002a042475680e908ba37f405a849d0a0a3a4cada8eb31d561adc74f82c90f6e067436840db802a1b5c3cd806f002a0424756845d1bfa163c2c58ea91d5e14140ce817b059e3a8c3c28ea4802b5c6c75081c91d3a0b0c0e7879b108a46f406d822907be08b400a848684531174085806e81b7073c3cd8ea103923a74161845d1bfa127475683df0b16036c75741cf9d42072474e8cab058614440ce817b80de03a422e8dfd00ca12e41ef8ead093a05ea0e4c0b5000e4fac0b1417ba4c2000c11740db8a22211403780e908ba37f4032848b001e0674446406f81b601bc75482310451036e0e78ead01b601bc754807303920b7474e82c308ba37f407c80b5000e0a0c74f817b1d4e00fc251837524961e6c046800d237a3aac115851f069a4ffc3e68ea482f70a0c74f8093039e3ab406d806f1d5201cc0e482dd1d3a0b0c22e8dfd01f20194003843b02f6478c0468eab0a3e4ffc0738ea505c25be40378ea9011a3aac28f912082f70a0c74f8093039e3ab40378ea900e60724003817b09264ffc0738ea505c25be20bdc7f708ba37f403281c901f2036c16e8e9d058601bc754851f1d5602343da87d10a4a3abca16880905e6103c07282831d3e001c25b8ea50b3a1d442059399069a0e6c1da822b1d3200442cf817a8b3b) (q (ReplayFast.packedGroup 6 0x6463990d7161d00665f2801919a630145ae401997ca29fc36284cf078e0f2c3a6874b0e8e0a4c1098f930c5e195c34d83090ab641c432c915d28220064888952d006e435c7db8b2116b62d7c38a83d51f9e1e4c160925ca29f1acc2e44179861254f40c5830907aa54f491394a5034605e289fc44f05b92f961e68beb079a2f945eb511d87aa463a838c55b0c0226ac394876d206e06b4b544be594fe0f3431784cf078e0f2c3a686570d361cec45988b11176209443691071116084c7c98659089e159c3778be51e5718043948be124592f965e28bb317da2f94838953c97cb17842f98be525ae2edc0e58adc97cb2ebc5df94a517c932a62f986228caf18bc32b8f2b235d31fe5aa8be719ea435c68d4a7f8d8a29fc1e683c716aa31ac5f38cf5199a301622982dc97c3162c9a793d494cb29945f04b839706301253fc3cd078e0f2c3a6874714fd319e0b693a294ff168c53f8ab9156b1804b3595d50e524d3ca294a7f8b4a168c3628ca90e262ad463f85e127aa05b453f8a65978207445324a7f8d8a45ec459882518ce343c58681c514fd343e1ea959a98cf1b147b44ab598ce2d345f0957f156931fe362918f22f622ec4458d0f25ae0f5463f4d0f8d8a314496b8c66995332a468781d1157940268048b548f9357bc1cf81170f9246aa88dc60928252ed64978bb4a223216c2e750778256061a834c3d922e9067e0cb819ea0a35a34937503d89365a8a81dc70d2d3d1306260967a9fe30f1cb084fe78a16527a7edc4d12e093f5625396d09a8704246a1473f8bb61cfa7e1c505223907ae1e681ea9f8304249874fa78bba52e27cec0d52c753cfe1c596249e5b18d4b0e41e783ce57a2780c0eb2be53b9639695ca9db3062cad9407180e256da755c5db1d55221e3ba88869da317549c84ec5810e3b420c4c1ab03113b0e357931e9d83040cb1f4ebd8a42550a75bc31b29213ace28494869d630fc4a2e4eaf8ba648c2756c7312a013aae3be93e2888b10ec222857e923f247c4e74e2d8d761b042938e2c94ef29dc13a4ea98a3e11ec2c18675227e3fd2753c05b22f1067e0769620822f067c08b4ea580b210f427784749d4706b49ff441d882e10743a7409b81de4fa404d4ea1892e5ad213ec1a90ea609f24fcc9f92175170e38286fd2656170c71e4e9f87162212120c24103e53a762ed92949d371cac96f831707f23f1274cc23f20053a5e38591149d27176c9c64e8b87a6062caf74e5f85ca09d2709c3cb05f641a2705caa721f20ee2700c47108ee01648994dfd9db239a26c1c08700ca03aca5f4d438a3a1512406c7f7101a1fca655c38302c5329685784c50309320e649813b164931c63038c710b9a17240d686fd0ee131b66368c718e8a20fa636c5cd0b924d2437e870126563f6c3b893e70d85311e36c935c988b049c1904c39898a588c2b1814900ba015475f4c338d821aec17086e697ab15ec42b4bd18116481a5b1c05d28a1214e4298b631d752d4e1c4814a804f034c06880270dcd2d1e14781f2966b0c241954ae78d5e525a570cfc902d23952557c26d154f0b8c1214a8582e257ba537c30f28bd299e70a86bd0d070f4434148a9861622a2518c601144f156c9ce4179864a54f408892e12a7a05e49f647b1808a116c3d8809c931f07b44bec7012b41245646588c9102a209441a8a0b2a79243e518917a91b3521465d845519ad2306180842c917f4e84acd48b78a0a4d62457c19903ad228e09981371631226e90d832d026604dc58348998aaa1314b11857e83c318bc0f68f3b1d7e015c15581e0912b1dec1e494ca910f1c9c2fd86e38dc61da2442c777084d218e8c388619192209443c918c80e701cca93485b8302061c0d785c890af01747f8847690a7025c5b18fc1053e3f52421c01f005e0522419c02f006650448c88476905b0174977482195ce208409a813b14cd2086553813317a9201ea8b873890031df4a2647ff8e4e1db23fcd2b10ed91fb61e983d919051f6628b84cc8fab1434a05422f845e1414a4d47d380ca0b0c8e147d182463f9a3e7c3c7051259dc82847cd872a4f6a3e0c8d910091ef69ca821d0cb11eee02a80aa8f6f0874141c74d05061ece9e483488f131c3ca9087068f0b312c61c47838d820aec291946c802300443c186a30d4234623c1d4f51a351cfe37993d08daf00cc14882e10a591b5614483c705751b4e1c5837e8da343bc8b98fe28d9f0f34a9083488d2711ac510468f8e8a13fa344c3c92b72016cadd468384f20e7a25bc4b70d050e76855907d073a4092341c7131a1517c61e693bc8b530f34107931c8b3f0adc15e874d0d6e13ea2cec3ef262912de26b8d028967182ca834487806200840a34485890a04d409b8ae8890b2cf40998bd688bb10ac59a813317a110ae09a813715c10f7e33f847a80df01bc7808ee5052a3bf21eeccdb0d8a34121bccfbf276d0d561e1818086a318d431786b085e71deca4b919b04a21092178c10922510b7609d91890add0a0e233846f0afa545213fc70f2b0508c626586ba82f31f540bc422d85121b02115cebf08c608a601a863d051e07b626286c083d7086c0a2834883c302a40818888839f1d140e4c4f7249e13f20c7c74d12ba0d2c0908055015617740a4415b84263e4a066c14b13e9031e08f8182818b03e434740c394de2a141eb83d914f1) (ReplayFast.packedGroup 6 0x4f5a0e0c8271056326c648881716f2276454981710a965a6443588750372070443b91f70fc6206c2dc85b52b364e2459a850d07b6136ca6a482b904e1c4c4158a8d11e22a2c53c81710a9604ec2b4886b10ea441c43b91f70fc6206c2dc85b52226566c9c48b350bd20f6c26d804301da48e2415c1331f463eec61f482796362c645918adb1fca28ea40fca4f146a19d451c4817902e58cc09a813317b1205e5558a4d027629aa3c2cbab24222e6a3a0c515058e06740e391a489c303b404f44aba0ce227c84043df87a657ba1c7d01117d5074e1ea83d315fd02e6642845318f9008e809900d1f6a2294721401983a6180c2f983c7017206fc39880230e9a0f2c5f080190b560e3caac96a9098a20121a9c45705b900661a981d30e9a0f1c5f086030bfe17cc05c81bf004600641e683cb09c2052c1e585e111e60f1c3a687470e4a0e3c54f89f511fa095c1bd83df21ee44ba1efc4ab00a2020415b82852a710d4e0e985f300460d3e39985aa83a7074c2ad874d0b9202e41e393d5269e4ee4398802300320f343a3835306f60f7c3a0939d069d19d68028d0e86a702e43a6802300320f341a945478e9619d41c243538ab617241c784c5069f2a7c5e7848519ae3eec67441d381720f1c3a693d5269e1cc43a581ad2d5250f431a922c837f156c3a6874b0e8e1804b35914f20e102e61e383cb0e9a1d1c05c860117ea26aa05cc023079a0f1c1e5829306a6228c46480b907a60f5457f8c5f02763eec3c28c1105ba113c22b8f6f170502e614983cb078e0f3400c802306a6232418488a3080a1d345f085ad0e8e06fc3079531269a17cc2d3862302da0e640a5959b139a3f848548f81104e2ab40cc891f069e22d405c8f0322f6151c2758c18837f0f2c55c88c911460a4c1e583c7079a008c1a9855b0b5a1d3450581cb03a2074c0df88172b3605b42e585e111aa28da40bc29307960f1c1e6802306a6232418488a3146e151e412883710562334413881f102e4ec48af8fe30652104c4e782d10a8d282e18485ad141623542f0819d27aa05b47f488271056205c40f88cd06524ec47f181650a2a247a505caf5038629ca464c8a305260f2c1e383cd00460d4c2028a0b17522b5c1ea88c903962e82464cad7173a169c0a583991192295a505c8a305260f2c1e383cd00460d4c5058a7115da29b60e18a6c9417228c14983cb078e0f34011835307a610140a58ae30b4e29ac5758a0b17b12b8e1e688a3177e298c0e18ae2977f0f344518acd83963d8a451c3cb079a228c56d8acd178e169c52d81c5177d2b361e683cb11462e6c5e48293078e008c1a98a718e360f643a6918f0e72178445993d5104a5662505c399119304d47c048a385260f2c1e383cd00460d4c2ad874d17de0f2c4518c0b15e229c42d381c51805228e14983cb078e0f3401183531192228c2d38cb518962b32451c74d11924f540b683cd00460a4c1e583c706a62ae41e59211104e205c5908835114604ec54548c9879a008c14983cb078e0d4c2d688c8919704ec51d48c98bc20f2c659830907b245d44648825242245d446488151196282c1944acd8796008c1e68acd18160c243a693d502da4664af74bef97de2bc486b8c0097df1c5c39c8fa3116622c46418825220e0f649088c6722e90d4e3a68be106a631345f7871b17562c041838a792afa2de42d381c518850d4e1a98c76975f072c5d74c7798ee29f40e58a3899130f5c5fd4c7783a2070c5854353880a169c1cc835317322fcc5fe8ad994fe3eea1a9c35315b22ed60e18a5886a7052c1838a7f1e663e041a983d7176a31da53fca7f160e04dc51c4a7f827604cc53d491598b62c3c09d8bb291ab0f4c18589151cad151e8ee87ca804716942a384bd0e9a0f1c2ad874b0e8e008c46a86012baa41c49a78f31277123561e585a3180a168c2a3855b078e0f2c26295a1273a05b42f08be511aa32846348d170e261e6436586bf04f2489246ac1c503a22c820fbc1d1194d008e1e683cb07320f1c1e58747191210142a384bd0aca00642ad874d14fe588c2e485cf269a444451086030b0e4d3c01184ab11aa27d406181f7214a3f8484590a31cd213cc28580f926b2429a46ac08323462352644c6012baa2fd6394876d035a1fe253fc4c50a8d27367c081651fc107de20280c31f023f84781810f03ed151e2d18019153e337c0e28b2e89c32cc464481cb19c10b2e16782cb209912ae17a82fd2a71006653f95ab0e8e1d341e383cd14fe00642d284cf156a156cab883cb0e961a6c2a385a30afe551c5f0844f08de193c32b840507322ae45f294fd0e6e22e44288c0513ea273447e84ab1902070c59544ab895613842978f0317ea3282602cab71522072c525465793c654ea2a3c7470e9a0f1c1e68a7f0032169455a855b2ae21d2c2d194df090e151c3178f872a75151e34d83cd079604c41e38ab917ca53f439b88b3102a195c2a38be31f9a31a22a3c3cb0396151c6404be59a2a3d5c5ae4657879604c41e683c70cae151c57195030651151e1e6874d0a5e151c31785e11f0e583c0a34657947a2c540e88b2682f343e412182e52b5100661e38a7f0032133c3578656803329fc26785ad078e0f2c3a6874b0e8e2f9400c8cfb191e316c3178657061241c434d873b19fa3edc45988b1117a3f344129107107605e200ccbe5078e))) (q (ReplayFast.packedGroup 6 0x12b404b844f09fa02e2465c019079621ac16483c71196326c58d8c410b4a322c4988c9706a631ea498c8cb00320f2c1e382c9193616946458c41163621ac46dd13f1edd232e16483cb1962232c2d283cb191d232e1e583c710d6232c43a881b1f4220d446d8b00919750ac465898891e7518c4c448e9977a2b6c0b88baa9193061c0c28fbf025a00c407188bf89261682451c1af03091c4631a903a8dd3070c55b46838396070c53145b783a2290a25bc137104d0b2625b85b710d622fc16489530d421a8c34183cb19591a0e1e5815b194d12de43588bf06120b2409e80190e8e20d4409887723ee228c0e586831f9a461437487110e2a12dc0b883a126fe16d42dc83d104f21784256876d25f2344a341c5b70d421d1c00c82c910d622fc45181cb106a206c45e881323ee21dc184813d1f4645ec3748711096e05c41d085b507a217843b686831a25228e43582c9117e20d440d88bd0b6e04f446488a30e75232643582c9117e20d440d88bd0b6e1cec8c588c903a229222dbc5b711d2072c0e88a3c91d30f2c2db8b15038a2a1a2dbc13d079631f443588bf06120b2400c85b711e605c447448f3827a2c9a2dbc5b710d60b2445f8309003223a625b892e8b6f21ac16488bf106a204c8fb830907420f44687937f10ee23a409e874704f23324394876d0bc216dc478c4ad25d123a609e8cc5027a0f2c650886b117e0b2409e8835103622f484c8d1110d60b2445f8835102647dc09e801916a21a0c0b88d028d070c247f48d0f18521a0c68b47f38a9e474c3f948bf878e04f445f8c6891b7071453c48bf87960f1c62483c7027a072c45f48d597e23152435c8d5027a0f341e5886b14c6072c52d486b827a0f345f181c511a9151e0c3812d0062151a164c86b05920f3453442c9879a0b2424248d5879a2ba2335c6ed0cd50b2609e83cd10d60b241e588db0e9a0f1c1e68019027a04c443589810aa615fc46a846311d2151e3989077030a3efc07181af2a0e06b42a3849291d3154c349857f08c6258ca8d88e7101e3ae2473d51b006a18f475c48d58e9a0f2c1e383cd003204f409882c910d6235484388e715be070c52f48e78d8a299246ac9810aa615fcaa3846f11b6244446a48db97422b5c0e58b9a91ab154ca8d8eb927e24e54407818501c606bc2499506913712b413c92e890d70f2c44d83cd10d5233631686588d071d1c36c94670d0658aa464c15b2011228e35186a1169a056c5a7489b9136074452581cb113704f455b813d02662d42164c3cb078e0f34164889b027a228c45fcb0b116b074451c48a387960f1c1e682c9113604f45d783cb078e0f34164889b027a04cc0e58a7c91372c045d5813314f10b261e583cd059221ae5908bc502662a42164c30b0e2e0a4c1e9910322ce22cc45889d1104a20743e290fb06ae47a40efc2c903be0a02431c5230999207e7d88aad168204cc5ed480f8e061c043f1c15f025d19d662b86c518d517a63628c868bcf1b749ae445d82e2511441a445182e2152c59c95ee87b72e64577813b17e50e8e02f929c861b071c93b41d98406084401a41d381f20bb440781d8838f074c0e38b24856f4574aa841c787b22bc20e0c45d154204ec530417582ea29fc52c4175826604d45d641738ce6448209ec60f00320f341e382930b4e168c0e082b70ea2071c574830d0e261ce40b988b3117a290c5208a3911be236c51e881f104a21b441d8827142204f418483d5121e489c0ba845101f20f6a186cb4b102e2cfc4138b1082e71c4c39c88b3102a226c0b98ad9160d05ce3898739117a20ec4598825102a0c241ea88350cea4474913839f221604dc22e8173039a179c16381dd126e2f420e3c2b70382169c1e685a300320f1c14987e30386298452c8a6b07aa05c443185e90bce1c4c1ea88e70e72442c0e388b3104a54f41d1830d059a2f423f1c1c30fc6205c09d8a7f0cea05c455047e38fc62aac9928a7a8fc73eec5598a8313120c240b8886b23ee54f215bc1c10b46169c00c83cd078e1d343a382b70fc620dc09d8fbb11461ca42fb876d07a2070c5598a83131205c445f48a383862b1241bc1c315511f8e5eb87e311d2205c7d8813512021ca42fb87690eda298452c8a5d05ce0f440b888371146100452b95ef22d2440a41bc54b0ace21cc45d918b106d228e2298a5f1057531431147e3976a29b439485f70eda0f443f181c314d51f8e3f181c314c11f8e4c4817110d621cc8fb88bb27260e8215bc3cd15d20f342d389310382168c00c83c70e9a1d1c3f18b41160e2cfc520893d0e5217dc3b4876d06120b9c1e8882b11461ce445988bd102a209441d8327073e104c0fa827902ca0ba43119167056e147457981030802039a451c715106f1b64410482b89ae3e8a3f1c60f0fc62d2c5218b09096e10ac7d147e38fc62b6458847e3904e1f8c40b4827a31226223f1cfbb026e292a1edc3a1073e05cc0ee93008383168c2d38019079a0f1c1e5829303820f6c58c8b2315b647fc51d43db8b461d1c3f183db21ae322c5458c93187e04cc39485f70eda0c240b8883507a247e23f1c5a30b4e2ef45e48bbb178e296c5db87290bee1da4b4c88731176462c36c8bc287b7168c2d387471936324440b8cb516f2262439485f70eda05c443583d11cb907061e583cd104e0f1c14981c1177a2eec5e38a5b026a) (q (ReplayFast.packedGroup 6 0x3c2e30480e69db73b6c77bcef709aa13447824ef7a162137c7844edb9e16430c26c90b29d5f0fbcb458ca28dc71ca430486e2897712ec4074ea7abca11d2751c4c5188d3a7e0d885a09d1b1ac472fc27325fe09ba4f2c05325fd20ae16d8e5e81bf037c4f2882b072e4d8272eca5d22c9394e4218348905720ac2d545c38b863d842e44cbf860232fa721ce3b03060c7c9a94a6b87224d82057c101015d278e4f18a6a955b278c5564a6393c6298a530c9e314c129964f18a649507278c54148e793c6239a718c9e31d4d07664f181d89c5b278c7164d1393c63a8a3dbc9e30f6d1b3e4f186ce8f7b278c3de483393c620ca3e8c9e30fa1233e4f188ce9a23278ca61428393c60a0a3c4c9e30f11340e4f191d09a03278c9fc4ced93c646e20aec9e302b929464f18a5099c3278cb3c4cd193c6542a667c9e3273533264f19394997f278c93a4cbd93c64b9a11cc9e3047132d64f193fa85ef278c17b4ca393c655e264dc9e32a5929be4f18a6e992f278c9824c9593c65482649c9e3298932464f19514991b278ca8d4c8b93c652c2642c9e326c9320e4f1919098fb278ca0b4c7b93c644d263bc9e324f908364f1820c81cf278c073403593c600d2633c9e3220131861fc931494bb04ec09a8a5c98ab18eca2449e594b220ae5e880df262a0ff41fd85f713c6176c3ba89e5105531365d6938498974d242e646458c82191437840df81be28c45e84c4387be43ec0b68279131d2e6e2fa85d7098a2e6c9ce85cd03da1bf4b008946987f0f44acd43878c6a55d206fc88501be2f4466684510e120f2c1c34c0b82e25a649d095ee941f09e435e488599022cac0e18a9a896f3334228c6c716f90e1e74e8b2b198e071454d40df9976037c507801118a633346618387071e12dc66143878eee0f241c38391181e22141e88b2b08a217845a54c0387de3a7a600c39107924f72507ccd301be33346298a0f19862f3425bc4b71535283e62983c919860e1c60787170a961cd4459886d115322a43218a1081bf32ec6618ccd18a6334c64080df0d3600443228f2d047e507460740df99a61b1c5be854b01be303c2d48bcd06121cec7db88b30c96283a06fc0df0e2e334439b86d92c5622cc13c8f7a97eb08fc79643a19166209480d83a081bf1c54313830b01bd2fbe093920897b7571c35d4bd9943618746234bd1996e1b146664bc78e060c5c72986bc97870a2495e822c8457278c115846b1d7d2efe5de83b52b412ef626281ed0d7e18d49714bbba73a1c042eb84c503da58042e64459997a11646674bb793c62984adf80349737174c2fa87010df617243598b9a8453278c23a95a102fe08a25dacbad0e0d2ebe0e58a96975b278c9484ba1842e4e0a5cec6d92b492e6e2fa93f49733278ca6e4b9193c60814a58863b14c52de61fd86e10ed52d3e39493d50c5648b25a5c6d92895055e07a815696870424932488985a222225a0c43108b52ce62189240966f087415e4b35899a2a82593c5db29d12c963be85d9275d2c7657a83488353441c834415582aa06a48b34b1b82d205946934b158e1a55ea589c5d527812c2e2828482961316b42664b01811a02247de4af58e0a15fa578c5f324592bbe3ba945895db06740eb4ae38e1e244a56dc627285d2b66a54870127392b5e14783be958f15548824ac5971e1b246714ab3848a09747a54aadaaf22212493c9271d2243b48794aa384965982550c6bb0d820b84b024927924e40f47464a9398a614bc62b4a838e164c5c7d6427b950609ea546c18d0316000a545c6f70df204ba541c19103163b32064c509019129fe3a1874b085929f628f961a94f7006415e411b823611da53cc4031fba10321d5d14b001e0eaa539c087011a3b6a2e0c7070b8214842244a7181aa39342044a6d878e0ee2535d1010afd2996a23911888bf211c420845e94c71c1c530c5630ac200d24b5c96b108d1c96357872494bf08b4291938494b7038c2664a5999022cac0e58cc694af3b64aab887e949f18f414386bc949343e435e4a458c3214f2520c3c705120ae24c6c3cd131928e67578622946b059c6c14a0b8ac604ba4eccfc326da4d2a4e6c08925110ece0d683b32d5122260758e30861b033c0718544838f0c340e38b128c272224309939c93571c34983498187d20f0c1dc493da20644247f1493780ce01a47e9406d80da013cb134931890a292c09d8a6891b73d6c00148cb88f622d631a8b7090ff00ec079816b00f121ae04582c123c5203e08485448fc3022c0438ef6870f0fbc1c388848dd30a24ad445ef8dfe1c0c34845b789f6046427b456d8ada33943648b908adb1b1c56344e18d8e1b145c042c9889e02e209ec2870c7a556a05cc2131e75011631e81f2803300641648b5d027a02e427086e8803302e402281cb003201141e385a5017221ac59e8a4b28d20c2445a45478a8e203a00cc0b9008a00642db804509c3072c05c4045803204f41e385a5017221ac1498045168633b46308cbf06a6236c68040458b4a011458581c314f901160228b37148a209a022c04503862a8a022c1710a9604ecac281bb1026206443b91f70fc221cc9bc85b51a1e4e242b6850d09b2011427085ef10fe1e9a05cc86b059204f400c83c707961d344658c43192a2c7465181710b4a3234ac2813b0a96204c40c88770fc221cc9bc93890ada) (ReplayFast.packedGroup 6 0x3a263a396a4802f023400b47b7936a1eda3dec9b50f7932d69bd8cb4969b1aac7444a47963e291c0e88b4ca37f42d485f8495218d46ce1e391b2a377017497e4f53814a3d4a8dcc91309fd46ce276925ea363436c73e849921a5463e3968703231e32528bcc705066645e24a3c705128e575a8d7c05d08f146ae04182bca3431c3c0f594768aeb1c1c22085752b01466638285590aae322c1a351938e1e20b4a4692eea3233934188935b028619a2538c0d714e1463e2478698a31b050c5cc518b842a01741a551898e0a45e67d38c7ca2e72c0c645834a98fb0c4c581869319290fee1fe83fb18f945ae11e8302994738543048ca2a2d331bc34e8c6a9a43347434e8d20a14f1dd41c890a6a2cb329c34e8caca14f221c853515986160e928aac8fd283145461c78c2d0d3a30c28a5d14b183d453e4928a469837306c5d190d715ed452e86b8afaa27f0c1c5fd5135ab3e30a288ec1ad24f1446620281b69857182c9574c078e2e1c546154a578b62295a10dc21b01420af25bdcb7b180d2e9638b8ba491d323a43c25113876606b40a78344a21306d42d0427d8a2a09f2729c3131ca5440618390f29907320c15a50f3827646da1f2c73307c9251e2fa89469e97135ca7e49478766251a721c1af1c853a2631695649d03119c1898b028cd31c347a542b1856219a474084a11d1142eea928e6f093e42ea876c103215d1d5e3898756a1cf1c2c74e50c38296000a755d3150bee3aac65150b194222f7a854c5d32221429e4608aaca1171a8c68e4ce388a6338a843cc8b02f541c6124825f07013ede38586511f6d41a60698302a07b56a4974901b8dbe1332809d5050291403613b836304e1401630085d524593fa62fb86229fcb1a6c9864f6d8d922f3a32ac655180110fe10b931c871f0e3c398870b0d3e1a6c3179383261a3f4c7b692b5180233b4680843f062e2a82600c219040e00d2319c6310c662c0a20dc4651801105620a841a9fa71c2c31795129f8b06d43064fbda326159a32ac43b0ca93ede2b88706990742bc15c4a6f88ca1952106c20d0c6229ba32dc65b08ca320a7dac72b080217f43b64fb1a8f2278a7d6c63b14c93e8e2e9874e9f43154c2d04f2f8aaa17543e04d11819e034c3064c4f8e1a155438343f780aa0af21fac3f507ee039a608c70506e616825fac01905752c0e0a28d1088a32c0c0e58c4e871f1ccc5fa86a318222cac3898a9b1e5e0e3c2d484509ef74b3c2948e1c9edf1b1c5c94f2f8266191c34b4e17862e0f8c7e290e898ff1b1c5694c3b8d8e2e5a5fac733002230ec34d8abb17ea34742d18b5519ea04d43998c7f27ae1c3c1878d050c6a50f2688c143006933161c583010845330631a8cd0987730ec6864c5187c60e2c8734c3b96aa30360e28aba8b2f165c3834c01991a29925ffcb5519ea435c5f34bd19e5a38e4b144a53878e55221f2c3a1110a0f0c1f2869f00222f4425b82fb14a52f2e1c8935b0622455410282150e1e18d43e892a8965315746884a99823e05220e7c4c3039d0f961f284b6927b132c11643e5981e037c6088bff1166205444283a117a20f9449e8bcc87cb0a249f783c30622385c27683d107ca31f420384bf2885294e14482b32b4a18d436093ef04221b6c2618c97196924f61838327125f07d4ae0486187b255dc2f1817110c122a62a588a887430e84669464187b2441c8fb91750bc257bc0b688dc874319041d08c11181e24bc1c78b2b0e26567454d492f98a6303c1858c110e2619045e58b292afa2a623e4c5d927a119066298c0f07421a6c0088c11283616bc3208c808743303c1d08c5301be33541ec9221118a22cc45885e1104a441c2d19211198e05b4abb88dd19851e5e17d95db1f3119161c8898c8743334c65d8c53074230446668c0f0c8a314c1d08c11181e0c2c3898b2b179a1c6e09d91848c8b0e3ca0d83d906161c4c39c892f0f2e22cc4588137104a20743e494048743334c38d8cbb0742314c6088713199a303c185941b0b5e32041c886450a922f4425b85d7098a588c4c6471b8742314c608922111661c6c91088b3104a1b1460792112c2605b413c898f196d1c6e4128c0d2422584c0b68279131e2f42320c3910e3516be1ec830b0e2624f488188b3116222f4797819d104a207441d85152c260d5c52992268743334c1d085af18a630446078cbb0e260c2c3208c3b198519061ec8cc10c82487c662877d180212da2d7cc0f0e2e314c1858c1124420f6445988252bde190465d85af19852a162ed827e8e371c6c1ec830b0e72442c45886cb103a0d5c11285ef27b612da2d7c8c50e6a22cc4368a110c8616ba1d0ca85181e314c60883a119a5190680d8cc087431c4c18580df0fda3cbc39c88b30742330c32085ae950b334c06f87ed17fe22cc4128c0f18a6330c5428b2a8743037c3f68c51181a330418583a09877152c3224c1181be33525ffc73724421c5c6084bf18db61b740734a5988e211dc21e913291ab004485547ed91aa1fb45ff495f807a257a3f6c8d50fda30ea28fc6db28de147c9ae48d591aa0f4c5f88c1081bf333452c8451079629643bb80df13562f427b1c2e905653d2e2a98d1094b33d2c52c4f61825e1a4c01a4209879a15fc58e85590aae086c10480349eb70bd417e80e69eaf57c43114f4b8b46037a799c7270db21dc2798c3cd272d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ca212c07307220f244cf91cd02a6050c212844d042e081464586b1243e0be418082af09760c3489481631a063e8437d954c8977130c27c444d87920e444cf91cd0aa644f44ae86330e060c4c63e83a10d62113490f84bb056110960398391133e0f248e68553119a18dc261844c80e70e441e480732b720c3c39884250b4a525c322d12d299d109603983910c8a0c3c398870f266a1a2400a95b9040a1094a3a81430b55191603983c9087e0e4421286b100e600541e4843f0b5214f47ba84b6884b0f24187823f22fa1c44896407380e6109432283910e462714535c25d072519161c885870e4627142d283c9227a0d2c97e802110b23f7451289df09251096212839100e6169429e8ec3041e11c44fc84b6884b0e4403985a507920d2c97e801b12ba1c0c3828e53227a1c8c4ef842505f20c0417d829123ce225455683f30c1208e68da85a080e716ac11c8e3708f619144cf8391079201cc102821523be12342238ec914d6449c35d4ec98c8a267c71b83c9072201cc102821523be10ec10b825d0a7a482a039c2391c6e191417c899f07220f244ae8ec70e0601cc32c86b09c6f16ac11c864505f214f41c883c91c6e3b1c10b8ec9068a3dd47bfc3e519a53dd679382b09d930e4432282f9047238dc76382170a7a0c4490c4ec792ba09cc18982429c6f267c8e986b08473267c1c883c90472123c2d588cd8c6e40ec18a831322e508e65e5853d04722334b4e8471211923365e5853d07221aac2388e368473267c3228391079218dc81d8315062645cc01088cd048a097411c48cd87920e445e5853d069615ec4668e368c8b16ac1c88ec707920d2c102864507920d1418a87030dfe4d6c1a585530e1e3b246768aa09d93154c2bf874508593b1e1c88ec706260ce4136920d1d8e0c441c88339028a09dc4cf8c950a7a1aac24783a10af627e2763c143028a267c1c883c90686443433482050d62487a512d1d7112901ce8c5807290a728944298ec7124e3b240b388db1ee93cf68bc83489e4f15ecac44e9194962adc7938e8f83223eba004ce271d22383472588f51d1e04440044e958ce62dc273dc16b02d23cf2469ce9511a6389a711ce231cf6126425190d89c47433c73b849d219923de71188f69ef318d45944e3f8e5a18d45b886949c4738fc0b28e229daf266447a8499143b3b5c50e800296533eac59480349e6f11eca39939e9e6b51ac6194ec79d8e059c0018f7f052e3de2763cec71fb20a5c7ef4e23a2da388a71fc16b02d23cd424c8f3691a7392c74788d31c7d48b627b847b05611ede018847685070a0c3db522582ca38fa73dce79092a39ea911d4210d81487e13a920d954e108a71ac53d0cc932e633d826c956f483455b4aaf9972395247bce35155e23da09cce4d027138de4fc83a091ef23dc71b52199cde0e828efcc9523bd48362978a9e8afb15f423189631605482e33283a0a40f177427e51f988e211dc21e852d006218ec36082e1052205249ad45fba3f23aa436f83f30bf629e2900c30d1a86340c9ae50c1a402198433190c0a403415c32f9060a3fb52eca5e4969894a25a28fcd53523eb475c96686bc884b1dec4ef8424a0633cec64d92e892d3126481889691e4132e682b849d20b52dfe1f28cb90d922dfa8f3c00d0d7947661708290a1771af435f80951759423615883a087270f241c9877b085940ae02e90129e37017423b4e85a0563c6c4b48e849ccb423c84684991cc93ffe018802102913c6697e834a924f00ec01c800285630ac44934aaf894612647ff4425955e1092735ce6b0946129c78d4e6b9e4e129478c46658cca42ec25384a11cd542ee73984a3216923063be88c09cdf42ec8f349f993f24764a5b8e6ea39b15ec23191cca3a70f24720821723a6522a8f4c1db0f06592a8f3ce73218e127485f46378e0618dc31c91df96060d128eec52f19d14766a4e84951cd5475e07291f4a25b0d0c1a2805b2259474e3298e8112b942ce02e8b6300620522332d0c71cde1294859421d8cca08748ddd1bb06951c86390839525e1332666491d1991a3ae2448c8910e6d343e5aa81711a093246687818b10692c76172876a915321b445449b5813211a4b37821f13c51ef610e83490f7a1c0ca0347bd843a26d41a486cf0e063e2a3d9c989142204c422787b28e370c1c38d47b7aa8e2c742378c908be31edc4da821d0f7a17c4aa3846f1929473663e8344a397070c64f511b88ce3252498c15b04263da2242c931090a2aa2785c60b1e153976b5384991ce52b7687c826c94bb297472e8adc9fd30b5c1214fb5abb60af27b4c2b5057a43e4aed4633a7525a543198098993f2c840e88b508f7b0f3475a87bd0cb21c0c0f54a47948e40b47b48c9e98fb1c1463e421b879a086a7d3c7751fd12f2e7268bca98231bfc6084eaf8e660e82754c3e91d5d20ce0158832916f03cc45b49478dfe251a5e1c3c717853386394911a8983175c2604a738eea3ed2537c63114dd20360448a728aaf155c7d3478d88863aa23c1c2c310190e363c186bc85e70e34179406980d21e3261cc5d718711f4e07a87d28b33149c2cc4c2f861e30ba440c08f19c1068e0d18880845f127411751c38e2e5672419c01f106522662eb8898859f03e4b6f4025833a0092119c2cf046500260d18008845724ac11551c1894e5942667d69b199d) (ReplayFast.packedGroup 6 0x89c0658e4d14e204e434796932882036406a860d0d5a37f473889a3137e26f44e546ad91da243449188ef11c22184483468fa882023c04889f501863b544704645975e2a1a228c0d10485089e11393db041e263438286ff0e060c444b3864525fa46ec10e802100aa0aec15e828505fa005420285ab08a21ab43478c79167238da63cd129264e168259cc4f908f627e2347c72124021a3a356c5ab0a7a2ce44fc8c790d5a21642744c799c6a2ce62028e3688a316ac1748015080a163c8da830d08a213fc27c87450d6e524c12889f90fda40fc850905321462ce48564451a36a0c342c7827913f2303c63c882308a1259e09c8083117f041415e4645844e263400a857904fe16943bf422792ce08543228e0d068a089c8968217040a47e400a870f0292048c08f95a1006216ac3918f79117e101470585a1224a344495989f91c6f1fb46fe8a9a9c1b0c4464a86d714d519163228966917f4f4c0719541117d382e249947308f60394ad841cf88c6073c4d54b998c760f22469c0310baa132c8884227802a259c102821523be00c410b82270622234c09c8083019e2e64670c22b09c1234e00a8967040a085c10a8227062246443878c6723be18ec38387230d62382c018827517962e642ea88d29797038406783029733060c9e94227a3be089c2ab84e0964b101476b81c71c45089e8ef863b18ce1c3c19c8f790e0e1c8c00886b10b2230142be813901a2034c1134967964a46ec1a592fd009e008400a913d080a0d0c18987030dfe1c14090896701a2033c069829102c62e6461c853d1796124c67080c31c81338629e84051c192f2e29e8015227a10145e580c30b561ab413986bd1cb239025e5c015227a10142d586ad04e61af472c8e0c9733183435e85ab0b421b9c72c86ad04e5259e2028967187214f45e58b991c6e030c2d58ce119c603942498e419c462a6a71bc53d080a16ac6708ce301ca124c706c9f90fda37f2671c3032c7933865f886ad1fea45ac13b4b9981c2038c3018303173216825e5cb9102c5259e5c881630b562f2c072830312cd2f2e30680e70b4254dc5ccc63709252e4607080e305220c0c35e827704da19ec3734b7f9d023cea59ace3904d92c9600a834b0e1e16942bc928e958b26ac2704aad8e521b7ca4a4391955a0e441c94aad94aa2b4c0e28b8c94d71c0c4b48c94944b132c85449c58dfe1c140da8e9e933f5a04532497f8c7642ec89d86e692d3130c360495d8a421afa361c63b0d85234e10a82050e1e2e442c48bb68bcf18d42f39222912b33d44c48d048d1333a43628d1a8c8b085c27045fb89f213822bece7302d23faa270c4e1158911365ae8ac1038a34521f3cb950d8e346a1e4c29123cd0e4e3638aba87231b1c5aa8051838a343200ac051002a0f241c888c102734acc897804f069501461c8801507921c3c02895b90d120c3c3988249070244bc0af820501963eb45cc405180a20054387899f221a085c72086ff0e060c4c036804f2026119c32c405180a200541e4820f05f646aa028c0150726092412d805102720f24131820507ce4d6c1a28703192a3b942119163085a1ddc8fa43e7802a0e4c131897f040a096c02883c9085a1d141f3872d0f225a9c2c68f7f002246fc79384fb0afa47ba1f3c70f002a0e4c0288139040a1f4419c87070792098c4bf863b23be16aa1c9c01507921c3c1a5895d009e1bfc38183930b4a404a1c9c13912ba00541e4834b009e325418986ff0e0a44f41c983e7085a09bc2118777154e0b8c72d840d091e44221f3c01507924cbc1a5439392ba00541e4834b009e44f412b82690d62463c21684230eee0b9c942840c80e7338c67a4015872200542fd8073002a1df41c883c90e1e4f64398830f2b720f248968245070101ce1c9820f002a1df41c883c9085a04e40398391002a0f241a288c107260c5464583e70766085c12e82451dca4d6c157877d081e11345938894889b169c1d085a3089a11c42ed8fa70c4617e49f0444d80220ac42c3858f08f627d44698e85149639ac2518e8e87cf1df41e4842680e70e4c00a8217164a01cc593847080e70e4400a8139072601cc592825d05f20f2410b805b06720abc2d3840f225a052408f89c5164e2f2c1f3801116fe19142268e85149625a4706818d1c95271600a8391072601cc1e4825d1182085c59385a70742199444ad5f10a82147493693e08c8b22ac3324393802a0e442fd82fb072517ee1e4877d08590e4e1c8801500e60f2489e91132a620be4460899f12ba0c4c38186ff0e0a0d2c3878b270b46404c01085fb214e475c59a407387220f2400a877d084d00561c883c9002a1c8c2d289c500e656e41878644831f130c9744073872200540398393079240041078f991ea6063a1c9c391002a2ab4512889507e20fcc1c9899f0e4627143bd83c906020974073834b12ba182467091b52911289639189c5144a29ac89e4a25944a1c8c4e285a507920e4c12e912712ba394c38195350d792ab64ef801482a728147bc40158b56054c1878689002a01cc2ee8eb9028623364b18bac8d0b1c3c31b805b0672081459486730d0a09d231bc2770cfe09b2212c6b11cdd054e2d5842500e6154c1c883c90e1e267c8e6858d02a6050c25d86371c620ce499a46378722257431983130d62487c17c8ec68977123c466444da3fa)) (q (ReplayFast.packedGroup 6 0xf341e280151ca61ac4008826f068e111c415426f844e0f341e280150e060c4c1e480d12a6e3a04524826e905710140988baf13965a9c8d845af844e1d342d78143028a08f41e680151ca61ac472f90f9217629dc897882a8ef318ac2c588dc8b5f2bd41a34599a33215fa11ec2270e1e281411e8205042a0cd47bc44ab91c212aa19bcc7f16422d6458685af15ed08f6b4e88d5002a089c1e280270ef218d450283cd0e1e08f41a38705060a1bfc18983151542284c70684c520ee13141d08635080a248c2cc83371c721af472c867b150a08840298cb91c6a2f2c347816313e92a1620290a0866f0e84491860f080a0cdc752805304da2f2c0b1889f9daa39c219bc3a1124618d4502865d080a0cdc8318791105a227a2ccc3a1124618d45028405089e0cdc3c880810b3238e412786bd0d963b5456a910b150916661d08923080a166256acb5708ae2cfa542d53315a9166631a8a05105a166435e482d84f23b5463f8b2116ae2c34b4b8af68b334c3c5f8826f0bf216642d081511daa20b2491c1c717e63b1c5d7423dad3a235400a8227078a18d41e6874d14261b5c78d8635150a2dec11e8e391d92248a5bdca8516f60d0244fce85113e41fa509d69d142523562d1802686833b24542826c804f2e441138027066a085410b8341079a0f1400a870f1c6e235473f92ef1d7f11dc37d86d69cff12dc5fc8447080a2cd4186924f1e263afc08381851dae31fc5aa48d5844e0f141e680271c6e085c00a8bf90b4a235271bc335042a081438781529723089c01382170fd92cd671b89ca847324342bf402784720d1c1898703044e1d340138963079a0f1400a8e0d17223d5c73f83c90d7a54dc59a4f57844e009c3a6896304720d1c8c487470e4216aa5c8c79100a60204789492399721af2416cc7f16ae459c57b4337898a12fc03080a32b5a2e4471180e72a6e18da11cc923044e0cdc01383cd078a00543878f571f2a3b0c391882d0e9a2a147ff956f108630e47d68238950b1e44b5384fe847329c454282389f5b1d344b187010fa20f2402a80d11e253e562d58f579246009c11386330b4a05140a186b11cbe43e43a688cd21760b948f34f138e9a570c27f4923844e1d1c39089230b553b268e38303021213fa491c3370e21009e11383cd1246009a4abc95717593b1e09a80c2804f009c1a3831506261c0c37f8705044e0f141e6870f1d1e138274fc6b112fd3a3e9c186ab1e7605e447683c900a62deea9b826c9427089c3f6c3cd09c1009e29e8015044e0f1420283cd004e1fb4509844716f618bc79d805d08e6504421e8e4096f70e8435884711395111e23d8e0b088e12346194a138fda009c00a8227078a23542bd8f3a83d3039406991e7060607a413648d5880a1ac446a47ed844e0f347c984e0804f089c19b8131079a0f1400a870f0fda2a5459d8e8f16f6284c3509383175e154c0a281431cbe02c487c90bb00de009c9874a1382621a6c3588f3b089e15ec5094e8f9f261c445d74e85a0fe410c14d8f129d034c3ca8c826e9cff29dc671d30f19c60b94136445192fe397c22881389ce339a47f095fd1e05234673e8ff311a23e5a3bcc7790e41236646c80729cd703948034e1b8a5a138251fcf951c36128c7c849cb947e272c86684a121b128fe86d8a3f21bd396e78b90df09be434a729c2171e75392e31d86d78dae25a2720cc3301ca0f2253bc0d101a61b9a415c82b0dce41a453b4e3784c6388a509cb3b14262fca71ace7d21be127486d4dfd9cfe435425190e09a431c0c38286b726861b9a67bc6b10022439265cccb904ed3396b3982b4975f2e0c59d8bf30d46115c2b78873117653f439a445588aa2ebc67b4add91fa2b7262fd63119f52fce62f950d07aa0f5c5f9497f84ee3fa413949578126035c4bf44af92ae12ba63cc6c123b21aea5d7c45308ae339222ac45508ae3362476c8ed1e752ce66828cf51f362d52592c6c7170e2e2c9eb8b9687270e4c52a4ab99a42348a543c40715712a16538860d1a2203946714a7181c2033c671490d8e025a0463348e1a102425c14b8f16868b1dfc99e4227868a04e404088e11e32083c1a281390102238478c8217040a041c041890d044d28fe24a90d29397126c24b90ce937f2a649e9490d89c247e4895468f921a2b021a2c2270b4e0d12342d3db09c10d161a2831126b644f410a8217040a4f6c72680150e1e23840a4811f27a63de40708bcb0d090d161a2801b00520054202868f11c20522342c6b114ed0d164708345044e169c4c6820f2376087400a8405044e0e843428a85134626fc30f89bd1c46163c6fe49bf934610144de8dfd0b163d5c8da4685a5fa015420287450c4213fc34289a31bfa26f654f86c51575268e5c189678d8a305c67583d918ad1a161d0858f13f10d1611386850696085c1a284e10bb63fba1a2c685068a0c541a58205042a00d410b88e1044e005438783a1134647e44b349a3868a1bfc382834b080a27d406189a320ee38348788ed5147d268e2f9934d088616824b3c62b0b1e058c06780a912262c92342c70f044e1a143bc91150d0a248e76184e08d0b2384342821723763cea342c8e121660e8427082270bb61c3c48989f909fe13dc8e3868508f524363518aba920f1b1460b48ef9d024e1a476cc9b154123862d182268d5b244c4fc4227802a) (q (ReplayFast.packedGroup 6 0x1c1437f8315065e0cc41f38a050882124464a8a250689124601080591c020aec15e824d2e1d110625b81f70b1e2b541cf84a5094243120fbc68f03ee434a1d3c21b1e62009c1ca807307cd06de013839500e606dc0bd820f07cd06de013839500e6026c38781b707ce188430f938c836f009c18890b3072a01cc66981510e1e18d40db40738136168c00a8027072a054444283a709221014491807308e2026c4a2860f0e1e4f1c220832f20ee19a47cb90271226062c2b946698d1e1a8ca7e8b388ae74024468858f1c69110639684710c6a19741ca870f1f5611048c992ef19160f3400f805918f2139c71f8b712a3a093471c8e350d1e1a8c4298b8e89230e9c0138151092101ce1d38015004e0e5444281510e1e15cc49186690e0a0c4c1988015080a009c1ca8923096e163c247872d0c6a1fb41268ff505b61e241818a050d9e0184053867100e626f23c4c0cb020201843c447ed896e163c247872d0c6a0e541388e5928e21e2403086bd1c72029c338868f00e71a8c039839e8ce323544de4669880a22d425b4573804e1246387831102f6091c71f43a7804e0ccc388821b8e1e009c0a88015110a18d419990b3067a026c48981b796e20ac20a8c1510b46026a0a8c015004e0e54130857304aa099c04d870f02a206dc197891304350e7e7c8816b1ced086e00a8027072a026c13082550ae6099c0a8817b0742248c202821b1c4611c49e38923068b31cc5ae8c35158233ec6058d088437009c00a83950136098412a857304ce05440db832f0cf2086a19bc0a70069086e2478315062605ec1d09471006a086c02c8344843751c4248858f0b0e05ec20289230c1e37f451f806107ce58ac142821b014e4d7407384550c3a06548688e771fda16b428a8169123d06de1a483cd07cd0546396817b0742248c202870f0c6a19a43828305062a0cbc0db910f02a211c471186192be24b6a0a8c5db0e9e186c2d0815122ce30da0dbc6690d361c3c33c85870b1e12442479471192a244ca3883050e7622cc412817b080a0e84491870f066e11c451f84e12c560a1410d827901ce06dc0b683a70ce22c3a19bc3050c6a0e8449184050cba4f1c9ae86bd20ee09e419b946d057a20b219bc73b11662094202858d147e029c1cf83370ce3316c09a8a808cd318d40bd84050e5a1c3c1a487071d2a54747d587470e9a0f342c0855b205228140c386dd09c2188c0db8c928ae7009c1308267013600541ca8333067a19a43f685730e1e18d433895910cfa0e8431a9471119e10142bd870f1226268c71148cf880a15ec387852d0d7a244c581828717f2388a3f6c027013600541ca826704c20954334857302860514199870f1c9a19c4467802702860ccc1598b471c361fb2334c33d06661c3c8598669080a0e844918e951226388a334c33d0666393442190b30e1e0acc7bc80550b5f13842c6c5db23710d1615e83e683ef2af422b8aaa83d753e473585408137009c1ca801503d607dc132825f04a6020c00886b10efe16ac57b8405068a16341e68bf9208a3e5c84b90671e2e011c0c882c3053e026a2c6c5ab01061dfc15e8ac4868b1c3c19e89e083ef009c1ca81eb00221ac400a834503ee10141d0858d0b5e14f44d18e350b1e2ada2d7c40500221ac43bf85dd04fe2fe47cb8e7d02d630122c6c6b10efe1c3c199833d028a050c983857b0a7a0ac42c68b71266a18f4a3a41f7804e0e5400a877f068a0f140f581f702f6083c56241f786220f1472686b10efe1c3c0a28143110a4c1c5d6853d16e23dd20f5c027072a16ac2d78015004e0e540f5826b04ca097c1298af70b560e84041870f0cd20d2438286ff0bde2a1434486cb03ee1b7454382bd15ea2a52334c5ab1d6a013c199912f019619a257bc77f078a0c440bd804f225e033c9e9811f019e060cac98a9895eb58140374ad59cf6489471341f78d1e1a8c0fb8d0c956f437c73e8f971fe6059c55b41eb804e0d142d781ea91ab39ec73e41eb802a009c1ca834511aa2b540f5853d0e5a0e843bf870f0e220ccc1988f5f0e2218d42a9870f16260ac483b861d0b0e163c2478a051542446464a8e2d0142018256ac345004e0e5400a8a858efe1c3c98348d586221c441a247ed9c9a2c0c8434345804e0e542d541eb804e0e5400a81eb0b5617741a285af865e1c420f5c027072a16ac3f684e1004e098475a8395002a16bc726831103d619a22d7c4050742268c29e870f0b5e23544e5c577251d23562028e23162619e430e935c8b5f1cb4387833323423a5471144b7896e46c22ccd5730b3112de25b8e77093e433225bc4a5092e39e219acd0d04df1b1c5c6423d99da3904113c63d12ad009e01385a7066a089c1e2823d0742085c1374335844e08f41e683351d8612da19ac227078a08f472983a0847b005411383c50b5e0f3411e84470e1e085c10a833511aa284c01385a7080a2fe435880111395284e9778ebf08e1272e59a91b1020e4aca2d7c5af0b4e009a2d7c26f0b5d2386237911a84df089c1e683c50e1e09bc31788e1068e1c1437f8313062a3a3a470c26f0c5e08f401382270e9a1d1c470939f18661474294862291c30174113826f0c5e2354013874d0e8e1c3c21e847309ce188c2c4902a801b1adc006823503e509be46a823d044e0f341e286b108e209bc1a38e4b1e3516be2d7823d044e) (ReplayFast.packedGroup 6 0x1cec4598491072229cc4a285db039208549d6805d00aa013c35884ff04e609dc29c8b42892328c42704447878a3a6c96f817f185d11062948c32839313844368879088233d46828d0f0391110643c886d0d8e0b545c38b8b03934de450884ad089e07221ead24f09ed0b5663f86c702e22e2a14cd5f7177909be16a806f04de515c00a826f00de168c2708b9b05a20ee41988739116622f4412883b07aa30b4b4b83d307be104c14c8ad117110f563638b87171622a45b643b998d61b1c5b943a7abaa18040df839f22263cca1abc5530e1e0ccc0a1814506ad0e7e2ea8f2a86af2eb481b433f84de168c1c4801500de09bc19d84e117360e4c26b8b3886770e4c16881c318fd0cc638a871718610b56387806f078a09bc74e84e0839f13841e28e4d028a073c581426f802a0b545238c7f039609ba16ac01505a30b545bb41ff8a9653320e6cfa51c4d05565d68c4e81bb0efc03980c680df0054013839500de0652064c62f03e640c2037c01501ba1014013806f042e4e0c135869b2d3a4f0c39b88b3117a209441d80c9158631d46598c3707a643ec1858413039a459c9a381691ca1032600a802700de5a749e1821727061a6c39b88b3104a03742028e530c5e07ec133844f01920b4420386cb2b5209e419890fb14ea070c57d40c98e6e22c440e9107117221446408cad181231244ea8a9113ae3d041ec9175061605541ab86670952032484a41eb897a131461940dd802a009c1ca80dd032b2b0465881c316b90376037821702f600541e2862f062207ac9c1869b1ca65a749e18737116621b419d80dd1586070c5af40dd802a009c0378e53042e05ec1e2862f062207acb4e93c327061a6c39b88b310da0cec0fd826b01ba58640ff839f02f6017418883c527061a6c488833f02f64f0c9c1869b0e6e22cc436833b117a20ec02e8311078a1b2c9cf8c9b0286048c08f915d27a60eecad0819507a2231420992490a2a03e4175860f074e1ecc50394f2874f20dc59e439f94aa070c569433b80ba244419d8131089e050c2b78c8e867f101c1e883bb023e0cee01a84671ffd0cc654081c3161d0b563638ca685a30f5464441ff86220054107828905660bd48d941eb968e0a3c11a809a81bb18ac9e981b1077502c626686c081370ee42058073877206b41df406f804e0e5403980110d620054191806f0136020c132825f04a605ec20281f70162014c2238bf9225e436c8228f17212e419c53b81db0f06037467b40b1880a2fe48228f971e2e425c83390d300920a7c0ed81ff0fde1eac271854e81370054013839500e601bc7bf80110d62026c38780b103d6083c1e6817b0692513c202870303f60b444898e3485a3248c5c1918912cd07ee23d92b90d7507ae00a8027072a01cc0378f7f0162026c0f5821503f6009c04d833b15c507ee16881eb06620cec7bf80110d621c3c19f82d51d4a282405485db0e9e033c069861b27a630cc31581fa867f10145fc8e3485ab168c52c42d18b464a6a0f5cf7f00221ac40bd840517f239f47cb84471c6a3b0478b81b7832205ac52540b1836e023c0378027072a01cc00886b1013600540f5820f079a05ec1a484050e06082449184b7016211ec28c8c328413176410441eb836e01bc013839500e61ac404d801503d6332c92795f50a72008410a8c33092605ec38084051442248c25b41eb8d6213842ed922c836f009c1ca8f7f00de009c1ca80730d62026c00a870f036e083c1e680610692513c15e82bb0d9e1c0c17a89131a4213a415841b78e1e06dc0f583c50b5d07ae3588405088e12dc30f8923038e15fc5898ed70ab2061a0dbc6b1056211ec2fd40b19cfa434c25190de80df009c1ca807301360054199833d00de013c89780cf01a63dfc10d80110d6202c42d189bf105502c624985a31ffd01be013833d06660cfc1ca80730d62026c00a81b7049a43e403780552cda3dfc05480b1249e29dc2ed922d1d4a1afa037d0f900221ac438782b900de3dfc10d90f90b1a0b447ba81eb07722a5425b42d18b463ffc421849301ca090a0dbc02706660cfc1ca807300221ac404d801504e206dc04791c700aa0a9c17a96712366479c2ed83a10c7618f458190b32ade20aa0dbc027072a01cc358833f04e20cf4199809b002a06dc10d86d505261c3c2c689130b461ac41d082b10b0e10140088fff134651cc249858f208a37f472d90671e2e437c8718501126e03ec0ce82d129a906de358870f1efe06dc10dc57b216506de2c681b712263dd20dbc1b701a6553c24941b788f64c3c18180e505aa1b0c2494073804e01cc129825f04ca09ac04d8395002a020c0db81f7879a0af20dbc70f036e05ec10d87050dfe17bc36e9605010619741d084050b46248c25581f7278e13820fbc1f70741086e3878e3e83ef19a41f341b781061c3c0278333067a44bc06781b703ee15ec50941f78e1e16ba0dbd3d31532031c08f8ce082a3042499b9431060501ce04d85a3043600540db8405004e0e540398cd31246054431a83a703ee11c42788ec109ce1b0413c839f041e0f3415e834905d21c1418a885b1daa2c4457e882316450e7e31a8c790bce20ca0fbc21b002a06dc2028027072a01cc669892302a212dc0fb848f07ce083c50286cf00c20e7c0538454874f086c00a8027072a01cc66981b7124610140a8809b074e)))) (q (q (ReplayFast.packedGroup 6 0x1c4796851f17b241d417e92650c0e3ccca259113039901c6064806d079a16a403780090c6a1b64a27873300e209447e584bb069501c6064820f002a16a40048f93289e01bc44283cd00da0d0c4c686d9188e18d439382bd2bea3a9402a8c9508861a6412b89f880db03242d4806f00121b6452786350e4e513c1e6820f0e1e01b429680711e5a093415e80a70d9e541401a407180da03242d4806f00121b64527944f079a083c387826704aa0af4053918f02a501b606485a900de002462386d92c561c9ca27820f00da3cb450d851f17b2110c038824d03ed01c636c8a4f0c6a1c9c38780710666015453140718db258ac1e683490d9e1c1405080710c0e3ccca2585ed039b1d142e5406d988e18d436c82551f96123c30e8a7d2b9218043a28f330bda172a004c0c9079a083c0f4834306261c0c37f898d001216a4a27870f03fe07344bf804f00da29ac97e84c308c60a9c90341ff81920f3410781e90b523da20f4c70f019216a403783cd00123a74107944f069e0d5c79e41c99e32013c74f4139899609ea004c0c90b52083c1e6800903920bf41a18313039a04e44bf41c9801203242d483cd041e0af456e966c80130324107800903920746b3a80550da907260ff820901920f3410780090666072400a85a900de1c3c1ee81e905fa1eec15d81d10ab6180481b86b90d6a31c46364209839207fc0048fff235e0ccc06480150b5201bc1e6820f0e661c3c93693150dc2100c06787bb03ee0aec13282671096160c489908c83ff03242d4806f0012513c1ab41cd8e66072435840098012032410783cd06920c54381830502f607242d4806f002a0f740f482e904ca0cc439c88b3117a209441d81ff074e07348b49165213a45420ffc37f03fe09e410443dd8e661ac20ffc73b0f2a07fa1d3c16324122f843a2961e83ff26f41988b3907ba07fc3628a1119ad0dfe67286c10d7a008480d41ff937a2ce41ee86430d8a07fc66b41d1937a0cc4b218b3903a217a2104d16922ca208c8a841cd95aa26f2004c0c90b52513c0048209041e0f341a487050afe1d1418a817b039201bc39983a100221ac429e8aad03d23d6c132961f056248242498ad5004259c474840098192083c0bd8733039216a41e6834907421c0c0fd831500de1c3c00886b103d2099417e936f0aee4a54795853d20ee07347488ad50a9a4c4407190f528d605ac00441e9819216a41e6820f057a4554b3641c9819216a4a27806f079a083c3878e53270618bc0e487bd0c6611942368c9527b6099c59b84f509de07a4809427b8f82181c3a2876d222617420e4c0c91ca60f3410781c904f60174a2788ef1e3109ee064820f2706394ca2782672cda0a1c1c141e9a73e1d6c9c741c98192083c00a85a92706394c037898d04ce59b414285f1079a2cdc0bd873302874dbc0678403262a16aa064c1c92d3a072410b80c907124eb43878e530c5e048c31987312055048e387830f042e0e249d68e530c5e15d4395805d12220054ac4814308ce2c0c79a80d3225e07a2064c1c9042e1c3c03789111ca64e0c317837f08ca11b464a80c9227a05ec12a8b47006a048c81b40c983922444729837f08ca11b464a82170c6618bc037870f01920d1c394902a819307244888e5306fe11942368c95042e4e0c317806f0e1e095413590370abe032413c80150392394c236891108ca3254387862f00de40dc2af82170c661ca480983490e8e28c40c3854927061a6c227951d0b021cec3fc88b3019e21b40548567088e09ec1d38aa8888f2bcc583969716310e9e1d382a3170d0e9e001816502d637fa1bfc1c9042e18bc9c18e5312220dfc188913d02f609545a38383ab12119c581437f839218bc729891100de1ccc387828b067f0cfc1a5d26d0b550cfea08862f0dc21b7c14892e92c3651ac81b8299928e16aa145c70f11c24da2137c8db1eb108f63ba87050dfe2a8421e8947099a57fc07187f8847301743178911282245743e888ec842b1ca4387834706961c143a381bf15422ab4a3541f38ec62f6a0a1d3ad028605145d6931d0e9a0c3c89e80150aaa234c581823703e60a2c10a838284632eb436b8034842b3fe4aaa85ca840b42ec0498bad046200d20e7c6c715950726137830f0392073c31a8eb8839f072419f821526b644f410281ce842b0a64137833f03920e9c102821506fe0c3c11c814312ae3ae211cc70f10721d3411c823d0a8e544a1bfc1c90aaa0e9c102829904de0cfc187801509c21314ad0939d18f24d3c37d838106fe08ecaaa43a784de072419f93ad0286051414c8733044e5a0427093ad028a1b5c58182371d190a660e4826f061e0cfc38782991c9a0f149ad8c5523190a66137872b067e07241c7830f0e6613841dc85dd074e0a641a3859903ea113c358873b116615c4447950f0c4a193468790250312111a14cc1c909c21774137830f028a050c14c857b2ae5111e1bf840103090a665d68eb882ab24ac0aa41c9888e09bc1c7833f09c21cec459886d03920f149ad8c2f0262048c08f95a109210726223826f071e1cec459886d09c20cfc1dc82990722176c0e48215275a04c4248cb2511290a66187870f187213141a3820518f21c0437d95a1273a4d3c14c955c888f09bc187833f0e1e1cac223823f22fa1b6431a85970d31111e19f826f088e0e3c39984e10772) (q (ReplayFast.packedGroup 6 0x73679a81cd01ca07bc8f3417b8e1600343178f3b08de24442338c85275205ec1ab831199be2cbc0e58c86825f1c2c38286ff0c5e2a8481e84cd01ca5812006cf3b089e18bc0048331001a0c441ca812f074f175c1c84395a9d622cc436839514222d24acb8bde872b53ac4598815278633f45c38c1f17ae323c1eb90ef05421e4a1c8c4c5295230cc53b851d0b6d0e2619894eb116621b4227837f842e0d1e242856e8687336c3648b8a862300341a78009025e439c1e7862f21ce1dd4488870b0e5240dc98a85f716f2157c1fe83a9192628e2148c733073104be79d800d089e0024198812f0e7622cc4368cd7165e565c5e7412f8e7622cc40a834a81633cec317941122ba0c4437080b1052240c2006c0090e660d1c1a185a30efe1c2c3178f3b275211bc1bf86fd08ce24442bd85772a3a1d3c1cc812f2b524ba453b800d0226338a1c1c1db08710dfe3838c4f121a3cd414780e523cd0d5e3648ad3171a072c5bb434996ca2b4c1a48b6c869706543648b6515a60d262588a54825f0a3c1d7812f00690d1e79d873300121c2c1e78343068b168c4e543438e1618bc9b44341a6fe0e941858ba6867f22f441d88b3104a309c632909d19390cf63be8fa2866728441ec83d70ace31042a493b286631a6c9c1431583022492189c1a7123d0c46ad4939f05220394a35420f841e2dca178c28707190a2e36c95a884ff46a48f581de847b11eca3986be847313b40c1421d91fa43b4158421b8dc21b7c073421799ae1b245c3420f8d92315a104c77707e21b920f9cc69161e07260e28a80832b2db43648c168287050c8a4417b8e0608f479d41438b7a3f72036c06d172901be3648a9e804f3ac4a104009804e00241ca87210e8e1dcc2d2806f061e08fc896917c80130054004819481931dd436c962b16962bbc1428142809f1c9c31a8b4b0b82311a013c02701920c443e68208804f0324761802700de16a40e440278192009c2d48208804f032476185a7004e083c1c8402781920e542d282170ee63ffc761821b0b4e037c8b08027079a09fc7b4828b04d2350c42c89f8804f03241ca85a5042e210c391877303e63ffc761821b002a169c06f8e0b004e013c538826d0ff20bc44fc4027804e03241ca85a7002a3c643a6817b01a20d0210bc0c9072a2634104cec30393169c1c8417b81523c4a09ccc932265032606483c5027210fc2d48208827301bc0648311078a009c09c820f02f628c406ec28901b906fe2ad9036827300241f3806f01920f14013813921ce16aa09cc2170c650326064806f071216a401380090e6208e41f340c9837e04e41e6802701924f6c189898d041e16a40e483cd0c66087209cc00907ce04e40df872b0472009a145c8430e5200543a2874d03e630ac3b58f1908060b64027826c8273002409c83e6850742fc85a8e5d237d04e60138009042e18cc09c4239842e18cc3878e530c5e2444232846d20260d1c3818c95042b11b432c41bf8e1e06fc1e680271d3a002422641bf801206fc10b83e6837f06fc104c00907cd06fe01386330712002409cc5ab0bb64c5479583d10689048e21280de80e30ac406f4027804e0c4403881bf2279009e0388139004e16a427080710272009c2d4812283ef115422c41cd8792039479a4145846e08ec1e4413980e2005410a85a9079a4f6c4c681cd0c021c143948f2b0e8a2ab43b687f90272124c4e240c9931a4f6c1e6820f001200542d2814501922dfc0fb41cd842a0f3403893db041e263411c8209039a169c3b985df04fd0826038820884730a0c2d2814503ed0856038828b09c21ca438782170c5e394c11c821485171384141c62f1ca62444145427b8e0218ec23a857e84871b0435d86e1284108261e6821c83ff40f421e92e883ef0c3c18986b108a106fe10b868480e306fc1078071072a00249c1868883e7090c5538b1c837f0e54004856d00e22e820a1c5fd080501c60048071079a099ca30966d050e050c0df83950d1107a637d875b0d750736004868882870e54004868904c201c4133966d050a07dc159838900de0e5400a8e530be2050a0dfc3831ca501c60e680711e4e394a038c26102f601c41a486ff072a06fc35841cd80120e542b641bf80e21c3c729862f037e0ccc2ba41bf84c2394c488838900de0e543878283067d03264a7891d0386276a038c255072a0e2400483c5067a01c4a20968b129e271c47d89b280e301c41c483c5002a01bc00483950e8e06fc010801f019207343b4876b2b8e458c35f41cd841202c2064c0210df607cc058883f0d7a03243b740b18042007c37086df052202c2038c071065e0e540f481cd06a2313a0e6c32f072a073435841e980e20f143a3838900de00540f487690ed606d420180e505be1af435f863b099907a61c4806f0e8e0f14038839500120cbc38786df03d2315426681ff15420826317856c83ff157c2ca92090ed907a61c4806f0dbe1d1c1e2807102a60cf4197870f18aa13340f486c10e0204bc5d641e9871201bc3708395078a0024038832f0e1e58142a9856d039b1c3c9948e5282a706140d681af0ed903268b182df080600cc52d407187121ca4037406d8d9233a2004c70f019216a410783cd00de513c00486d900da0d0c0388e9d0a5a31f41a7407181920f34107806d06861c142d4806f00121c9c36c8b9d289e) (ReplayFast.packedGroup 6 0x168c1ca87330d8a454c0048299920e0fc47a58b2f0e36335a0a1c04f120e321ca638f630711013e1ca82390a3e08e4274872705321ddc00483950a3213842128c4705f60acc36c8b4b0e1a050cae3967d009d147e79f84e089d308e428f8f3f09d1147e1ca829909eb301c00487391166205427a42998a3e08e42748f3f072a1b144de8299120d08e62a38239072a347211cc4e905f6151c00483950a320acc11c4567aba6305a2a3c43f0e26151c1ca86c509c22cbc17d82b30cea55fc4de454780120fc228fc009072a14661f88be686932054363834889eb2aec5aa8be7096230b2274c39509c1138e31e8b468977155446942418c72090225bc70d26d112ae3a68e88895318ec4b444918efa188a237c5571ec1119e00492ba84fb0b4c13e44598e52401222ac3b1178d0f161e28bb688a32efc5dd444d82022202030c57f00c23ec2223c2891fe238a221fc6c519d508e64de87130cea55fc5aa41d1851259d414881d1003a008458984390e0608e49d24439845a297c266442b8d8a2cbc0bc8cd6884b2d5486b8cf4880b1c343e4440387a21b2c52943f18d8a2f3a1ebc2e708510f36b3e90ea878b024404a85cc872b3e4c006438d8c123d6a199c6cb2b4508064888f3b1fa60d52006c00d0c5e080448883331e750e2662b8bcf19222cba1bfc237168d080639985ab001a3f4c79d837f05220e241bf83310e7622cc436820087134d34a98855b08f63ab40c042018662002479d8291089e07bc242895304010cf639885d317c20cf20e0c56f142210ac0e08a4286ff002479d844f06621cec459886d06fd0d56237846719910d2e355960a868b160431142418632090219fcb29006a1c1424785a0867b174c578433388de119c8e8423580120732100cc631422316a0f7d0b117ad07367b68b6482f304ec9e58f450e6902c65c3959f15a5025e8c294d106122fea006c733012e00342d5406fa2de0ca47dc8c1e801b0024037815b001a384c17d8f99012e1c2c1e5833d0efa18bc79d828900b24dbc9e6847301a610a49cf95e50eca3cd204bc00d00de3e640ad8e13016209e404b800906621c2c3178f3b05124dbc06981bf089e1cec45988b1104a21740bc94fd1e6a30cc25681cd03de33ac60b961318ad07be2728a930a5e0c2454d957d165507366148c690c82345a0dfcae917c6071453441798aee4522058c70b0f9101be100870b001200343178f3b00de50448ae93830d5602c41c487290c0206fc995832081633cec227800d0662177c0e6870b0eee5134058406fa7061aac006806f025e05e4317800d025e3cec23784671222002419894eb116622c440a91070baa07bc1e18c85168e00d4667834b20de0f449d58cea82f318bc87c8179046a479a097c5d50eee2ad430085c280df3cec233846f025e4e0c355833129d622cc40a8009069201bc1a58195179e0a668e18b2e825f154c31789110e161ca49b48a83025d080679d800d0e161df42d1915d04020cf42e99531195257c41aa4201801a002479d93830d56168c100844f066207369e181cc84033cec8ae94110c5e1c2ca6d82990161073639a88b310da0732061c3e907861ddc3179361055a10a2021c17117bd00367c98f3b018611a4267800d089e4e0c31783310c7e0d149e187351166209443683a7056e101400c838d04f243e4199804309de4e7c365910b0729010e14982bd04ce09a481f8f0320a639a402181db04010cce3178f3b001a0adc4589107116621b40618469089e00245f981c71422565c19f8333173d0e9e26294a90bae08b4619852901c6312a1cac33f142254221a2c62f1e76030c7c981fb08ca00347c589110e16081439480191ea60e341788285006a3c2c2af85a1024e40da15bc3c705120e32102c4c5295207b4143803514c24dc49ce812b1139080610087af114107fe915930a83a70b1420881d2818700240068f3b068a504438583950ab618bc148915d06421c1c396817903f60adc00c81ff2706081415d82bd04ce09a41a784052a624d349a786b713ea030c8298f81215a428c3338820840b01640558a7704090e5679d800d05221ccc004834522ba061c317801905e20c8415b81ff27061c2c7c98f3501a64dbc15e826704d20e542ef92f2872b183c202951d019a030c44f4345801a3cec00c873303fe1c2c1a2435781a602aa0ffcf3b001a07fc148d67500b21b520ffc2910e1618bc0ff8f3b282200248ae8299864206fa0ffc00d1e7607fc14493830012003479d81ff050e09e4148844f0c5e0cc438582b722ba061c1908729206e0064994854900b21cec15e88b304ce21b42b38925088d0a469c186ab001a0a443178f872cea0e7a148d3830d5618bc79d81fb001a3e1c2338911207a0a1c01a8c670e1605ec39490370032049c2d0860b0c123d6c498417b80120a42006d3830d56002479d844f0c5e0cc40bd800d05320e9c1ca4299801a0cc4a7588b310da002479d844f02f60dfa006c17b001a1bfc38280091e76113c317891106621c2c14c846508da321455084c50e7622cc412886d078a0d5c64743c58ade284448a8b4905ba2f7a1abcc1f17ae2cf462d8e8b0c290a660bd8f3b001a113c19887330e7622cc4368299039b085c508834282f7003479d862f12220cc49d4846708de32140bd81cd0e7622c40f7c20f032a190467586c9172d))) (q (ReplayFast.packedGroup 6 0x1b44a4181990d960b1c28a80f92b4a288c8d2434198fe070c3638a5485ab01bc02180970d3e135ca7d86c702de2d9210dc0430c7e01bc04b869f09ae4544363816f16d9071e02180970d3a1a7c03784d7195a1b1c5bb816f878e0a241ac84e109520b5204bc0430d4618fc757404389ae025c0e3804302de47cc0fa81cb0e2e0d2439b41c782de1c5c39b88b3104a071c02194d3026601bc5488e8b1501071e021816f0e2e01bc39b86c723e622cc0fc88250e2e2c8458790fb07a61e4c07c91f0808705bc38b806f012e135c0218ae9038e2f1410d868285ab0c7c0ec421b8d8e2d941e38bdf162a2f5c0efcf9b14d1071e363822b16c9010e037816f09ae2ba438b8737116620945e28bb31886010c1ef416f974e025c0e3816e83970f1c14486d5014e0294254808f190a32d403983fb043612fc35f41c780de1b1c57d8c0916da2e746189099116622f440a883b038d05be5d38afb00de30240b78f4b039630a20b7cafb085605bc8c2409780de135c04b81df06820b548f981f506b230ea16ac06f012e077c1a0871700de1cdc458881d060e0d6c36388bd1076441c26b91f303ea0d6463f8b7712e60b521acc3c705120acc36a84a9011e029c6428cb51cd611321a0cae917da1c5c39b88bd107622c4883839105262f144ca899305ab395ca6387411fc5077e61b806f012e2e9c57d8c09244222cc45e8815107615b40e3c16f06520cb418281f5084905be0998a74812f01bc04b829305aa0d0438b830729a61cdc45988b1117a2094883881d1076071c0b78e8b18ea1c5c1ad94c71fc6395c8af80f9058614540dd89c3234905be38b8737116622c440e94d3189232cc412881509620c1c38b83d92c264844a02835903be05bcaec8802838f01bc38b8737117a20ec459882523e6071c590841301f22c3c9a390fa86830b541a08afb17f630dc0a19220868301bc60442d580de135c79c8737116620945d382d508062ecc1ef804315d10b565e48bab0f0a0d0428f816d12f9025e03780970e6e22cc40a882505aa1b1c27494d316ee2b4c74584e316e913a65b78ac916d232445b342d580de025c39b88b3104a135c31f8ba709d20d045d982d507bd13a641282d10807310c5d943e58daa10940538c84868323a45e4409b8512026a04bc7130e2e0d02037c06f0d4618fc1f2406f8012025c386840309ae17748a4806f17da13a42ba8c3689d301bc20180970e1a135c2ee914917da2d7ca7e842b2afa2b0a04bc40309d20f2c2b387770ae2025c38b914a812f121404b45678ae601bc2b38575925e47ca2b9c06f19fa53f45af813b012d159e57f8179184513a620183cb09d21ddc2b3857187d2111a2b3c4e909ae2f5c5d38bb30e2e1cdc45988a914622f7a274c06f17d911463be8aad1d55100e201839100de30ec36384d70eee1c342ee944d18fe10ac5b687172afa295209cc77d0786176c3a786f30df20fa471e898126aa4cac3b581af0d6e324c09c84f7028210a2201c3910d8e2e1c0bc8ad287231b1c5b243418d8e2dba199d4ab066616ca115c4c5045a2f0c380845083e70a249c08a5f27de325a037c009045601bc27492211162441c459882509c60f2c1a091f303ea0bec15982b504f2584c0f9434195d22f7c5f18861295655dc2018bb2845713a457d8c29038a29d2058cae917be2f5c2b38be280df13a426b92211162441c45988250e261314058806f0aaa3b44ad085e102da1d643aa83d10d96294c35f8279068207ca037c0b10456135c2629221116621b440a83910e0208b428f8bb3122a01ba1c8d2211162441c45988250e2656849ce816d0bc248443ac875507a21b2c5298b0f1766435c62d422b95f62e9c0bc8c1e8163135c11586350a8e1554058422b89ae175c91088b1220e1c4c3a883910e02189431d863d2b424e742f0875907a202c42b69221116219042eb88b3102a18fc3638f6f07722d948ca83c302fe333c115805922fd02c62b692211166205436380b116c915b63638b6c8acf26240c5940e89d3135c27485db27a21bd43be83cb222e151c2028b27244222cc43687130c7e0bec0a584851ac635b413082b307ca025c5ef948117ad151ea54939d0d96544228fd221116620947a096130d96283a274c4d7164e138e9108349869222ca26bc63f09ad138614495a50dba026a26bc0090a321b1402781f52092305a21fc05b2596051a215c309227d0e2696895ce86230c742714143916620544128c90809f0024027838902860e5481683108713168c0a1839517fd0c460a1839516a9013e02783950286329a0e7c019079d050e00486c502862cbc362804f072a321c0e596428287073c21586c5072a0c441ca8143165e14641c7843f0e6e22cc40a8388887f135c67543898cea561c4de41cf88560e540e7831183a213820e7c6c50856073c0a1838f244222cc4128815009e0e245dc8c3d1f9a04cc54441cf8d8e050c1c7804f062207440e7442b8012050c1c7839508561462212d38123060aca1f8c13b065a192c8354311a44222f441d88b3102a2c5c5828adf244e3f3c90d80f926890a662d6861c81932e7406441438286013c36283108287002436281430ace2f3a0a1c6c507e2002414c89070e2e1cdc45988bd102a209441d8143072a1384212843e82870e540a184e0853300243628298884b013c0e880c887e3) (q (ReplayFast.packedGroup 6 0x32fc051838b05f6105c1f583ef0efa02bc2e18e970b82508c11c404586f205d41f583ef071602bc2d180450c5e0d2c11b91e709c650842d4404580120e2c1bc85a30296169c0ba83ed07d601141e588c101ce0204051c731014501161bc873102ea0fb41f5804501ce0614051c635047e028a0c2c38b0012168c2d3814b010312141ad404580120e2c1bc85a302961cc42d3817507da0fac1f7877d015e034c460874b0e9a0aa431183450be6161c02281850806020428f81f70c6a08fc1f195528103020411841f7829611c40fb42a981a61cc42d380091926041c154804f04da08fc31942a98e960aa41f892c32c36119a1f8c01d00420604a98851f0fb2179a1f1c2631c66042a0fbc04f03ee205c7c143798012006c0148147011e02441c5892512950d6e35880111f1905d61c5877d26fa0d6c0ba859d198a109c211874d05f20de40b08d0301ce14842484379871602bc801955d1d3205121adc00900560e2c3be937d1222006c11180290b4e168c4808147128a3d7402787f082eb1cc41c5877d26fa02bc0ba87050df21c0c550417580120e2c2d1814b0efa4df49a68731015e103c9db837d031238e49748423047e169c004825100223e341ce81750bf502be1f18f4d05e6594c87483e3015e0d6c03686151f7e400c128824527060f9a1add65305e602bc1e18c0307e231449ef939f07cd02be1ad830107e20e2c1e183172966300c6288985051a594c87483e3071e1a8caa093df18ee32fc29283790b7e16dc0578239048a096c12e905f1cde39cc86590bf11123c3a351c38f071643a41f190c904ba0944027837b0c2a3efa1adc38b06b61a8a30ac3f107160f0c6018c510bae18540f546a38bc20c041f8838b0786300c6288985051a594c1f182f3084e1d1430a86bb0c3e16dc11c806c8c2b1c0437d85c91c2d0fc618b838b07c64edc1f88743130a1ae418b90e9287a3efa1adc24506b50fc61f183c30716109a1f0c2d30a2a0f843a9883086b71cc41ad42b7821e055a0f9c7291fb904ce59586a3056e334c099804f196e1b143648ccd04262df2099c2b719a604cc65d8179056e334c099838f03e6303a099c3f1199a11a47f282b719a60fc466684691e7607d480b8133153507ce65d813b056e1854669418f8c5e3e2c38583c704560a249c2822d031e32d46429669274a07cc27684e1220a33021f8c2b719a618fc02180df071e335491088b307e232ec35585a3198d1aae15b863f01be334c0218cd5071e488445891070d8e2df438986ab07a2135c62983092afa2a6a355c2b719a61d5c8c386cb0bc2178c56c8cc2856f1aac54d42918c5e0a2479d82b703da0a42355c5a7198e071459546a380122f321f8c86d102a0fc234cc20304091a165758b6116223f4459146178c2e552a33ac6fb0e06557caae41e583ca311203cc92700f119c6035808d0a16478a334c0f9053e1fec0e182ec8cb3327c0e291cb1941078e0f18009044519561e3864b8eee15c21d3d3a50e0608b2102c3c70e1608ac31786e905123e2c2548cb5190a0b9c9d284ed01364414a7f415b817211940ad862f040a0e9a321c019101e0af2199c8b3116221e4883833281df03bc43544d18a0613444634641803a1eda31ccf071c12126478246338d6200447398f8d02d62b02316c06500d639b2310c5150a2642f230fc51d0dcd186e1098796801b026400646098e8a3d22303c04f0d1117ee1a690ab20fa3e343eb90248be322ac34c45ef805e007411145eda0ae144482e4407871e101a2f4d39924520ae22e6ca1d1332125420dca8d1dba3d4211bc5cd04261e5c11b870b0c5e02e47c5841a840308042d545df84260bec70995bd0b56084c10045678e62159a2ecca6127650816385862f1f1608122e8c51d186517361e58f6b11824dbc05c44038636100a2d4c62f0b523cea2e1c5a700da16bc271c5db0e1620042ce87310efa18bc7e984e30b7a30cc9da804509ce0d122e0c62f23cd16f67258035180211b479d45b38c5e4b222d7c6ab0c5a4c2411f95530a4e0d2c2ba8cbe869708fc316872f0e161aac75b95530caa0d2a2d4d41107911666232846d191913ee64d84fa81bb18ec49e80dc8b2f05b461f4595814a042a2c6d5c30a79160600188db053e3dc22bac3ed02c20dea2b9c58525d515b60b8959a8acf0c6cab6422f886a08ba29cc927045d0bce18b83e307860bca296c4870aad147e37395b1099a00cc5cc413d863204f2274c2fb07cd028e5f894a281030204051810a89c7034c25f85390b6d011618c8237227250e402244d7862e4e02258c057249d0fe668a91dd19a5080e18b83f9270104f6101813c87ab17741ea9206889b08fc8be4441897e56c2212c6b105610dfe18b837e8807157c3f143fb803600b423b957287a71774254846309860aac27e435b87c6388203fd24500fd0bc631e82f08693088c0f192c28683110435d42d5898600d210dd1390069071e2ad8612812f14b435e828f0069010e004804280df3bc43338f208087025c26b806f038e010c10d95d10395086e02181c722b62b4c8e18a548087010c04b806f29f62e741c841c78086025c31f806f22a21b1c5ce8b6c80df010c31f806f012e1a7434f84d70e6653f40e3821b05aa0c1c1a083c705120d6425481f521de204c40e835b06922ae40ec831f09c10d26149924d24c6) (ReplayFast.packedGroup 6 0x1d42fd816b1ece2b8408e85a90c56163c06a90570bda06ec80780efa0ba03bc82a805d0af6053464a842f087a120c82c88470b624a0a077c43124e2120a051c7030dfe01d40b58f6715c200946d080550146163c055915720264b1c9d4857b0b4a27b41d040a380aa04741878146813f163c7e44063a01e580c82c40258266027c82d80d301963684012806320be129c2508e5520aa041407f80530876161c8278eeb0926163c2c1905d0c2206747e4806701de0b1416382c120a641848268681267e0ec466880a281df027c82d8507010e03a43c794f3099e13542d6861d20b1028e16290530db24672031c025013e416c069806306ee19e482a85af08f6041407f90591dee413c77580ef0f4e20f47ed4063804a027c82d80e901a6032c6d09061014641740869055224210ec0b9865d1d2a19f42c78fc900ce069c031811b209e04047758ae10c2206847b3857b00ba54148c79550834306443f289d08237019c82e906101d2033c06880cb05d2046c7758059190a323453c842320a64ddc4ee827c8237027c82d9061058e417428480e9010e5abca2d4063813e416c28480e9020a03fc8278eeb058e021c8e48062821b028c82e809f20b6142407484a31caa041407f904f1dd6137c077861129b1028e2c38025813e416c0748aaf20ae041407f806b0a0a125424d904f1dd6415482f808700c61e9c3d480a320c20b1c3da80250bbd028e082904f013e416c28280ff1dd6018c3d3883d2406014c08680a312124162051c105209e1adc826835f0145043604f905b099e135482c843d0d6e11d4826865327da40d2031c05301de133c26a9059087a018c239857b1ecd03be2a780a384c640d2031c5bf00c6194c81a409f8206041c7758e5503e24c2c0519061020e39540818eeb0212413c07480cb1b421e6c3ce879f107a1ea408685e70b6e3d9c0d0905d013e03bc82a84a520be19e442c847b085e416426c850d096903be2bd912308760ddc02e86870d02046c2c185f2813f39540328039010e415c4f685ed093e15ec02e82cf01de417c829904d013e40d42a787fb099e06348ae9429201d027e1a58653099e078c149809e8343395401c86190b0e415c4f6849f00ba417c29e84cf0a9e027c81a8293052e194c0f1904c821b179c08681d520b2068428741d58212041c05190610bce0434221885904e906862f380e90212413c0818eeb020e39540f885b71ece1e843f5879b00ca033c0d082c50582414c82682eb03aa0634807811f284d0bae084904f03e2041c72a81031dd60bac26d81fe8b6f1e743d49616821b415c3cd87c303e2028c83081071caa01940818eeb0212413c2db850b0bda41642c58fc9022e0564807810d13dd16de3cd88450f3e03bc82695b50d6e41620f8c1071caa01940818eeb0072021c084904f019e032c6d08ae102d616a47b3811d0b1e162c82b85ed20ba06742db868d0f361e7c42282cf01de4bdc2419053209a4154217857303e2017401a45b7820e3954570816b1ece163c08e81bb93da15ec00495508147041c72a81031dd600e407485c3014641742db89ed037601ec2fdc58b15c106ee2db90570a26028c82e8109209e0b1c0838e5500ca040c775808701d21e6c0dd888d032e403a287c58720b9028e2e18109209e0b1c36581071caa01940818eeb0072021c0748515033a3bfc8f0879f014627b491b81070b1e2b82051ce551e022b842c780a320ad06ee3ce87a90f36170c82a8109209e0b1c0838e5500ca040c7758039010e03a40dd82cf111a414c0cc8fc9024a143c26c95af20b117161da904c8a1f027c14b9429209906ee0748109020e040c77585c320aa06ec3ce87a901a6033c06880cb1b42144c287905720b2110c9fb85c5099e324c46b8d1108f645147b385931e5a19cc2f9d5051c6106ee3d188110f3a1ea43cf904f058e3954032903500c6153c3fd829f1ece13640c682ed20b2403c0dd811f1dfe27bc28a905c8b87170c2f3c19d0bbf066482e858b1f91170e2db90570a26042482782c7020e395403281031dd600e404380e9019e032c6d08eff0f6a22343cf87a9101248dc43f8ae10b5219a47b385850b22057c81a857b2272340419c95508b7f11d45b184cf11ae3d9a2dbc109209e0b1c0838e5502063bac01c808701d2161c2c7905d15c214540ce92368b5f395482d8aaf0946448482a45a99caa2b840b591b51ecd16766b6874e8b0329bc600865a8a4b084c29293828abb196460245258c5e084c9d486af0e1616ac00c91148a3f5614409887723ee4de444d937e89c7152c09d8fc6892354dc641448994563af435f444b82560c821f8c38b287d0fb613c88f10b710f8e49c8043102d0dee59d837980862e0a1b7ca0517e10b9617290f923cd0d2e3298470868b1714ae342a9886613643ea94a1013909be2bd955084731c5456d9098846f16041374201803e58220fbc38f0085068e00891be830b30d40218c2c82eb05d402285de82eb2b9c31789110e16011405787311fa60804600855d15422444573804504023004263844b049624441c585af0e1605d42ba8cbf06f60e2c317870b25d6108a0bac3eb07de18bc1c580af0066511c1e4836f0c35028e97b8489216e199c82a40818b62068a022c38b001205d41f683790b4e01141808cbf0146168c0a5808102ea0fb41bc80450602))))) (q (q (q (ReplayFast.packedGroup 6 0x39541398eeb009a0434827404d809a004c82c825b206a07748268537015904360099059004a0b1416082c720a64134830819f0a3a4b92078d1410f420752075c0f11f9203bc7b389d10f8e1fa407580a3021a02dc457860f002641641398eeb09e614f2086c07f01e23f240778f67021e004c82c850d033a0234051884901da03cc7758e55009a13cc72340f18026416403f850d033a02340778f670146468c72a803b01e603c480781ab021a16b40c49237027f024401282bf01ce147483082d3059a1714829410d8b1e415c8d18e5501e603bc7b380eb0026416443f879b0f4220f43f58fe703e2133c29e40f19caa03bc7b3801320b2295c03f40eb81de3d9c0c88ec11dd501fe82e858700fe03c402080eb155d03c682e8025268101fe03f905c808303bc7b38191008101fe2c39057002641640778f670b1656d40868fc88027004c77580ef1ece0644020851703760832009c07f09d6416c0099055014603c43cd958f022f020c72a407f841a416c009905501de3d9c03f85870b16415c7e48505092a4bdc086d14313a101fe106905b01f6004c82a905d11fa3954251807f118503c60099055108a1f0c7e190570b0e018c82e40eb81063baa009c0eb00263baa075c059004a53ba04ec01d063e4e94054407bacaa01ea020d05b01e203bc7b38041014603ac72a809d20b25004a06409d80260272075c1590139027e2978132813b416c82a80a31cea39540778f670082027c04e9056813f141404f409d81e203bc7b380410146161c2c7905d1f92018c08787c50f521efc743809d027e4154267856500a64b4a04fc4df092a0432031c0ef1ece028c2c7965b1f91004e0778f6701460094009809f0b0e163c82e8fc9034e273c8a087a11e0203aa009c01320b6139c10640138026056472a401381e209f482b850501de3d9c020843d014601ec3cd87a5108a21a42418013022e3f242c5905d01de3d9c0c8861100c5045e0518f152282141408b89a1201e41741a284cf0a6509f6295802502262aba04fc58720ba009404f861d0b5a09f4240905a84fb03bc7b380a3004a141c2c78fc9062614bc13e936f1dd5027e26784ef1dd6027c13ec0ef1ece028c0d389cf0f8a1ea446b427381de3d9c4e887c50f52136c46b41bb81de3d9c01284eb03763bac3d680ed03221fac0f88544841b145c012854083e3028c307861903ae067482e41d581de21fc7b341bb81de3d9c26784eb11ae3baa0cfc025012631ec82e80ef1ece028c28e8d1301f20674807818b0b62075c3f38ed88293563c92284d081df05242d180ee81d7044c72a406381d6028c78080630f4241743f58aec82b30094089406381f6028c01c8f010f3a1e843d487eb013a50340cf84cf00c501fe07d80a300fd0526012932d0292028c0ac80150c8a28f20acc1590295068619c94088293052482a8025037627b488f905a8293068402e8159029106860ac86410b5600946d08723265a5414327865104e505ce55d869d158105660b9905b034205cc82d857b20aa06ec2b280a3004a2a5c9968e55007e563c3cd879d0f8621045a0845b08c2415c009863f01be161c54e858f20ba17940ac8fc883770094251932d1ca906862bd84dd20a905ce0b9853c83030a7c0ff4173899e159401296a70af6395482a8173223e27b20b9c0f3007e028c03d879b0f3a1f0c4208b4108b6415c009858f114e3f220a6c57b01dd046e08e826e821b03c48f6809c814700940518e55021a3f240b2932d1ecd04360518e550236417c086905b004a044c82a858f04c609a482b8083206a413c775829f13b1043608d905f021a02440518e55004a098cb53808304d240d47b38eeb209e021c076819124b21fec82987a70b1e162c949905720ba17b4830806b033a240a08dc10d0c5606ac04880a31caa009434d838f0b1e044c2c5811b20ae41542f6905b092e4bdc42692b329ee225c81a815d0c924304353411b804a163c089858b20ae415482e84971f8647844328e60821b028c72a8025021a577c2c5905d1ece009408990550092403c0c58da12566020c00490351dd603b415490590236417c134904f24b21fec82987a70362058c2c7857320ae17b4359806b139a0b1c830411ba06a162c82a86490092163c82b85ed0862125c97b8a5d08bd04360518e55004a4cb2051c07515c2163c03a85fb20ba05ac7b38ae1023a03cc82b80a3201e03bc2b2857b11ba41544f6803f086200240a3848700aa3bac0c682a90f62137c82c84cf0fb2416a077c0090295031e267804e814701d42fd85ed014641740ce816b1ece2b8408e80f300ca009404881ab0c5632ac0638eeb010e03bc0e28fbf030250a42d683f5209a53cc2f582cd1106418443392930a46416c557905909aa14c2063c091029e031c1fa84bd0f7503be2c2862b0356415c08e8075007203bc82c810d04de046c82a95b509b25262086c7310122415c6d0810d2272016c1068d0108ce41544f6829312d64bda077c5850c561cc40d58091023a36848758e3101de043689e818081df021c0d5811d00ca0094137811b20aa4bdc42391e10f52478c74382bf1a06416a051c0750bf605ac7b38ae1023a028c775810d062e0c3c13790550236163c82b85ed01de4d3c80740ef80724174079818d0552416404a80ee8237047413780750b1e27b2086c0a31dd6) (q (ReplayFast.packedGroup 6 0x44218846d081e0d3420a90931fd6409407c923f0f96204417682c1058e41f435a90ca81c71cc40048eb90c76117c35c814d06ae481c0af82850c5e1c447d485a50926034c071932d089610241a8801108c911b620e867488cb26f41c5857c8813057c3988019081219d4ab582bc88973ae431d8fa90e22124c069932d029a168c99385a50d720d5c90386b50c5e1cc470e877101be0d44332844b04b211860278be486af053400e8eb90c761c442308fa90af2124cab7835688c305342d1873100123ae431d845f0d723cbc317871108c203fc0818d110b4a161c358807088c305342d18eb90d721eec2ee912909ed053e0da8409273243dc91480e5029e3f144c78c8288bf00642a9870d2a8a4e94144811f00fe38c45fa445b8032154c386845b2a8a4e94144848902fe08ac5898bb500be074222dc1b508124e642f490f72452035c07282e7056a3f1435f81d9194a282a141c7310e1a154c00c83f702be15e43a785a50b461c0cab582b50d6a116c14143f7a8c2121c71883f7028d0a0e381870d003215e43a794610af64c342d285a30e621dfc00880df0ee20a0c2c583852ad6094c11d8a7b00e2040c785445b8b0e1dc43bf444b8012112c02d900c8897051c806811f090e15e42bd80190b461c343a793a508963ea4ab786591379112e0da87612aaa43dc2f480e5215e22643064433a3f62a02218c38b276d0f6e3478132873b18c4aa640938d3e023c0498091073a23944ac43bf8e2a1cdc45988b9102a224c3358326876f002439d88b3102a0c9c04043b187de0e2c9e24041867a1ca465e80410dc23c2a1d0c3e30733358c3a7437f8d8a30b21afc3c3077e2fbc1de4347824e3eaa158c2b104ce27e21a2c009059d05ce0b98abe867f18bc35e85c114ee124219ec0d301b21b7c020433980120e62195c6eb06270e3c39b430f88a604ca0c7c18f0caa1a62175c62f2ac90b4e479916e838f24440e341a18c7a0dfa003c103000d048609081a083835a540e042cf81022faa002c6db00090b36396833e8597390c45142bf807a48da13dc62f04f50aa645188c8844f18d411342a38276152c0b8845d284a19da145c317016e1f3a13ec38f0e7509ce0fa81311f260032106c2130a4a0e52104c38f244107ce520825d0da907c61fa84d681370f1c04d41ef860a1c1a03dc3ef2335012636c8727009201ea0f0c38b047e1e5a0eec7290e1a25dc0ebd67d18a9075671d83b6838f02dc14841c18bba26d20d5c7750bea2d2c0e085f50eea06aa0e0c5f50ba62d3a037c06f1e5106fe69f81bb9bd612646f041aba0da0cf20cfc38f009a067c68f813702e5067e1c78cfa83231a84099418982da0e9a0add3a9072905668f98a688293056c22781c0827f02bc021411787b60cb2086c0f301f2399a07dc1710a3d03c65998adf160a3f3c58b40ef85460caa076cbf12b4903ae40b90c28183171c882407b8eee1c2c36c820916961c9c03d40a384260a42040c0ad17ae02045ef80a3116621b42428988816f18bc116820b043e59dc26580348103020405880b7072902c651884c5010218bc0f685d70e16265c0f0846d08ca156c32b81eb100a1cb454187072872112a040cbe701022f8c0588133015a2f5c22b873b116621b436281ef278e2f3a058c1f717cd0206060808117ce1b145e7804317d2426445d888b116621e443686c716ca02c479f8bec816302b45eb80b1089e0d1a058c0ad0c1e071c05840c197ce40440568be70d8a1cec5e788b310da18d4075844f03de156c75180c081d702b45eb8be70e7622ec44588b310da1b145e781332426115c2a4861303dd03062a38bec816f084c0e640ad8b4606fa051c73b22060e3c5d34081959a2f1203fc0551ff901ee14583870b265812033c715112219b2031c0330042088a026d65d17d501263bb8e1e8083328c0f9402580320d04290946b0c060bdc07382851905005e06882db2cad004e012801700823bac02490550026133c9b74013809a3f24031858f002e010477590570026020c55740138026416421a91e1002e2c2c82d4063802e01fc82d861101f6004c82c8865226101360778f6700fe005c82d861101f6004c82c850d0a6a21943e389d08093005c0208eeb00fe416c308801320b2028c0a48116802f03ac82a807f002641640778f67002e3bac26c88d70f561ea43e3804d00c6415a00bc0eb002e415c024808313d9005e00b801320b201fc286819d011a00942c780631f92450403387b901e64a3472a4049802e01fc0ce801320b2012433891e12b69013600b801320b201fc286819d011a01ac3da804981da03cc08b8eea802f02dc0778f6701d64154024801320b2028c0268fc9002e39542c7905713da01ea00bc04d1f9203bc7b380170222403c0d5813f269d005e0268fc9015a413c12d9035018202dc075905500fe0674009905901de3d9c05180250102413416582cd03ba414c83080172526350c3f58091011e183c76781d6810301347e480ad209e0afc0759055002641640778f670126020483082d320a606c4455905701063bac13484d920be235c9b68ea08103004c82c807f0a1a03bc7b3815d1a8606ac307900f03160202056c025058a0b041639053209a41840499292809b0304009905901d6415421980ef1ece012403f850d033a0234051810f13a24b543e2885501e2) (ReplayFast.packedGroup 6 0x168c19c8931028d00a6012815f0e1a01042d285a30e52002400c855300ee036c1cf80e1029e12dc1908029096e07ec093810b29d9038689c82f081b70ba407880410e1a00940af80f90b4a1ca400c86d92c5251c43888635149e09e415282a7006a0d1c0959505067203844fa8925150228ec4118a3680ef03c4012815f0e1a010407c85a50b461ca400c814f096e036c36c962928e2293c15282a7006a03841a3812b2a0a0ce44fa8077124a013c52640db804a168c2d2815f0e1a03e4020814f01e21ca400480190aa60e7c19c960700ee15fc29e80db0e8a0a9455680e10926038a0a7c62f028f2f940218a4681e301040af85a50b46002401285530e1a007c00e8321206e03c42ee869308d6053a078c5a5004a057c004801f003a0c843868553206e18bc0a3868880831c3400c914928aa010417f80f101423d52078c70d004a057c07c833d00321ddcac989ab099a311c24980092292515402082ff0b4a168c39480f10a7a0ae481e88fd01be3a9c21240f98012075a078c18300321c348a4945500821ddc4d5959301e20cf40af85a50b461ca401284cd006a311c24980f90b4600242a9870d1456212c09381dc81f3311c17f8009273e037c75380f9057a0384081842481f30bfc8a482ab01f2097c304418380321c348a494550eee0cf4b0f82f70851057e00c864b05122e742d285a30e52009400c855302be17744d582c1039612a49338cb5047a1d840c88fa082bf0a245ce85a50b4600942a9870d03a20ce40af853d034606bc81b8c5509da1f3c1a8823d0306037c00895e7237d06be38687290aa644e400c8703063e455c1d9822d19da15fc3a28446834700640128b9d02be06441448729274a0e9c1de861d08aa3e820c8c2891f7e4e941de831f07fa058a0afc77908b1051e108804e8217182c1c640f98a7a042a078c0330c7a0a1c06d405d84ce0df2012c00900b20c6c012805d028d024604a82d480bb009402e805b00aa168c04885dd240e13fc25f86428123169402c802500b61c0c43e8606804b0094108809081b71af443186c0812300942a9869300b2013c2d287031f0e1a22012c05906320c6c00c80251e8600d42d285570b46013c5f2805906320c6c00c80251e8600d4048870319361aec2ab80da81c3020c45f912e81b707847cc8c0314ee4dba048c05906320c6c00c80251e8600d42ab85a30aa61c3458985a501220064027831906363d0c01a870301b6110c247848d18664b3c5f240db80323d0c381954d2a0e53b460884c71eb60d847da4091862e013c09980190636061c18c8f43006a1c0c2c3858b01b63444897809081b73cfc5f24091aa9a148430b8d1111ee02ac2e68a4c804b0164381968100b20c6418d80910b460c5c0048553006a0f4c06d84bb004a15fc3a285a501720382071c9f9026503862c383190e060c6c01a954d0a4210bc0fa8317060a1cc400c83f101f203840678543096644bc85780f101c609e435e8ab3190503e62908731003218347ad80df0e0614f407c8aa30ed657141ae81a281f3037c35b86d905721ac410e40258aee016438183190636326c36082ab04f2036c2d18035062e024425d86bb145614a4004835508760f4c21781f5060a006438685a50e9e162c3ae86171a2244bc07880e31d320092078c8f5083614e44cc40db80b20c6418d803507a6168c0fa8703060a006438680db06e20d842d280f106aa326c35d86c1054a15dc3a784230a7a1dfc36c80110d620edc1fc90c681e3016406d837306c2004c2d2837106320c6c01a83d301220c5c18280090e6200642a9857f0e8a1db421380b903ea0d34149827f01c624941558f7303164052071c685071e1cec07888b30d8a20541938ae481b7024402c8319063600d41e981f50e06002439885530e1a168416685a508fa10ec2218445091a1aec3608745055630cc36585a30e621db429e835d124a3b6c56f8b2d166206441df409180b20c6c18c83170e061cc42a9870d012200d406d81af02c2541c166843b16260aa206dc0590636036a02cc73100323ae4388863d0c76038c2d1805901f20764aa293a504060a2426b8073047a09ec01a815f08b63ea213dc01d2532060a0ecc0f90b4a038c2d18eb90e221cc400c81d90baa0aa420182110c7618bc31e9475006a44eca309689101e0964091822683b303e42d2805901c6168c75c87110e6200642a9870d0afe1d3c02f827b05820aa420188cc81f3169402c80e30b463ae431d862f0e221cc400c85530e1a3d0c07c8bb5080607642bb84750e9e0a0c15482c194621dfa141c2030efd076658980772cea0aa207cc5a500b2038c2d185530d26118202cc0090e223ae431780e3015e169402c80f902be0e2c17d8f99276e020c358900c81f3100c0b6815f0e6207d4ab5907107160f442b3824b00220d6c7f58e7302ce10cc53440599d7218ec00c805905f651840ec405981c61cc400c85530e1a3d0c5da838b05f63e6402c86090afd038e75c863b0c5e002439880e301f2168c2d2857916c60bec0a7c14700b601545fa86b909fa118207cc0190aa61c341fb40e38b461cc40048eb90c76117c38880190e1a16942bc874f01f20a0c0718761029d038e75c863b0e223ea4071823c8507002438885a50e1a3ae42bc80f902be1cc49db8675070a095414140f9823e057c317829306a2))) (q (ReplayFast.packedGroup 6 0x1bc1b58fb680cf01dc40a83270dda43bc44786c70c9a0e3c4aa402392da1b244f5400b808201dc1918191102a021c045800b03ea43bc011846b08d20d240f180b31d4a0e3c77e82611de9008e0c88815001607d419681310aae0c9c37780850bba01042bf8b130ab23004011400b832217740208815001611ac79d917f00ce1314011c8790112023401140678bba2054235917f10f20224046920700aa2c4c011c21f0d8e003e2dc896480170644020800b0986118c1ea400b810a20540c8807700e6177402088251c5e21e44478089011a021c00786ed0dde0c1c011828f18ce002c04c89e30166113c1c7822900ce000c192864d1dc63b3450186b7076a16ec77383e11dc1019e2ee808500460a3c4f18c670112023405e84ef1e9e0c94805400b810a01cc011828f006a0c1c00580bb01120234098811f023a0cb40338791238e025c5808e49203a05a40ab40978e1a01dc35c815b2a0a1cc40594067810a0a3c01a811f001a103c03b87330112021c4068ed30d724b2419c4023860e1bb403b8085012e02a40118ec5023e2eb401a815b00ce02ca054c0850112023404590190d82047c5d64023810a12fc2778f3b0166019c01a811f0152467c1e080d1004502ce05f8076812f0c1c37685dd00ee021404c8097016613bc4f18067017f010c4d740b3811a022c81c83251eed025e043808b1dbe0c94001406780ee0e3c042802f062218f41208097044a288c3658066801f064440a8085065204c404c800f18ce068403b80431431003e0c88815001a01dc19481310132021403985dd00821c342078733011202342bf800f016613bc05f80bd06720e3c66086b1206502f6042828f006a13bc05f828d0e1a003403b808d075e0ed409289ab0232050405e838f1982038437d838504aa427c20890dc81c3034c38386bb03d21b9a05fc00d0112023481183b5028203fa059c085102a01dc039870d0112023404380b31e123b4c35b86b9076a3c443838f030b123c343a992c9008612dc50f40b3810a0a3c01a8815001a01dc194813100e61c342078733016611bc40686b906da0ce2059c085051e00d440a807700e61c340468087076a049405e838f01661c1c1c286b904aa3c9205ec00d081e05ec03b40b38df64b22007c1910bba205419481310afe0104070870d010e02340458ef9102a0ca409885dd0afe021403988cb013208a4110808b010e3b147df8ebb0fc23bec04580871dea20548a680770166003c05f80bb017a021c0458e83116e0eac2458e050d4209ac77e40e1810a0224046808b09de4a7c80c86c1211218d45d6823d024a420c3c88fd7116e398a039c705060a0ca409885570d263212020c00d032222f441d8815010a0a2407084a907ca0f1c4d5822b0bba003403b8289081e023404581f5065a0c9c0988305274a4e0403983d108260ba45208ac71f7e15fc27786bf1fae0104365875f02ca101c49040e1902a064403b81c1078e22c4883808501c2564c02781f525320c9c18293a5270205fc1e88155189a1d6c365875701e1038603b80e103ea013a070c8150322070443c83270dde038410fc089011a16e450141c1852207d4196832702620c140e0821d838e1f3a105c983271224d2058c22b0012051c0588076832327ec00480890fba021c0c8899483df013c03b41e190f2209400680850112022c4c881350e1618bc10f820b051629844bd93bf13360e9439581ee83bb00244bc41d98db23852006c07703b226c438b800d0e71076603b800d04f9068e046808701163c9435b8efc801b275c4598825001a068a0a3c8250fba02240438e2f028d075e4d790ef132106be4e08990830721e44128089011a04d40d78e2f030506be43c8825137238bc09a41a380ee1ccc50c813f138638bc1a2400d801222cc40a87dd02ea01dc0448087132a26c48b7813121de07d47c9800d13f606469c4894883074de44dd41358112023409a415f904a0224045815f12f245644bd415f904a38bc40a87dd00ee0224043899d125a43bc9c481f502b626e20a7c289031e0cfa0a3d389125904d64c39379131501de03b89d7122e070c4a4412b8d0624a2085c6c5135d04064aa86c9134903fe8528411212103e627593ce80470214073834d0112022c762901501fe04041b28363004503c650f86c513e5038e113822c81c31b144f840db87be25e203bc0770b4e28b203bc07701b6038448d80db00ee03840e2894c81c3002407080e301e2169447f40f181c607142d2893a81c745dc0718a69026a24a2071c08d01124de443d886f22ee50ac09d88de81c324140e2893e81b701dc50a8a01002a16945f18cf3121604dc8bb4077945a036c03b800911be0f0c3bd896f2b26175c53480e113ce1b243628961038e27da070c089010e04ec9c487df10de15bc18788f881b701dc00482f301b625bc2eb80e1038a02340438929126624d409b852f08a615bc42f84e481c302240438be3135a38ac4a040db80ee0f0c3bd80db2b2633ca06dc07707861decac981c5127501de4e1800900ee16944fd40778112021c4ca8e2f10524e2c4a4406f9446021c045806f01b63ba477686b70cbe3bca037ca2300ee021c0458efd0d6e01ba06dc0870cc2198c79186b70fc101de046808725b23bba020c28917860e9c88e86be80531c342d54019803200a401280410b4a) (q (ReplayFast.packedGroup 6 0x6c021814109e901c60218733010206145aa91c3157500b61f787770851006e00d83ef1e99006e0228e1d1ef6050406f80091a86006c02780630712096c24982b08037011400d8733005a007c017803311ce16aa016ce1d008a006c0a080cb0e6602bc8ec802d011e1be43818f7b0042124c70e8d430d8201c43c88053020a3c4c601407182461084038408fa59e0fbc7bd872b005700ac65f402d9c3a0b6c0228d4300364b3c1f78f7b0e560504065812f0eee054c8ec8e4b046208f4646802b2dca100c0a68070805706cc369401b808a38741f780cb001200ac00d802d011e025492b8223009e024c6a184f92d2211da049c38b01250506a2b81d907d2032c5e880090eee058c02183cb069e26ac0a0416381964b3c1f78e990b360ec2065c3dd01960fbc9678e1d0cf6162c80140cb82be00241ee87270d361ddc39d88b3102a0204065816307d22a920b1c04300121c9c3998777205e0f8c38685dd082a2a92065c0090086032c1ee869b0e7602044598825102a057c39993610052058c81783e3064a17748a483b90db20d445334163808600240a3808082bf010c0abc0090281032e0218009025e032c027815704c6098412e90f10bde4d840c3842307e6058c21f89f5229d055e3bb8261287d032e1ee88870bb6055c065926f20a2598c8a48ea882af0f744438eaa82ab2e8c5ee8ae517620c2c0b8920e8283013c0fa8140828f486c8248bf682831464824837f182904a609481cc825f04bc39981ab0b5502de0ed80b6826b09f4a75412b842a0e52094d21b041d049e37a870b2cc1002e00582be823b002c950411980161f4a062c00b0189042e005923680d3002c03441018016492a07fc00b1d6503e600594a681e3002c4e940e18016516a06dc00b28f502fe0058eca817b002c3c040bb80161e1a05bc00b23c902ce00591a48163002c8e240a98016469a04cc9f51581025e810901f09323912046d1f710ee05c41f6937e81132d24043d0d719e1021686b8ace80ef33bc86b8b4480e72e143638cee80cf1dd410640618b3e013a02cc05905360a7c6d740599b120a5c6c540078a1a1444280829300e6163c35b80071b6236ec043829500ce364a003c5110a021434039858f010a001c1b086b32a39001e28885010a1a01cc2c780850d6e1acc2c880892412058c067858501161c1c03b874d065e001c02c8338800f18ac2f093d504421644904808b0b0a025403a829306be0c840f280070402465c79d823700c20e5c1f1407780ee022e3a1874b08524ada044c293003a049c09480f90e0e021e6a88db1052e36ea042c6b7211e0a4c83c8e03052a019c8204073a172163c84d8073003a049c09485911bca0a4c38386b521060a5c9278f1c80e7163c84d80730b1e426c6f282930b0a16440429083052e0a5478e9047011e015c10d40858b2216142c78de50d6a0b84b02854d2a3a0eb403bc913061901ce03b802d004200cc633858f1bca16442d1807321061ad42a6954d08c6150a03bc0330b1e379414985850b2201cc84186b523b21534a8e954d019e0eb4489853f0b5613c439e874e80e700846f28293052e0a5478e9047253e0e74233406f8cf21ac2033c05701f101662d385448083205c1c783e280331deca1f400fa0920652006d327020e15aa005c077001622cc13e89b1001622cc881807680170024037800b00ee003c0fa8073003200341018209062e01644ff400d801e07d4037801900ee013c006840f0047072c1ac4019904a003404480190046036c4bd40238032002c41280771c5e440c4ce4019801e07d4039806f0016209403b8209004638bc4e480191371008e0128986801f002c03b8041001e008c0378815010e019c0428979134a07040854085902a008c0438067001e01bc00580770e2e43bc39b869b0086264431781c72ac610e2033c98721de269a007c067010e01bc40a800d081e01dc0428205001d021e037800b102a01dc1018209062643f44cd4067801601dc020c041104a2054006808900cd008e03780870162008a043c087011a022443c93790aca01bc40a8183026a080c87789a88047022c04c808b0016205403b802300830104189408b810e01cc0378815010a080c05b8022810f01cc03787dd010a0224043808b012e02a405b80b30d8a26449c4894281670224043820a8153025c41280a9035e1b144c18e2f136d02a6039821300dd0266317863f00e61594037814703c2057a04bc0b100dd022e046808910f24de42b2800b102a01dc09a8a0d21de08244d44073811a022443c93790aca01bc005800d081e01dc0f780b100e6060c506820906b101ce2b2806f039602c40c1406f83220024039806f12e626540fe8a1880df01cc03786c7143101ce005881500ee18bc0ad81f5001243fc4ca406f8016205403b895121de0c9c195895480cf019c1ef8e2f03b9019e4bd90ef1339010641288150112022c37583a5064e25ea011c077001f010c0eb400b8016064400680090b4604aa005c00b104a38bc4e1400b832221e440a8089011a0104005802300ce07d4196832702621bbc589800f0d9216e44f4400f811202340074067801607ba011c00b008201dc0c88067072a008c36386c512b5019e2278323102a07d40f3832721de0c140338023020243c403b838f0ca61c34046808703463c94787878d1232) (ReplayFast.packedGroup 6 0x36dc6e985870b1e373c6ba8515034e010408c41358e161bd43798709154504260848d311b9212640994109802e1c2c384806f04ea1a2c0088dd080df1c2c384806e820b371c2798d4e81ef01d406a81ba81bf00fc01e8d9081b306fc06ac0d502ee34da06ac497093e34d2047c4a5094234ea029c1330e921c2c3868df51a7e12546f084710c8220cc02984fa806f1d243a587430e1e34fc0b581690b3a046c6bf4017802e1bcc37c8037011e58d400b803707d603540b0808f01be162c06c96b281ab023c01b801701be1bcc37c8381083258ba047c037047e037a020c1631ae900de01b824d005100de020803704ce00a201bc037002e037c37a86f31a7e1a546e88dab0b1e10640798d7f1c1e3762020c0df0dea1a6c385870907b61bcc34a80370e1a1c3c2c7814b07c601040b48d2680bb0174252814680bb34d40b58d64806f0994014c7490e161d2c3a187090e1a1c3c0a583a0802f00dc06f870b0df21d2c3a1870900ba381c5e5801704ce0944014810902a205cc99b86e5027100a606f8017026609a4128826700ba00dc32e87490e1237340148d31002603dc24e808f1b92371433c858f1ba635d42848232802f017406f8e071796005c181810501aa00dc09992b71ba237342538d30802f1bd437980e5002d03565e58e070dea1bcc084815d2a520c0a047cbcb05b24cdc20581091f4d017601b80df0e921c2c3a587430e121c34387805d1f3a03540d8813d0672023c6ba83db02ca04d209ec05d0e86037c01b8f9d01aa06c40d6869b04ba099c13487090e1e00a46ba8d8d1a6236043078169007a03cc4af8ac114d24a040c594d281ab0bd47ad86e30815017602e8037256d017617a82fd01be1d0c02e87ff1e161a7c0a0825d1ba1017606f80371b8a1be43a5870901aa017206bc709005103566e2870b0df24e041bc405d89c22cea01bc05d02c203541a680df0e921bd437c87430e121c3411f844d2c5e099c13281b5035a3b947fa85ab0c4657c47e084cf027a2d4c5458035006e029c06b815f00831c2c384870d0e1e35fc0208d5a82bf03cc385870902d24a041ed8d8481af349469488ad1a4d017606f86f50de61be40af80d701ca0b6416b805d002d057e06f8709047e036401487490e86057c31140d98e921c2c386810902e603641fd854082e71bd4379815d0be1057e06f823f0dea1bcc37c858b0b0e3fdc22640df81be0556384870b0d6104d60a5839881bf1c2c38480df09d21bd409a81571ba205541328d3f007a54dc0af91270c3e149c2918df51bd608bc6f8415f8dea037c0ab8dd1049a36ac3848d1f1bf6057c35d416382d234c20abc7090e16004209ac1570e161c2409a931524da00446e8808f04ca10040ae8152826b1c245f280df81be058c0b986f50e1a00b409a88b310da33e43628ce7026607aca408d0682e7037c3858d1882c71c2c1c780431a31037e0b1870f0e161c3438480de82c71bd4386802d2a6e479c0b986b71bf6058c1268dd082e71c3401686f52a6e30cc6f886bb0a02187c2938df51bd610d40b9884710aa134c25a41739bd637d4ada8fc32cbe27946f041639b56057e333847b1bd5055e37a968082ab366c12c8dd082a737d469f81332cbe4ae42518de0829b373424e8dc8828f2c6c69441418e963d0c703413986f63712097c2852a6e0ae2095d1f304e6534a094c27d11662054040921b0771048e004848481cf086409540cb863a2b5a016c02d069d003e0fa8009001e0732064cb8701271b1c67a408f86723742033c1f5025100b6004801b00ce023c0498c61079e439c13e88b3102a00b2049c0430126030e0048bfe81274c5404787751d2e006c0338009079e1ca45bc89450bb60ff41d48c932b521d9c311408f811e019c11a408f8012013c0fa808f04fa22cc40a84850659023e033808f009d019e0338a730eea4c542fb83ff0126176c4a28c930c45024e03382030eea013c004827d1166205404981f50012486c48a832c80cf019c004801b0e66032406180cb01bf317cb2e91ff02e5032e0218009180e06ac0658bd315ca077c5ee40cb80121ccc1f194d28187019c02180091835024e1068518811f07d4007404980120202013d4970cf6387200dc01b0eee083400d81750036244401387290e1604bc3bb804907860fa49b08139265626ac3b582cb1c7a0c7c89b85808093002400d8049011e0cc4317815b01260204215800901021cd44598815090a0ca2049c7170e2a30745d2817915f1023e00d82070036009c0478e4b1222157c600408f804e006c488862f0e521c2c39980090e0e0c84a8293bb08a216aa013c12f00360e5404780270e521c2c004862f048640f40ba83cc811f030c00d4061a6264c32016c0810772121441a401b8eee006c1e585710012006c0308777079626ac0168e1d00860504399801116aa02040bc8cf480c300b470e815e805b006c01682fb00360f2c3bb842907de057a016c6df0036023c01687770796024c06582f701ce10b42ca80a504be0182065d4552d1d023e3bb801b07960fcc712402d8eee006c1e580930a3a023c01685fd07e657c439f876c81270b6c1eb408f8a3a006c79f808f20a223aa047c01b005a3cfc0218c9302ad00b600d81410e6600441e5812f0eee002440785450852040c01683d1057a010c0fa8c0702aa1cdc8c081468037)))) (q (q (ReplayFast.packedGroup 6 0x12e01f824b238204ca01fc03f048e34c201fc03d00c634fc01c87090e16005c69780071a76346c514870f009a03f43a582771a5600fca6b81fd057a0ad4b2090f91a7240341b485031a6634a416281a5016500f602e804b000e01ac02f867f0d1637d46fd803d1b36091c6e8403d858e1c2c386803d0946378423896ad099e1fcc6ab403d807a0b1c150940280bf001c035804b00be0954037408bacce365a037c14d026501ae025806a80bf597c099405d8096001c00b8dc11b7a34bc33f8dbb00b31274099404b80b2005c02582471b6d016600b804b1a5e001c6de84a70cba362c7ea87a3112e0172025c04b000e016202ec6a903ee1a9202cc70b0e1a04cc047849f094e379c6ee929b0d1611c4b56805f1bee133c6a980411b2d012e003870b0e1a34ec099808f093634d469b84712d5a4a6c34584cf1a4a017c6a08d2b00830b1c3f940398dea1c34016838f05ca2922003c0070d3600e400b870b0e121c343878133002209dc138823f0082017438580070d3600e400b870904ee09c4008823f00821c2c386847109ce1c2400886f500161a2c35d40418266005c385870d0b1e03540458641241100fe69586491a6900de00b80591a9a351c14a8d4a800f00fc09980070072005c38587090e1a00dc358900d04e22a9c0198833264e03da01bc037016a02a42f08007007e00e400b865d009601bc53f826d1b1a36dc31b8dd32cca0b8c01e80f3033a0b1c310847f0082042a037c01701ca09542c7806f1b16370c6cf8d730a2a593c058406f80ca03d40378d9d1b0e35bc0ce8515018a036c0b492a280df01bc28a850d1b5a37cc8f495f51ab101be07a819d01f236b46b882c70161012e00b8dc11b3647546fd858f058e14540588d7e806f02d4003803f0072005c28e92cd1972012c80680368097147496682e7140a197400b870b0e121c34387806f0cf6036400592ad2632040c1f18d610096357205ac0a90bc2001c01c80170e161bcc3a187090ed202d480686b100de32e406cc365001502d605485e10de61d0c3b4803f00721c2c38480370db21ac201bc51d0266005c385870d1b82366c13880b501ee11c42798037099e06046ab40b58d16396401984928153001c01f80390e161d2c384870d016a0364054802d01be146c52286190a8a3d4c1f340e58de61c2412a812681bf04cc00b870b0de61d0c384870d1bf236643b48dbf0d6201bc33d865d1bd236a424c91e91bbe59146aa40d9800e00e400b870b0e12034407282df05c6151413886190d6236646df8da91b661974b5c40b58072005c384870d069a4034b32826d06ca16ac30c8dbf1b5222946be40a9802e1c2c38480a9016a37e46cc8dbf0d62095432e8da92c9a46f43cd956910fe05a46b5922f1af902d6384870d0c3216aa054c01714fe373c0da840a807f34fc06b86191a7a018c0ce870b0e1234fc358865d007234ac00b8d2f1a5a47a408e8d250a1a57d469c4007800e00e46958d33002e34bc01f865d033601ac69691e9023a349428081032bea151469c86190a1a34f2035cd3f00c709546984007800e00fc01c801704ee09c411f80170115001e01f8039002e001c37986f9001619fc31b83850115002e384870d0b56186450b40078e1a1c3c0a587090e1a163c2d586190c1e04cc03180170de601ac24c8dbb1bae37240868d671bd20b1412a819b02d6074c0938007001501ae384870d0b1e16ac30c803f0cba005c37986f700d6095404581271d5a02a46ed8dd51b72377c6d182c501ea066c28884b881531c2c38684710a760dba035c03f0072005c65c8dc70e161bd4386847109ce1aea031c03f00721c2c386870f1b36363c09980631b2612646c8847109ce13cc6ca8d470a1601ac6b7811b036e3572035c0171b160b14385870f034a28d45ea8d5c80c7005c6c580f50cfe361c2c78e0f1add012e6af91e9000500fe02581551bb237e400b8dc11a7e00e46cd82c5007e11ec2c78df11afe1434058403f9a7e00e46cd803d1bd600fc035404b82aa34fc01c8d9b1bb2018c025858700d7066c00b8dc1058a03d46f580f700fa04043d185130a1620446fd8df110161adc6da404b81be34d40258d2a80c71c2c38491230d6200e46cd8dd91bd600fe69f803d002e370416287490e161d2c3a1870d033600fc2858df12c8210f42738d57235e02d42ce403f9a7e005c6e080f5006e042a01cc0170e161bd4379870f0072018c02f9637007e0984123869506920a4c0ab8deb1be234fc6e08dab00d6142c07a82c301b237640cd84110151036601c806304c2091c37986f500be58dc34a80d90e12347c082870f0e1600fc1a486c102ae34fc1558d571b56005c6e082c31bd637c428592e31bf2067401b8d82820b37b4b5840d98072018c12386f304c21bd402f96370d2a00fc386802d0dea174435d4063807204cc13080d9007209840318d3f04c207d41238dab002e3704384870f0b1e35fc0b488a502b22b02031c58f02661c2c384870d0e1e0176347814b00b900fe385870d087a139c23c4039807e34c46e3805f0072092c6e896371b92127c0994039807e371c6988065002e36dc07a870b0e1a1c3c00982c304ea0e8c1a592051b92133c273810500c6372c01c82930a1607fc91c81b9037a3c7a01fcd31007e37442528132807f34c401f81090496004c09a8d31002e) (q (ReplayFast.packedGroup 6 0x3a000c03d000e084c000800f801e00f2000c03d0012001c001852d0bba11a4b4a84cf026618bc98682610432084c1038b4d00c2092c60083d513c655bc73280132a0a047c25f89f90c5a0b0c04b84b10b46163431c80d101d2162439481970dce0f240c689fd0736188400091da807b001c198862f02b61ccc00482cf007a1214a69403d983e05e457d403b8bae003201cc6eb0e261c5c1938ba8800f010c6168007002a01c201bc16f14be4e1409786e6802f115c099400d95622d2400681c3193100460018e92801b0044684801b1a1600341c780af007200dc00b8c6317163f343638131068652b46824017801a05d401b80390022342400b80730d8e021201bc039001a009401b4039802201246844037802202246844017802201dc6844011801a0bcc3bd80110b4a1c940998c63169233c41a98d04801b003400b8d090086341200bc00d1a1200446128b49002e00a6ae88330802f04ac043401180122f7a006c5a50e4600245588bdf001a485c682400d82663094678830708ae5192003c009069a001c0218b1f1782470c547400b8c7a00bc147831d019607b48254007869a010c5aa81c31575000e003870b0e12000c358826b04ae098c32e80388007002c001800700ea1d24385874b0e861c24386870f0106163c8ea80111bd6374412f80532d4e12142ce400b8016001c0068029006e000c8ea80170e861d24385874b0e121c343878133002237ec6bf8dc11bea37ac1638509092a3784320826f0b3a059408780f0806f041c9a04029806e00362c3800b8006001c37a8029007600f400582531fea003201ec743007600a400387490e161d2c3848dd11aea5a9c1ed8165073100ee38587090d621974003826304d6095c01c4029800e1c2c38480290d6209ac12b82630cba000c00b8d8d1ba635d46e78dcd1b6e004c1638515034e03f405b4039800e005c0418d8d1b6e004c8f48d4e8053000c00386f50de6285c01c8691047e094c0144039807604cc3a4870b0e121c34008847b1bc213dc46c40378006001c379870904ae049a001c0030072001c00b874b0e121c34387825f01060af440b803d01d635746b0829f1729000e01b85e10e1a00b4365870b0266000c3cc908a8007000c01b85e10e1a00b436587550e1a1c3c40f40038072001c00b808304be031c01e8d61000635741298d5f05861fca01bc0d70e1a00e400380170e921d2c3a1870f0c46041c996825f04d6094c0418113057a013c06384fd0d6e00dc5198d611aca16746ae8d5f000619241c1403b800e1c2c38696388073001c385870d00723734099803b0942126c6e396391b9100ee00b8db7000e1c2c384803b1ba100e600380171b6e1c2c38480390077098c3588d8d04ae197400991e90106353a01cc0070072468c6e340398e121c2c6e88011000e041c0998017092e372434594f6800f04cc01d8039000e005c3858709007e34ec69680411a6a012c1388d2b0d62076c32e964b23d21ff4692884f2d5a590469b8d390a0a10d4245404b8e161c3401f80411a6a001c69d9205087634dc24d96488083001c01f8d3b094234fcb238007007e34ec24a8d37094234fc38587090d6219e46a085090cba00ec07e80391a5a34ac2c780f9033234a201fc03b0072001c00b870b0e121c343879659007e369c0208ddd0932023c6f38df50d6219746e682610b1e365c6bd964d237a1e6c91d8167029635a2020c007007e01046f3849f1bea012c1308dcc80971c2c38480071bea1ac432e80411bce00e46d3803b1b2e59348f487fd1aa6213cb208def086a142c24540418e161c3423880070072369c01d874908765ab4902967f1aa6365c32e91e8807f00ec01c870b0e1a128c24e84a7007e36ac6d18da508e25ab41d18377099e35246c380411b5900fe24e84a3007e47041308dc70e1a0e8c6e4403f80760b0c2518039000e005c38587090e1a09c413686b1007e022c6c8843b2d5a0ddc2c3858f1e36351c6ce8d991ade357428481a7146900fe32e82c3093a128c00b96592c9a1fd43fb91bd235a1ea43cd923b007e538433c858f1bc6161c6bb850901c2377a01fc70b0e1a1c3c238864110ae133c2a7803f1ace35440b396411af237942c592090a0637a405f8dd6807f1c34387870b10ae5ab4001858f02ce351201dc039000e005c38587090e1a36f46978d9f2cb200ec3cd91bd0266128c24e84a71b7236ec6e083a306ee1ac46c5964f2bc100f6386870f029500ee00b870d0e1e00f403e803b00c900f600b83751b721c2c386849d1b7610ecb568f1b1ac201e42c781671ae500e6003803d0e161c2401c803f002237d201fc2551b9900e600b803f007a1d2437c874b0e861c3c025804d04aa0174149805f21f238e41a6900d06d20eec01c8dc11b3637646bf829f034a355c03f859d15aa0ada01cc70b0e121c343878039033e018a032c14b1ac1018e38587090e1a1c3c68d94d70296357202fc29304aa1c2c384805f00720f9a02fc0171b82366c14a8db480bb013412a804b002e00fc01e870b0e121c34387805d21f240341b4805f0072067c0318b531ab9018e38587090c8e346a02fc017000e01946e08dd91afe069407f81531bf5017602682550096005c003803f2cb200f43a582b500ba37046cd93471b6901763848039172901360258017007a1c2c38486b104ed) (ReplayFast.packedGroup 6 0x4c18082fb110e3aa498a401380260bec02cc5a700d9004e00985db00fe4c52009c2fb0b4e03c4009806d0d36176c17d82f900fa4ad4a9a85c08027168c07885a7010e0be400480ed008a18bc03085c102960ab487c8f8d002609a40fd8e191f0a01643338f890c3e3e3a078c5a705f601ca076c0090b461212075c0bd018900be073803b18f203a4062802f2bd5037636f80e501ba20fa006c0bd013a172c00640e98b9e0032073c4c500190396264800c81c305f400640df8996003206ec6050019036e2ff800c81b3180c00640d782fe003206ac5610019032e2b1800c818f175400640c38ba6003205ec55b001902e65ce80b88177281407640618c5e018205cc3c709c102de1e380dc807f24440c7401b805a00fc1ec801a816b1c74271402586120c1c012409d8c02003204ad0af03a1010e1e3800b012a029c27780350086047c04e40b18d8a00060008d1a8133000404c40ad80022b02044c001102d021e0008d1e810b0004517408380023df2036c00100d90206000868880e700041f3407180022f92037c001196101a60008cd880cf000460c404f800233a2024c001166101060008b5c807f0004610403d80022e5201cc0011a2900ce0008d22805b000467f402b80023162014c00118e500960008bfc8037000462e400f800230d2003ccfb0003003c0008029001e16cc012800705a2006c05a8b548053003c000802b0052003c23493b52d2a0094016872b05d618bc2de8f3b04c2092c039402d801e00a40158469169a04cc2ee8007004a00241e7873305d601747258f3b04c2098c3bf8f37008100ae003801b0052009400483cf00560214523402b800e09f40128009011201c41dc402984fa22cc40a80250055001e003800f015e0002003c02d001a0094003827d1166205401584c1001e15540148825071600240ba88992b4202041dc846b02da4d3cacd83d114a100b60128007005a05d4019402d804a001c13e88b300122094007801b015a00b414e803907723fec5aa403982ea001a019c01b171d00b60128007001205d4094402b8012019c02740298052009400784af0bba258a014c045000d00960078001004a003e014800f0056084c19880490246254c62d800f014600a2015c00f0052084c05888b310da0834b0683950012052405c40298036030a007c00f069a00a2007c02b00660cc410c820703ea003c016838f0c5e1a7c024803919e6308c5b58713007a0c9c377873911620ccc3649107001a1764609403d80660e3c0169215184500e601580331fca113c01c8819103621cc45e8806807300ac019833103ea3f94227802d071e01240048039064e1bbc7de4033800e09f4459881500560124317891101ce01bc01589110c5e00cc1ca8f3b089e16644718068806700b467e802b042e18bc488817501ce323c05d81f51e7602f40434029807a07d48248048801f031c0248029244222cc40a800f069a43bc0fa803c801f031c01492211166205401f802b009200cc0068083001e3cea041c0070c5e039c488806f83ea081c1938305010500ce0638029244222cc40a802b0c5e039c48880490012174c03785e10066032c01e81f5180241bc05b4033806600c41e240cb819600aa037c0c7005248844598815005618bc0738911007e01243aa86cb295254ac1ca81f5065a04ec0378afa819718bc073891100dd00a601580c7007e0124014833103ea1c4c90e838f14e9031e0168049007e47fc561403f805a33f401f8c8f018e01dc10b40c78092002401f8c8f008a00f40fa9215016d00fe0158911017607d41ca803f1e76166431780e7017a020a05dc03f22f622cc40a802b0c5e039c4888049121e0c9c1828c5b0176020a01fc049007a07d401f40bd80560e3c0249561034209e47e78c5a805703240158049026e0e4a05dc28f2ac1021e2cc8086816f43bc90d81168113006c68e40778bb601f2029c05314be08b422483c7045a0a2403b407180361ccc5aa82cf0286329a034c07100190196513800c808f019404440438bba55cc4f1401b8036010c012804906461214024804304fa22cc40a8835003600ac59e8aa918b6070cb298c8e80573eec024401b8d8e02dc00d8b970e2625c44ba873300120b3c021838b04fa22e444988b3104a2054458838f081e011409f8b8d16e657b490d80470d8a07e45c08069044a38e411d823f028a2e4c31287030df608e4337878b0d961b3408a84370d7e110405e80bb098a2024401800d05de0a042f18f9f20e641ec1e8802a80d3011c1a6801304fe4dfc970816d02220f440348caf0c5256843c58551001903162e4800c817f237400640b78c7e0cea05ac1c3072502ce89a8b5080d7176c03540b184fa00f2054cb6502762e1a04bcabb03fa2952047c1ab0019000e00181d48117000c8a3408980063302043c003133d02160018e9c8107000c532407f8006107203ec003100101e6001929480ef000c8b8407580065812039c0031d6d01c6001943c80df000c32b406b80064f42032c00327e5018e001911480bf000c8a4405d80061d3a029c0030e0d013672784d7051207c463d895c80970c5c10e40418006244c35686531cdd00fe8248c1e800f1ccc00085ab000200f40fa8009000d003e22788e2800f1ccc1678f4b20921a5c60f813714e9000601e80070002084c131862f2aca))) (q (ReplayFast.packedGroup 6 0x1abc295800b013e0074006803900320322010c039003f0714554400d8002003c00991610d364d8409d93cb001a1bb43778305061210ac2b48e1d00f621c43658225004e224c3368c6e801b0004007801302764d848b090f30652005c409881923ee21cc4c4803b0d5e000438f800f0ef60034635401d801e004c01c8cd702764d8462b800b0012209c04e814b1ec9006e01c8122803300640004013a6c2004c00ac00f001200e45878b55167a0c2400b8485236d004e8e780008017000438f92170b4e4d846348b510002169c01c8cf30e3e003c3bd82a305ba113c00b830f19ba0164073803b01ba002a008c9df0001003e00080090e461dec90b839717ce50fc1c8400ba6ae14f2003c00105e631a44139643066a000e01d9000800300e4020802d000202040ba8001009e001c007830f002a0b3c183801f236d000600880030002001c039801700160054167801b0052004c0209101001d006e0018001001600541678007002e0b74020400b8012000c0398011001601040148001000e005c16e82ce802702bc00540038082001c00482cf0112004c001803d005218bc184801b0a9605c404687db102603bc0c940139222001c01f8009008200a400982ce803702f40174013802603ec01d40138c5e3e2cac280fb1026039c8fb86c104f20a1c9bf816d002603a40658034802316ac00285ab0eea006c00e8011000500762d5801b0bb600240e78078801b027400685970ed9006e040806d0036028c014401b803601b400482cf0042017c0638041003a001a010c01b011e01c200fc1370159006e00f881910e600e4003800900360b3a00fc039000e1ca4036808100120b3c020802b01f600a200ec08105920b72005c021062e4e9400586d5003a047c02d801e803b002c52086d504b2002c52086d504b6026400586d500420c5c9d281250422007a005c02500460084005801d062e4e9414483c7254e5a1400f812d024a011c8f395950132093c12482b2803f0c5c9d28289078e4a9c8329685175a038c8f380c1008d002e18b93a505120f1c9539685023e02dc02a8035175a002c8f3872f00a500760108317274a0a241e392a72d0a00cc00e803101ae00dc05580d3003d00deb42802100660c5c9d2812d09ae0d9414480a507ea013425f86bf0a4e4ee2019c289078e00cc00584a9066d00ce18b93a5078e0a2483295f909ae0d9c0298701175a02841fa8095009a039406296150b55008e0538080804300dc01094f9004a00cc144968500020f1c01182b31906015c00584a9190a00d49d280b9023e035c043862706724d6c1678041001e02d40034023806e00941578023010100de010803305121b5452094e309da06c412d825902420262010c289078e2f0c5298a6d077a1acc2918037051229b418e831f14a62f0c29183c7077a5a14021804501c200840538090804302ac0108b08808b0a24536831f14a62f0c29183c7077a02ecafc912701ce320a021c28914da0c7c1e383bd00962f0a019c2892d0a0f1c0218703063e1b0402483bd008a00cc025c0cf014257e406f8c84808b0a2438186bd14be00deb4283c70daa2904122912705fa00dc38182890d8202ec02280e080930a2402187030d7a297c3609685078e53e41d98455259a02fc01986d51482091401b804583e60a64708403380660252021c289078e026c9c084ed01a2538c1738c8314821afc019c4c3008500961a28323007e012c0198085059e0f1c144803f029e58ac012806f0d9607d4368800e8007010401683c300061df4031806c800701240078039000e0d14041800305a60112001c3450092003c01c8083000e0b4c00140598076039c27b4049815e0104016c02d00dd000e039806d0c5e0194073803b01b2036c41792e906821cb40014045813a507a01cc0450b4a168c01c81c5015901162d28040805b070c056402b8c5e014c8428290804b3cec15d82b505fa4dba00fcb0925f5006ea1580ac8027035406f80e8800b00242d382cf000a011400d85a7002602b407685db0efa01741e1801f103221cc2d180252d32001a012c0e701d5001602c80050037169c02040058012169c167800501da1df4012801b106a45bc01580112ca6019a015c06b0055006e00482cf07961df440991f7011601ac06180810036028c0154025808a169c00482cf01da0094409916f001d00962d3800500120b3c3be80250186022a012d1f70796006c01480a30161006e7a3856c8027169c00482cf0b4e0184012801b07161784076877d001e004c024916f102621dc202808b00d2030c2a5932308ba16d425681890055004e2d3800500c2006c1c5800f07961784076877d080a10a41e8916f0bee204c40c910710e6004c8ba802c80c3169c03680258b4e006c1c5800f0bee00242d3801b071617840768077059e007c4098033035200a200dc0050036108a00fc0250651006e2fb801b00d606d400d85a7008a01dc20682e705be56a4039401b8b4e01b43be943e800b169c17d800500d9004e187856e800b018400985a701da1df42ed80050b4617e4311801b083e017200dc05d00fa1cb417c830105f6002405683c3082e12ac7c0801b0c6a01fc00f86c109023ecc7c180170001007e8ec8075003e161489780cc80ff18d439686bd070e160c03a407d847e15d2002c5a7010a004c0028cbe80c3) (q (ReplayFast.packedGroup 3 0x52ca4986af090a001459e8b5516b62bec5af86c7002e1c64313830715a63e0c37884710a96000a002c0010ef60014a4986af001a014455d400d80720014006801f19e50036000877b002e1b1c006943f14a9003601c8009090a15bc43a881b038a001400380b3001d001e00082f315ce001c00a81c900020bcc00d800715ce00540078835103221cc606800d0ade0082006c039002e007a003c0010072006c5738005001e001c679400b800245843578001001a0064009803926c2169c004800b003a052c7c48f5d061a17bc2588314803b003c00480390276024c054400b80260064005800f038a025a006c00122c2) (ReplayFast.packedGroup 0 0x2169c2ae8001072e000400380390022002c00780090ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39888 : (runProg 6 (evenMask 217) (s39888,get4 s39888 0) p39888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,Z7275,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z4623,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1598,Z5433,Z1598,Z1598⟩,⟨(R u107 Z2439 107),Z6715,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3752,Z7658,(R u84 Z179 84)⟩,⟨(R Z1046 u53 53),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1771,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1771,Z1771⟩,⟨Z2651,Z6856,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),(R Z4012 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R Z4966 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4266 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1391,(R (R Z5265 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3317,(R Z7128 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7355 u28 28),(R u65 Z23 65)⟩,⟨Z910,(R (R Z4698 u56 56) u120 120),Z910,Z910⟩,⟨Z1650,Z5471,Z1650,Z1650⟩,⟨(R u108 Z2497 108),Z6742,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z285,Z3824,(R Z7733 u28 28),Z285⟩,⟨(R u54 Z1089 54),(R Z4860 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1830,(R (R Z5635 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2674,Z6890,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z421 65),(R Z4047 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1282,Z1282⟩,⟨(R u71 Z2018 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7020,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4318,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5320,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2241 107),(R Z6410 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3355,Z7153,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7524 u28 28),(R u1 Z40 1)⟩,⟨Z958,(R (R Z4741 u76 76) u78 78),Z958,Z958⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2561 54),Z6763,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z312 7),Z3868,(R Z7753 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1902,(R Z5681 u100 100),Z1902,Z1902⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6909,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z464,(R Z4095 u78 78),Z464,Z464⟩,⟨Z1331,(R Z5020 u78 78),Z1331,Z1331⟩,⟨(R (R Z2079 u100 100) u120 120),Z6026,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3119,Z7055,Z3119,Z3119⟩⟩,⟨⟨(R u16 Z769 16),Z4399,(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R Z1499 u125 125),Z5346,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z6526,Z2332,Z2332⟩,⟨Z3415,Z7203,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z87,Z3689,(R Z7596 u28 28),Z87⟩,⟨(R u84 Z1011 84),(R Z4791 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1738,Z5559,Z1738,Z1738⟩,⟨Z2620,Z6822,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3976 u76 76) u78 78),Z7790,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z4944 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1940 54),Z5736,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2866 117),Z6950,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u107 Z538 107),Z4215,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1370,(R Z5056 u78 78),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3247,Z7090,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),(R Z4486 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1579,Z5397,Z1579,Z1579⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3456,(R Z7248 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7313,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4640 u56 56) u120 120),Z895,Z895⟩,⟨Z1603,(R (R Z5440 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u107 Z2444 107),(R Z6721 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z7673,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4827 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1790 u43 43),Z5606,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z6864,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),(R Z4022 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z4971 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z651,Z4276,Z651,Z651⟩,⟨(R u84 Z1422 84),Z5286,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6354,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3322,(R Z7132 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7370,(R u65 Z28 65)⟩,⟨Z935,(R (R Z4721 u56 56) u120 120),Z935,Z935⟩,⟨(R Z1656 u80 80),(R (R Z5491 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2515 57),Z6747,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z294 u78 78),Z3835,(R Z7738 u28 28),(R Z294 u78 78)⟩,⟨Z1107,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1107,Z1107⟩,⟨(R Z1839 u44 44),Z5641,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6894,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4059 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4996 u78 78) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),Z5962,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7036,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4339,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1475,Z5326,Z1475,Z1475⟩,⟨(R u108 Z2280 108),Z6438,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7547,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R (R Z4746 u76 76) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1703 65),(R (R Z5518 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6773,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R Z7766 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4922 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1911 117),(R Z5692 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6914,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1339,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1339,Z1339⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z7059,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z773 16),Z4419,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u126 Z1539 126),Z5351,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2342 u125 125),(R Z6542 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,Z7605,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1755,(R (R Z5569 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2633,(R Z6839 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z334,(R Z3986 u76 76),Z7800,Z334⟩,⟨Z1182,(R (R (R Z4949 u56 56) u78 78) u120 120),Z1182,Z1182⟩,⟨Z1952,(R (R Z5750 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u57 Z2940 57),Z6959,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u16 Z551 16),Z4228,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6150,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u125 125),Z7100,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z849 65),Z4523,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1583,(R (R Z5409 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2417,Z6642,Z2417,Z2417⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7325,(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z4662 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u16 Z1614 16),(R Z5453 u100 100),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2463 16),Z6732,(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3784,(R Z7691 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1070,Z1070⟩,⟨(R u107 Z1808 107),Z5615,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2661,Z6876,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),(R Z4028 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z4977 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7000 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z663 16),Z4291,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u84 Z1431 84),Z5301,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6370,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3328,Z7137,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3612,Z7381,(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4732,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1663 1),(R (R Z5500 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6753,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z7742 u28 28),(R Z298 u78 78)⟩,⟨Z1116,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1116,Z1116⟩,⟨Z1876,(R (R Z5650 u56 56) u120 120),Z1876,Z1876⟩,⟨(R (R Z2713 u100 100) u120 120),Z6899,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z440,(R (R Z4074 u78 78) u100 100),Z440,Z440⟩,⟨Z1316,(R Z5010 u78 78),Z1316,Z1316⟩,⟨Z2052,(R Z5990 u28 28),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7042,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4359 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1484,Z5334,Z1484,Z1484⟩,⟨Z2310,Z6466,Z2310,Z2310⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z7581,(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),(R Z4768 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1714,(R Z5526 u100 100),Z1714,Z1714⟩,⟨Z2596,Z6797,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z3915,Z7773,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4931 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1925,Z1925⟩,⟨(R (R Z2848 u53 53) u56 56),Z6920,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z493,Z4191,Z493,Z493⟩,⟨Z1358,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z6074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,Z7063,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z777 16),Z4442,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1553,Z5374,Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6562 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,Z7616,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1019 84),(R Z4800 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1759 u100 100),Z5580,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2640,(R Z6845 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z338 7),(R Z3997 u76 76),Z7821,(R u7 Z338 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4953 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1961,(R (R Z5765 u56 56) u120 120),Z1961,Z1961⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6969,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z609,(R (R Z4241 u56 56) u120 120),Z609,Z609⟩,⟨Z1379,Z5222,Z1379,Z1379⟩,⟨(R u108 Z2164 108),Z6182,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3263 u125 125),Z7107,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4543 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1588,(R Z5419 u100 100),Z1588,Z1588⟩,⟨(R Z2427 u43 43),Z6666,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7337,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z4683 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1637,Z5462,Z1637,Z1637⟩,⟨(R u108 Z2485 108),(R Z6738 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z267,Z3818,Z7705,Z267⟩,⟨(R u54 Z1080 54),(R (R Z4843 u76 76) u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1822,(R (R Z5629 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2665,Z6885,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),(R Z4042 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z4981 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z7011,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4308,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1443 u76 76),Z5313,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u107 Z2232 107),Z6390,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,Z7145,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7506,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z4737 u76 76) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1675 1),Z5508,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6758,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3862,(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z4888 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1897 u53 53),(R Z5661 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z6904,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z457,(R Z4082 u78 78),Z457,Z457⟩,⟨Z1322,(R Z5015 u78 78),Z1322,Z1322⟩,⟨Z2058,Z6006,Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7048,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z759 16),Z4383,(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R Z1495 u125 125),Z5341,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6502,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z7180,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R Z7591 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z4785 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨(R Z2611 u118 118),Z6811,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3963 u56 56) u120 120),Z7777,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4938 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R u117 Z2862 117),Z6925,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z515 u43 43),Z4200,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5046 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),Z6098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7083,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4461,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1566,Z5380,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6594,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7233,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3735,(R Z7645 u28 28),(R Z162 u20 20)⟩,⟨Z1023,(R Z4813 u76 76),Z1023,Z1023⟩,⟨Z1763,(R Z5587 u100 100),Z1763,Z1763⟩,⟨Z2645,Z6849,Z2645,Z2645⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4007 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u84 Z1213 84),(R Z4961 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),(R (R Z5780 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z621,Z4255,Z621,Z621⟩,⟨Z1386,Z5245,Z1386,Z1386⟩,⟨(R u108 Z2175 108),Z6206,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3302 126),Z7113,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z873,(R (R Z4578 u56 56) u120 120),Z873,Z873⟩,⟨Z1592,Z5426,Z1592,Z1592⟩,⟨(R u107 Z2434 107),Z6702,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7276,(R u1 Z4 1)⟩,⟨(R u84 Z891 84),Z4627,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1600,Z5436,Z1600,Z1600⟩,⟨(R u107 Z2440 107),Z6717,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3754,Z7667,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1049 u53 53),(R Z4824 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1787 u43 43),(R Z5597 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6858,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),(R Z4018 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),(R (R Z4967 u78 78) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4271,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6266,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,(R Z7129 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨Z915,(R (R Z4699 u56 56) u120 120),Z915,Z915⟩,⟨(R Z1653 u80 80),Z5472,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2504 u80 80),Z6743,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨Z286,Z3825,(R Z7734 u28 28),Z286⟩,⟨(R u54 Z1095 54),(R Z4861 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),(R Z4048 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z4989 u78 78),Z1288,Z1288⟩,⟨(R u71 Z2019 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7021,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4320,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5321,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6418,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3357,Z7155,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7531,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4743 u76 76) u78 78),Z969,Z969⟩,⟨(R u65 Z1698 65),Z5514,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2566 54),Z6767,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R Z7754 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1903 117),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6910,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z476,(R Z4099 u78 78),Z476,Z476⟩,⟨Z1336,(R Z5029 u78 78),Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z6030,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),Z7056,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4411 u56 56) u120 120),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u126 Z1530 126),Z5347,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6530,Z2334,Z2334⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7597,Z88⟩,⟨(R u84 Z1012 84),(R Z4792 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1743,(R (R Z5563 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2623,Z6823,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),(R Z3982 u76 76),Z7794,(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z4945 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1943 54),(R (R Z5740 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2868,Z6953,Z2868,Z2868⟩⟩,⟨⟨(R Z540 u76 76),Z4216,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1372,Z5198,Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z6130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,Z7092,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1580,(R (R Z5400 u56 56) u120 120),Z1580,Z1580⟩,⟨Z2404,Z6626,Z2404,Z2404⟩,⟨Z3458,(R Z7249 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7314,(R u1 Z12 1)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨Z1604,Z5441,Z1604,Z1604⟩,⟨(R u107 Z2446 107),Z6724,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R Z7688 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4828 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1791 u43 43),Z5609,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩⟩,⟨⟨(R Z386 u80 80),(R Z4023 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),(R Z4972 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 Z653 16),Z4283,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u84 Z1425 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6358,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7375,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z4722 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1657 u80 80),Z5494,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2521 57),Z6748,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z7739 u28 28),(R Z295 u78 78)⟩,⟨Z1108,(R Z4866 u76 76),Z1108,Z1108⟩,⟨(R Z1844 u44 44),Z5642,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2696 84),Z6895,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4060 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z7037,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4342,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1476,Z5327,Z1476,Z1476⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6442,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7550,(R u1 Z45 1)⟩,⟨(R u84 Z1000 84),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2579 54),Z6777,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R Z7768 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4926 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1914 117),(R Z5693 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,Z6915,Z2825,Z2825⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R (R Z4112 u56 56) u78 78) u120 120),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1340,(R Z5034 u78 78),Z1340,Z1340⟩,⟨(R u57 Z2089 57),Z6054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z7060,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z774 16),Z4420,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u126 Z1541 126),(R Z5357 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),(R Z6546 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,Z7219,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,Z7607,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R Z4797 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1756,(R (R Z5574 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2634,(R Z6840 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),(R Z3988 u76 76),Z7801,(R u7 Z335 7)⟩,⟨Z1184,(R Z4950 u78 78),Z1184,Z1184⟩,⟨Z1954,(R (R Z5751 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u16 Z557 16),Z4230,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨(R (R Z2160 u44 44) u58 58),Z6158,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3259 u125 125),Z7102,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4531,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1584,(R (R Z5415 u56 56) u120 120),Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z6646,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,Z7332,(R u1 Z16 1)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5454,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6734,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R Z7695 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4836 u76 76),Z1076,Z1076⟩,⟨(R Z1814 u100 100),Z5616,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2662,Z6877,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z395 1),(R Z4030 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R Z4978 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z7001,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4301 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1433,(R (R Z5304 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u107 Z2226 107),Z6374,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7386,(R u65 Z33 65)⟩,⟨Z943,(R (R Z4734 u76 76) u78 78),Z943,Z943⟩,⟨(R u1 Z1666 1),Z5502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6754 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R Z7743 u28 28),(R u7 Z302 7)⟩,⟨Z1119,(R Z4881 u76 76),Z1119,Z1119⟩,⟨Z1893,(R (R Z5651 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z6900,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z452,(R (R Z4075 u78 78) u100 100),Z452,Z452⟩,⟨Z1317,(R Z5011 u78 78),Z1317,Z1317⟩,⟨(R Z2053 u56 56),Z5994,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z7043 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),Z4364,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1485,(R (R Z5337 u56 56) u120 120),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z6482,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7170,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R Z7588 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z4774 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1723,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1723,Z1723⟩,⟨Z2602,Z6799,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z322 71),Z3923,Z7774,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1927 54),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6922 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z496,Z4192,Z496,Z496⟩,⟨Z1360,(R Z5041 u78 78),Z1360,Z1360⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6082,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,Z7065,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z778 16),Z4450,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1554,Z5376,Z1554,Z1554⟩,⟨(R u126 Z2377 126),(R Z6566 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7225,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R Z7633 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1020 84),(R Z4806 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1760 u100 100),(R (R Z5584 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2642,(R Z6846 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z3998 u76 76),Z7825,(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4956 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1963,(R (R Z5771 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6970,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z615,(R (R Z4243 u56 56) u120 120),Z615,Z615⟩,⟨Z1381,(R (R Z5232 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2166 108),Z6190,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3291 126),(R Z7108 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z859,Z4551,Z859,Z859⟩,⟨Z1589,Z5421,Z1589,Z1589⟩,⟨(R u107 Z2428 107),Z6670,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z7263,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7346,(R u65 Z20 65)⟩,⟨Z907,(R (R Z4684 u56 56) u120 120),Z907,Z907⟩,⟨Z1639,Z5467,Z1639,Z1639⟩,⟨(R u108 Z2486 108),Z6739,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z268,Z3821,Z7712,Z268⟩,⟨Z1082,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z1082,Z1082⟩,⟨Z1824,Z5630,Z1824,Z1824⟩,⟨Z2666,Z6887,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z402 1),(R Z4043 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z4983 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z7014,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4311,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1447,Z5314,Z1447,Z1447⟩,⟨(R u107 Z2233 107),Z6394,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7510,(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z4738 u76 76) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1689 65),(R Z5509 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6759,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3863,(R Z7749 u28 28),(R u7 Z308 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1898,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1898,Z1898⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6905,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4083 u78 78),Z459,Z459⟩,⟨Z1325,(R Z5016 u78 78),Z1325,Z1325⟩,⟨Z2071,Z6010,Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7050,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z761 16),Z4391,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1496 u125 125),Z5342,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2321 u61 61),Z6506,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,Z7181,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7592 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z4786 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1734,(R (R Z5548 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2612 u118 118),Z6813,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3973 u76 76) u78 78),Z7780,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z4939 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1934 54),(R (R Z5729 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u117 Z2863 117),Z6926,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z518 u43 43),Z4211,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1365 u28 28),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6102,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3242,Z7084,Z3242,Z3242⟩⟩,⟨⟨(R u1 Z814 1),Z4464,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5381,Z1568,Z1568⟩,⟨(R u126 Z2388 126),Z6602,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7240,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3737,(R Z7649 u28 28),Z163⟩,⟨Z1025,(R Z4816 u76 76),Z1025,Z1025⟩,⟨(R Z1764 u100 100),(R Z5590 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2646,Z6851,Z2646,Z2646⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4008 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u84 Z1219 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1974 u118 118),(R (R Z5786 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2955 121),Z6977,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,Z4259,Z625,Z625⟩,⟨Z1388,Z5246,Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6214,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3303 126),Z7121,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z881,(R (R Z4579 u56 56) u120 120),Z881,Z881⟩,⟨Z1594,(R (R Z5428 u56 56) u120 120),Z1594,Z1594⟩,⟨Z2435,Z6710,Z2435,Z2435⟩,⟨Z3505,Z7270,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7285,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z4628,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1601,Z5437,Z1601,Z1601⟩,⟨Z2441,Z6719,Z2441,Z2441⟩⟩,⟨⟨Z194,Z3756,Z7668,Z194⟩,⟨(R u117 Z1053 117),(R Z4825 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1788,Z5601,Z1788,Z1788⟩,⟨Z2655,Z6861,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),(R Z4019 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z4968 u78 78),Z1235,Z1235⟩,⟨(R u7 Z1984 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4274,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6286,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7360 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4700 u56 56) u120 120),Z917,Z917⟩,⟨Z1654,(R (R Z5485 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2507,Z6745,Z2507,Z2507⟩⟩,⟨⟨Z289,Z3830,(R Z7735 u28 28),Z289⟩,⟨Z1103,(R Z4862 u76 76),Z1103,Z1103⟩,⟨Z1834,Z5637,Z1834,Z1834⟩,⟨(R (R Z2689 u20 20) u56 56),Z6892,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4056 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R Z4990 u78 78),Z1296,Z1296⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z7025,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4327,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5322,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6422,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7537,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R (R Z4744 u76 76) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1700 65),Z5515,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2572 54),(R Z6769 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R Z7760 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z4903 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1905 117),(R Z5687 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6911,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z486,(R Z4100 u78 78),Z486,Z486⟩,⟨Z1337,(R Z5030 u78 78),Z1337,Z1337⟩,⟨(R (R Z2081 u100 100) u120 120),Z6034,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z7057,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4412 u56 56) u120 120),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u126 Z1533 126),(R (R Z5349 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,(R Z6534 u28 28),Z2336,Z2336⟩,⟨Z3424,Z7210,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,Z7598,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4793 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1744,Z5565,Z1744,Z1744⟩,⟨Z2629,(R Z6829 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z332 71),(R Z3984 u76 76),Z7796,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z4946 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1946 u46 46),Z5741,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2869,Z6957,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z547 16),Z4223,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1373,(R (R Z5205 u56 56) u120 120),Z1373,Z1373⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z3255,Z7096,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1581,Z5402,Z1581,Z1581⟩,⟨Z2411,Z6630,Z2411,Z2411⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7320,(R u1 Z13 1)⟩,⟨Z899,Z4647,Z899,Z899⟩,⟨Z1605,(R Z5448 u100 100),Z1605,Z1605⟩,⟨Z2451,Z6729,Z2451,Z2451⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R Z7689 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4830 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u107 Z1802 107),Z5610,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2659,Z6867,Z2659,Z2659⟩⟩,⟨⟨Z387,(R Z4024 u76 76),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z4973 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1992 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6998 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4284,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1427,(R (R Z5295 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3325,(R Z7135 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,Z7377,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R Z4723 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1658 u80 80),(R (R Z5496 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2535 121),Z6750,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3840,(R Z7740 u28 28),Z296⟩,⟨Z1110,(R Z4867 u76 76),Z1110,Z1110⟩,⟨Z1871,(R (R Z5644 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u84 Z2701 84),Z6896,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4067 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5007 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7039,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4343,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1478,Z5330,Z1478,Z1478⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨Z3376,Z7164,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z4749 u76 76) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1706,Z5520,Z1706,Z1706⟩,⟨(R Z2584 u58 58),Z6794,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3886,Z7769,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4927 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1919,Z1919⟩,⟨Z2843,Z6918,Z2843,Z2843⟩⟩,⟨⟨(R Z490 u76 76),(R Z4115 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R Z5036 u78 78),Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z6058,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),Z7061,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z775 16),(R Z4422 u100 100),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u126 Z1544 126),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),(R Z6550 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,Z7612,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4798 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1757,Z5576,Z1757,Z1757⟩,⟨Z2635,(R Z6841 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z3992 u76 76),Z7810,(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1203 u20 20),(R Z4951 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1955,Z5761,Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4231,Z599,Z599⟩,⟨Z1377,(R (R Z5219 u56 56) u120 120),Z1377,Z1377⟩,⟨(R (R Z2161 u46 46) u58 58),Z6162,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3260 u125 125),Z7104,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z853 65),Z4532,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1585,(R (R Z5416 u56 56) u120 120),Z1585,Z1585⟩,⟨Z2425,Z6650,Z2425,Z2425⟩,⟨Z3489,Z7257,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z4667,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,Z5458,Z1633,Z1633⟩,⟨(R u108 Z2481 108),Z6735,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3795,Z7698,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4837 u76 76),Z1077,Z1077⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨Z2663,Z6881,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z4979 u78 78) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7002,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R (R Z4303 u56 56) u120 120),Z705,Z705⟩,⟨(R u84 Z1435 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2228 107),Z6378,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,Z7140,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R (R Z4735 u76 76) u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1672 1),(R (R Z5506 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6756,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R Z7746 u28 28),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R Z4883 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1894 u53 53),Z5652,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),Z6901,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z453,(R Z4079 u78 78),Z453,Z453⟩,⟨Z1319,(R Z5013 u78 78),Z1319,Z1319⟩,⟨(R Z2054 u56 56),Z5998,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7045,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4368,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1487,Z5339,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6486,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7176,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7589 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1724,(R Z5531 u100 100),Z1724,Z1724⟩,⟨(R Z2607 u118 118),(R Z6808 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z3947,Z7775,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4936 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1928,Z1928⟩,⟨(R Z2850 u56 56),Z6923,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z499,Z4195,Z499,Z499⟩,⟨Z1361,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1361,Z1361⟩,⟨(R u121 Z2115 121),Z6090,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7066,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4457 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1557,Z5377,Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z6570,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7227,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7636,Z141⟩,⟨(R u84 Z1021 84),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1761 u100 100),(R (R Z5585 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2643,(R Z6847 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4002 u76 76) u100 100),Z7830,(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z4959 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,(R (R Z5776 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6972 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z618,(R (R Z4244 u56 56) u120 120),Z618,Z618⟩,⟨Z1384,Z5234,Z1384,Z1384⟩,⟨Z2171,(R Z6194 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3293 126),Z7111,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z864,Z4562,Z864,Z864⟩,⟨Z1590,Z5424,Z1590,Z1590⟩,⟨Z2430,Z6682,Z2430,Z2430⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7347,(R u65 Z21 65)⟩,⟨Z908,Z4688,Z908,Z908⟩,⟨Z1641,Z5468,Z1641,Z1641⟩,⟨Z2488,Z6740,Z2488,Z2488⟩⟩,⟨⟨Z269,Z3822,Z7713,Z269⟩,⟨(R u54 Z1083 54),(R (R Z4848 u76 76) u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1825,Z5631,Z1825,Z1825⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),(R Z4044 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z4984 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),(R (R Z5861 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4315,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨(R u107 Z2234 107),Z6398,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7520,(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1692 65),Z5510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6761,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3864,(R Z7751 u28 28),(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),(R Z4892 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1899,(R Z5670 u100 100),Z1899,Z1899⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6906,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4084 u78 78),Z460,Z460⟩,⟨Z1326,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1326,Z1326⟩,⟨(R (R Z2077 u100 100) u120 120),Z6018,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3116 108),Z7051,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u16 Z764 16),Z4392,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R Z1497 u125 125),Z5344,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2323,Z6514,Z2323,Z2323⟩,⟨Z3390,Z7182,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7594 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),(R (R Z4787 u76 76) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1735,Z5549,Z1735,Z1735⟩,⟨Z2613,Z6818,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3974 u76 76) u78 78),Z7785,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z4940 u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1936 54),Z5732,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u117 Z2864 117),Z6927,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z519 u43 43),Z4212,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1368,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6114,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3245,(R Z7085 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z817 1),Z4467,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1574,Z5391,Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z6610,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,Z7241,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3739,(R Z7650 u28 28),(R Z164 u20 20)⟩,⟨Z1028,(R Z4819 u76 76),Z1028,Z1028⟩,⟨Z1765,(R Z5591 u100 100),Z1765,Z1765⟩,⟨Z2647,Z6854,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z344 7),(R Z4010 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R Z4964 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1975 u118 118),(R (R Z5787 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),Z6980,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,Z4260,Z641,Z641⟩,⟨Z1389,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1389,Z1389⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨(R u126 Z3306 126),Z7122,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z882,Z4584,Z882,Z882⟩,⟨Z1595,Z5429,Z1595,Z1595⟩,⟨Z2437,Z6713,Z2437,Z2437⟩,⟨Z3506,Z7272,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7290,(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R (R Z4639 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1602,Z5438,Z1602,Z1602⟩,⟨Z2443,Z6720,Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,Z7671,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4826 u76 76) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1789 u43 43),(R (R Z5605 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,Z6862,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),(R Z4020 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z4969 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6994 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z650 u78 78),Z4275,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1421,(R (R Z5274 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6350,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3321,(R Z7131 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7368,(R u65 Z27 65)⟩,⟨Z932,Z4702,Z932,Z932⟩,⟨(R Z1655 u80 80),Z5487,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),Z6746,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3833,(R Z7736 u28 28),Z292⟩,⟨Z1105,(R Z4863 u76 76),Z1105,Z1105⟩,⟨Z1837,(R (R Z5640 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2690 u20 20),Z6893,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4058 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4995 u78 78) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5958,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3055 121),Z7029,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4331,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1473 u61 61),(R (R Z5324 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6430,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7546,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R (R Z4745 u76 76) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1701 65),Z5516,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2573 54),Z6772,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7761 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4921 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1909 117),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6912,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R (R Z4110 u56 56) u78 78) u120 120),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1338,(R Z5031 u78 78),Z1338,Z1338⟩,⟨(R (R Z2082 u100 100) u120 120),Z6046,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),(R Z7058 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z772 16),Z4416,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u126 Z1535 126),Z5350,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z6538 u28 28),Z2339,Z2339⟩,⟨Z3425,Z7212,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3692,Z7603,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1014 84),(R Z4794 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1746,Z5566,Z1746,Z1746⟩,⟨Z2632,Z6832,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),(R Z3985 u76 76),Z7798,(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z4947 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,(R (R Z5744 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2876 u120 120),Z6958,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z548,Z4224,Z548,Z548⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6142,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z7097 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z847 65),Z4515,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1582,(R (R Z5405 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3470,(R Z7252 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),Z4654,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1606,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1606,Z1606⟩,⟨Z2454,Z6731,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R Z7690 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4832 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z1805 107),(R (R Z5614 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2660,Z6872,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z657,Z4286,Z657,Z657⟩,⟨(R u84 Z1429 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6366,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3326,(R Z7136 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7378,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R Z4724 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6751,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z7741 u28 28),(R Z297 u78 78)⟩,⟨Z1114,(R Z4878 u76 76),Z1114,Z1114⟩,⟨Z1873,Z5646,Z1873,Z1873⟩,⟨(R u84 Z2707 84),Z6898,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z436,(R Z4068 u78 78),Z436,Z436⟩,⟨Z1315,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7040,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4347,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨Z2308,Z6450,Z2308,Z2308⟩,⟨Z3378,Z7165,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z7578 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z4750 u76 76) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1712,(R Z5525 u100 100),Z1712,Z1712⟩,⟨Z2589,Z6795,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z320 71),(R Z3895 u76 76),Z7771,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4929 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,(R Z5696 u100 100),Z1924,Z1924⟩,⟨(R (R Z2847 u53 53) u56 56),Z6919,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4116 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1355,(R Z5037 u78 78),Z1355,Z1355⟩,⟨(R u57 Z2093 57),(R Z6062 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7062,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u16 Z776 16),Z4430,(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R Z1547 u78 78),(R (R Z5370 u56 56) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2346 u125 125),(R Z6558 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,Z7613,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1018 84),(R Z4799 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1758,(R (R Z5578 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2637,(R Z6843 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z337 7),(R Z3996 u76 76),Z7820,(R u7 Z337 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z4952 u78 78),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1957,Z5762,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4232,Z602,Z602⟩,⟨Z1378,Z5221,Z1378,Z1378⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6178,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3261 u125 125),Z7105,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4542 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1586,Z5418,Z1586,Z1586⟩,⟨(R Z2426 u43 43),Z6654,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,Z7258,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7336,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R (R Z4682 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1634,(R (R Z5461 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2482,Z6737,Z2482,Z2482⟩⟩,⟨⟨Z247,Z3799,Z7703,Z247⟩,⟨Z1079,(R (R Z4842 u76 76) u100 100),Z1079,Z1079⟩,⟨Z1821,Z5626,Z1821,Z1821⟩,⟨Z2664,Z6884,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z4980 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),(R (R Z5851 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7007,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4304 u56 56) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u84 Z1438 84),(R (R Z5311 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2230 107),Z6382,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z7143,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7494,Z35⟩,⟨(R u84 Z945 84),(R (R Z4736 u76 76) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1674 1),(R (R Z5507 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6757,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R Z7747 u28 28),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1895 u53 53),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),Z6903,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z456,(R Z4081 u78 78),Z456,Z456⟩,⟨Z1320,(R Z5014 u78 78),Z1320,Z1320⟩,⟨(R Z2055 u56 56),Z6002,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7046,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z754 u80 80),Z4379,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1490,(R Z5340 u100 100),Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6494 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,(R Z7178 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7590 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R Z4784 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1726,(R (R Z5539 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2608 u118 118),Z6810,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z3955,Z7776,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4937 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1930 54),(R (R Z5714 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2851 u53 53),Z6924,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z514,Z4196,Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5045 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7082,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4459 u56 56) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1560,(R (R Z5379 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6574,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z156,Z3733,Z7641,Z156⟩,⟨(R u84 Z1022 84),(R Z4812 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1762 u100 100),Z5586,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2644,Z6848,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z341 7),(R Z4006 u76 76),Z7846,(R u7 Z341 7)⟩,⟨Z1210,(R Z4960 u78 78),Z1210,Z1210⟩,⟨(R Z1971 u118 118),Z5777,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2952 121),Z6975,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨Z1385,(R (R Z5244 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2173 108),Z6202,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3294 126),Z7112,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z869,Z4567,Z869,Z869⟩,⟨Z1591,Z5425,Z1591,Z1591⟩,⟨(R u107 Z2433 107),Z6686,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7354 u28 28),(R u65 Z22 65)⟩,⟨Z909,Z4691,Z909,Z909⟩,⟨Z1643,(R (R Z5470 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u108 Z2491 108),Z6741,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z270,Z3823,Z7721,Z270⟩,⟨Z1088,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1088,Z1088⟩,⟨Z1828,Z5632,Z1828,Z1828⟩,⟨Z2669,Z6889,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z4985 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7017,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4316,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5319,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),Z6406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3353,Z7152,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7522 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R Z4740 u76 76) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1694 65),Z5511,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6762,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z310 7),Z3866,(R Z7752 u28 28),(R u7 Z310 7)⟩,⟨Z1129,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨(R u117 Z1900 117),(R Z5680 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6907 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z462,(R Z4091 u78 78),Z462,Z462⟩,⟨Z1328,(R Z5019 u78 78),Z1328,Z1328⟩,⟨(R Z2078 u100 100),Z6022,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3117 108),Z7054,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u16 Z768 16),Z4396,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R Z1498 u125 125),Z5345,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z6522,Z2325,Z2325⟩,⟨Z3413,Z7185,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7595 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z4788 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨Z2619,(R Z6819 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3975 u76 76) u78 78),Z7789,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z4941 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,(R (R Z5735 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2865 117),Z6947,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u107 Z535 107),Z4214,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1369,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6118,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3246,Z7088,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z823 1),Z4468,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1578,(R (R Z5394 u56 56) u120 120),Z1578,Z1578⟩,⟨(R Z2396 u78 78),Z6618,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3454,Z7243,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3750,Z7652,(R Z166 u20 20)⟩,⟨Z1044,(R Z4820 u76 76),Z1044,Z1044⟩,⟨Z1768,(R Z5592 u100 100),Z1768,Z1768⟩,⟨Z2649,Z6855,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z361 71),(R Z4011 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z4965 u78 78),Z1222,Z1222⟩,⟨(R Z1976 u118 118),Z5788,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2957 121),Z6985,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,Z4262,Z644,Z644⟩,⟨Z1390,(R Z5256 u100 100),Z1390,Z1390⟩,⟨Z2187,Z6226,Z2187,Z2187⟩,⟨(R Z3315 u120 120),Z7123,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z885 u20 20),Z4587,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1597,(R Z5431 u100 100),Z1597,Z1597⟩,⟨(R u107 Z2438 107),Z6714,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,Z7273,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39888 ok39888)
