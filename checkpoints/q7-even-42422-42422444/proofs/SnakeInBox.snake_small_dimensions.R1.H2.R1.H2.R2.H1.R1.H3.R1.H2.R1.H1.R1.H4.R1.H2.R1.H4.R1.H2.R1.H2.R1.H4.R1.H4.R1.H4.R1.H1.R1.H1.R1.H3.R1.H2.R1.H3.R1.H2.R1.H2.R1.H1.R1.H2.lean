import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40406 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539321) (lf 93467883945996) (lf 155653)) (node (lf 53328528777233) (lf 83570937364504) (lf 130855843250256) (lf 53328528777233)) (node (lf 1581121) (lf 8634031088580233429044) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130494775062216712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 94562832187399) (lf 7231889370199221420052) (lf 106507)) (node (lf 11208532105) (lf 1008906378532012060) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 981884782378696758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 1130512368456482842) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1053947875249963072) (lf 7305658335394219212826) (lf 1812111379)) (node (lf 3154468903) (lf 8456699932) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1053947874377547840) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 1130512370872401982) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 128649974824971) (lf 7305766427282834440228) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 8634058105779951190060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650887) (lf 1008922871609426004) (lf 16577650887) (lf 16577650887)) (node (lf 3408193) (lf 91268592222216) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 83572212072472) (lf 5682272796012252938260) (lf 1204363)) (node (lf 123708011454609) (lf 963853891194765336) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 1008905280631341108) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764498567338) (lf 1130494775330652172) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774698310208405636) (lf 94567329153068) (lf 8781532965983954173972) (lf 774698310208405636)) (node (lf 1450121) (lf 112155286896668) (lf 1450121) (lf 1450121)) (node (lf 58829979639883) (lf 918839882200711232) (lf 58829979639883) (lf 58829979639883)) (node (lf 25233924214) (lf 1130534359092019232) (lf 25233924214) (lf 25233924214))) (node (node (lf 46731190509587) (lf 128649974579207) (lf 7305793443383040573466) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 8043600165833586163756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 119855223881800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195163) (lf 1130534361642156102) (lf 3195163) (lf 3195163))) (node (node (lf 828746454143238280) (lf 963853888912588824) (lf 111061815083046) (lf 828746454143238280)) (node (lf 135802505322647) (lf 1053936879261270060) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 1008923971121053782) (lf 14832853205) (lf 14832853205)) (node (lf 3293515) (lf 107761266884616) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 83571944243224) (lf 7231817312605183361044) (lf 4630683653)) (node (lf 12013854883) (lf 83571340410904) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 8043645207327418089526) (lf 15235326147) (lf 15235326147)) (node (lf 16040943823) (lf 1103489670777962516) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 98962757812231) (lf 91269531746326) (lf 1695883)) (node (lf 1053936882281627786) (lf 1008922871206674460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 918839885556187200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 210015244697710) (lf 1130512369261789222) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 810731505810817156) (lf 116556286296075) (lf 7305703374689027883040) (lf 810731505810817156)) (node (lf 12953460909) (lf 864785694911365164) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 954875279644983372) (lf 5839151171) (lf 5839151171)) (node (lf 3309861) (lf 5903624711100845686792) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 8633850929201975492632) (lf 7453376415266868084784) (lf 18143888236565)) (node (lf 12416622745) (lf 7822284277342989189172) (lf 12416622745) (lf 12416622745)) (node (lf 123159933730974) (lf 119854821310554) (lf 123159933730974) (lf 123159933730974)) (node (lf 3539291) (lf 7453151215494289850380) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 116557561364508) (lf 6493992585651732906004) (lf 319495)) (node (lf 11611185285) (lf 98960878764060) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 918834386253217846) (lf 117111747289221) (lf 117111747289221)) (node (lf 679987) (lf 1130511268676403222) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 100064887078966) (lf 6051252716781923729434) (lf 3288604689)) (node (lf 95119232770189) (lf 1053962166686400540) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8265123235300205346880) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 1103486374122078256) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 123154631262304) (lf 111061412429856) (lf 118207768879251)) (node (lf 12282388627) (lf 918828890439909420) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 112158239932492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391797) (lf 84671522357256) (lf 3391797) (lf 3391797))) (node (node (lf 10805829783) (lf 819738701776470040) (lf 13557497930) (lf 10805829783)) (node (lf 8523358271) (lf 98964100153396) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214430625952) (lf 123153759010912) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3285391) (lf 6051252709085342334988) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 855785093665898508) (lf 286731)) (node (lf 87045020344130017658339344) (lf 918817893578801176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1441187619047604256) (lf 963869283015376948) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400238163494748198) (lf 1130507969201946632) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 981879286095626284) (lf 7453277320681902964756) (lf 1155211)) (node (lf 1450151) (lf 100064014286876) (lf 1450151) (lf 1450151)) (node (lf 117661570228358) (lf 1008906380142968886) (lf 117661570228358) (lf 117661570228358)) (node (lf 2023543) (lf 1130534358689366042) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 105562445381696) (lf 7010528444612839030810) (lf 10403094675)) (node (lf 7449468967) (lf 7527082324569524437036) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 1053954470104891464) (lf 1712335) (lf 1712335)) (node (lf 3293455) (lf 16845881406) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 9329115238) (lf 93469628776486) (lf 84122774184073)) (node (lf 30239992635415) (lf 1008900881376870444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1053958868151599188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 810731505138958360) (lf 828744804740546580) (lf 1597587)) (node (lf 1008911880453079184) (lf 1008889886126374936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 98964100382772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 876589) (lf 1130507969470382092) (lf 876589) (lf 876589))) (node (node (lf 918828891447050372) (lf 864790088797028363) (lf 114359142055956) (lf 918828891447050372)) (node (lf 3154485291) (lf 6711476252) (lf 3154485291) (lf 3154485291)) (node (lf 99740291233317385788735498) (lf 105559827742784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056427) (lf 138001058660388) (lf 2056427) (lf 2056427))) (node (node (lf 29139004465157) (lf 9060728904) (lf 108861986488346) (lf 29139004465157)) (node (lf 1369121227842879504) (lf 819749698234925100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 123153758814280) (lf 123709085573325) (lf 123709085573325)) (node (lf 3375389) (lf 1130534361910591562) (lf 3375389) (lf 3375389))) (node (node (lf 2080612379) (lf 1053925882802176024) (lf 96768432144426) (lf 2080612379)) (node (lf 9076653869361651925142) (lf 7527091336166825705524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 117655798054998) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 130851011411976) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 83571944439832) (lf 6051252713483388846100) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 94562832187420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 8633941017687197483062) (lf 14161633475) (lf 14161633475)) (node (lf 1958097) (lf 1130517865612050452) (lf 1958097) (lf 1958097))) (node (node (lf 1433759) (lf 98965107179572) (lf 96767089967126) (lf 1433759)) (node (lf 26941055131661) (lf 116556286296092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 954868680830386240) (lf 1679437) (lf 1679437)) (node (lf 1720444884563640382) (lf 16845684774) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087049461892) (lf 117654455762955) (lf 891813892027105312) (lf 954862087049461892)) (node (lf 1450129) (lf 1008900880974020652) (lf 1450129) (lf 1450129)) (node (lf 14698586323) (lf 963882478497087564) (lf 14698586323) (lf 14698586323)) (node (lf 3260711) (lf 7674512142180183867400) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 810731500642664472) (lf 882809992917844030) (lf 1279039888305635348)) (node (lf 4228210715) (lf 864790091213045812) (lf 4228210715) (lf 4228210715)) (node (lf 23623114832) (lf 119855223980122) (lf 23623114832) (lf 23623114832)) (node (lf 3490145) (lf 7305586270103599759372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 9328951324) (lf 90169885884436) (lf 1368199)) (node (lf 1368103) (lf 981883680853491740) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 918834387998048310) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007267) (lf 1130517865746268182) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 100064887291958) (lf 828750302701420570) (lf 10805715085)) (node (lf 103915728511117) (lf 123152148201500) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 981890280339488832) (lf 121510062301325) (lf 121510062301325)) (node (lf 3547567) (lf 1130517867491098672) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 123154362990688) (lf 7305658340891777351716) (lf 118208171532435)) (node (lf 169328347856932) (lf 8634031084182186917932) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510330671253) (lf 112158642733132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522869) (lf 7231844327605877866504) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 864774696171208728) (lf 7674728344649111994430) (lf 12819095707)) (node (lf 69823350956079) (lf 8043699249423435006004) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778806339) (lf 128651317035108) (lf 6778806339) (lf 6778806339)) (node (lf 3359091) (lf 7231844329804901122060) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 936849886958714892) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 8043735262827291246616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421857) (lf 8265123228703135580212) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459531) (lf 1130517864806744072) (lf 7181459531) (lf 7181459531))) (node (node (lf 1155085) (lf 94564845453323) (lf 882806691967041556) (lf 1155085)) (node (lf 12416589989) (lf 963875879145439260) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 100063612010550) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 1130500274231050272) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 116557292929096) (lf 96767358402586) (lf 12013723795)) (node (lf 12819243183) (lf 810742497637990444) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1053958868151468104) (lf 16040714443) (lf 16040714443)) (node (lf 3162391) (lf 1130517868833275972) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 128652189614186) (lf 891813892429758502) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 94564845912108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 190221619118106) (lf 116556689096788) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293511) (lf 891813890416492552) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 7453160227091591118868) (lf 872488965)) (node (lf 2617548835) (lf 1008889887871205400) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 98964503052340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 1130514566540247052) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 954862086109429812) (lf 7305604289999667413014) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 981896874993221660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 105561572573248) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056381) (lf 1130514568150859812) (lf 2056381) (lf 2056381))) (node (node (lf 83418980840616371656237074) (lf 112157031759883) (lf 828752502127362080) (lf 83418980840616371656237074)) (node (lf 11879702701) (lf 7822284272944942678060) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 8053899336) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522845) (lf 16846274670) (lf 3522845) (lf 3522845))) (node (node (lf 6107160603) (lf 6715389545532692463640) (lf 104465013653546) (lf 6107160603)) (node (lf 106115288719541) (lf 8264961099116549947444) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101288607) (lf 117656200724566) (lf 15101288607) (lf 15101288607)) (node (lf 3539285) (lf 6051198665889813790732) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 98959536390155) (lf 7010483405318030360596) (lf 13221601413)) (node (lf 55528894341157) (lf 1008900880973791260) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734143692867) (lf 954863182198407222) (lf 46734143692867) (lf 46734143692867)) (node (lf 2105553) (lf 1130488178931875862) (lf 2105553) (lf 2105553))) (node (node (lf 1187857) (lf 98964502642699) (lf 7305793441184017317910) (lf 1187857)) (node (lf 26941055082509) (lf 117654455762972) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 954868682575216704) (lf 5167996941) (lf 5167996941)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 117657073287254) (lf 7305766425083811184672) (lf 47832447000599)) (node (lf 434227) (lf 94566053642284) (lf 434227) (lf 434227)) (node (lf 14430134467) (lf 981896877409255500) (lf 14430134467) (lf 14430134467)) (node (lf 3195179) (lf 7231799291609604079624) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 8264952076524132401176) (lf 909834889216999492) (lf 1302559)) (node (lf 172626681348122) (lf 864790092957876276) (lf 172626681348122) (lf 172626681348122)) (node (lf 193520556703776) (lf 123152148234336) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 8053293067) (lf 7010510426915794632724) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1053941275965161500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 954863184614424630) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 1130491477735243802) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 954868683447631936) (lf 7674566195271317061658) (lf 11879456905)) (node (lf 846773498580123788) (lf 6845923356) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 1008911878103760960) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3227913) (lf 138001461477438) (lf 3227913) (lf 3227913))) (node (node (lf 7895918115861830975622) (lf 9060532324) (lf 93469494558756) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 963864884968865836) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 963886876543598676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522871) (lf 87970057289736) (lf 3522871) (lf 3522871))) (node (node (lf 1564831) (lf 8043645190834743672856) (lf 111063425695806) (lf 1564831)) (node (lf 106115691372719) (lf 8633995059783214399540) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 8456700006) (lf 15772442787) (lf 15772442787)) (node (lf 3506547) (lf 87970325725196) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 112159246352395) (lf 7305793435686459179020) (lf 1597573)) (node (lf 123708011454623) (lf 954846691940007960) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 981883683269722164) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962059) (lf 1130485979237498892) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 94566053412871) (lf 7305766418486741418004) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 105559961894940) (lf 1515685) (lf 1515685)) (node (lf 1477224663142137864) (lf 100064014680118) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7986798679) (lf 1130514567882424352) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 6711476231) (lf 936849887898239002) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 117654589980744) (lf 1712209) (lf 1712209)) (node (lf 3293463) (lf 1130514570432561222) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349897) (lf 810731499300290584) (lf 107763280150566) (lf 101715631349897)) (node (lf 101717107859607) (lf 1053936877919060012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569883) (lf 981902373356781654) (lf 14698569883) (lf 14698569883)) (node (lf 3457353) (lf 7231979435594699227144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 981868290979348504) (lf 6272586620770541846548) (lf 1409392645)) (node (lf 11476967587) (lf 1053925882802782232) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 864791188845625398) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291535) (lf 1130494775867523092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 981883680853491723) (lf 87970996813846) (lf 1433745)) (node (lf 129204361715875) (lf 112158239719452) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 8265060184905422045248) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007261) (lf 1130500274633703462) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190661) (lf 116554944118795) (lf 91270202834976) (lf 99516071190661)) (node (lf 12953460909) (lf 864785693166534700) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 8456699976) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 828739306377019400) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 7822194189957278826520) (lf 12349472816) (lf 981871590588432522)) (node (lf 106115288719513) (lf 819754096281436212) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698602655) (lf 1008926170010091610) (lf 14698602655) (lf 14698602655)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 105557411463175) (lf 7674566191972782178324) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 94566053412892) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 100063611781174) (lf 55531042054213) (lf 55531042054213)) (node (lf 974931) (lf 1130496975025029142) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 100064618414134) (lf 108861718052886) (lf 5435957261)) (node (lf 97318390292645) (lf 117656200593436) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 963875880219361344) (lf 114912724082885) (lf 114912724082885)) (node (lf 3252619) (lf 1130517867088445482) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 119856096542810) (lf 107762877497376) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 8265060173910305767468) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1008918475173527628) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244337) (lf 5903651732698609958920) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 810731503863889944) (lf 936857586492899398) (lf 2080595991)) (node (lf 105565801316524) (lf 981883680853655604) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101206689) (lf 123153356210272) (lf 15101206689) (lf 15101206689)) (node (lf 3424615) (lf 7305604284502109274124) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9731907717) (lf 810742494416699403) (lf 8781397857995132813332) (lf 9731907717)) (node (lf 12282355879) (lf 100060390408220) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 8634040096878999814198) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 1130500273828397082) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 105559827677195) (lf 828752501724708890) (lf 14027202705)) (node (lf 3288719403) (lf 128649974824988) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 105561572802624) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 2007224) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 9060679780) (lf 96768029491236) (lf 1253401)) (node (lf 101716973625493) (lf 963864886713696300) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540295949585891350) (lf 8634058127770183745620) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3506491) (lf 7453223270889304653832) (lf 3506491) (lf 3506491))) (node (node (lf 53328528793629) (lf 864774699795087384) (lf 114362363281476) (lf 53328528793629)) (node (lf 105565935550622) (lf 8043735278220454035508) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 1130485978969063432) (lf 6778560549) (lf 6778560549)) (node (lf 3424633) (lf 7305658327697637818380) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 828759097855049740) (lf 286725)) (node (lf 53330676293661) (lf 83571340017688) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 954862085102796852) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 1130496974085505032) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 221195) (lf 94567060275244) (lf 93468420816916) (lf 221195)) (node (lf 1368229) (lf 100062269456412) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 981884782781349942) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224480056518695862450) (lf 1130514567479771162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 105561169854471) (lf 91269800181786) (lf 1812127763)) (node (lf 4228243499) (lf 6715425585324827770924) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 105561572966464) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 1130514569895690302) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685140) (lf 128652189450342) (lf 104464611000356) (lf 1261025489527685140)) (node (lf 9002857884217955877012) (lf 981879284820557868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 8634085149367948017748) (lf 14430036119) (lf 14430036119)) (node (lf 3440961) (lf 6494019600652427411464) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 774702707851493400) (lf 5903633724897170210836) (lf 1335435)) (node (lf 864779649745617040) (lf 8634058094784834912280) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197695649) (lf 1008905281033994292) (lf 141300197695649) (lf 141300197695649)) (node (lf 1126029114627145898) (lf 1130496974353940492) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 918813498284261508) (lf 819754097288069172) (lf 108861583835156) (lf 918813498284261508)) (node (lf 1515657) (lf 116553870278684) (lf 1515657) (lf 1515657)) (node (lf 99739700883462732043010058) (lf 954868679756546112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 25233924214) (lf 1130494776941264932) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004497941) (lf 128651921014856) (lf 107762474844186) (lf 29139004497941)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 123152013983816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244315) (lf 1130517869235929162) (lf 3244315) (lf 3244315))) (node (node (lf 828750302635278472) (lf 981868287690506264) (lf 114360350015526) (lf 828750302635278472)) (node (lf 135801968320663) (lf 94566456688684) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 1008923972329013334) (lf 14832853197) (lf 14832853197)) (node (lf 3178833) (lf 108860778528776) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 83571944390680) (lf 7305604288900155785236) (lf 4630814725)) (node (lf 15235080355) (lf 810742494416699420) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 16040943791) (lf 1130512368053829652) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302663) (lf 98962757812235) (lf 828755799991205910) (lf 1302663)) (node (lf 1053937981793255562) (lf 116554944118812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456714) (lf 7896161332227578953792) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1720444884563640382) (lf 1130514568285077542) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954846693886673028) (lf 116557561659476) (lf 96767761055776) (lf 954846693886673028)) (node (lf 11879686289) (lf 918828887084433452) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 8043744298613848326220) (lf 6107586627) (lf 6107586627)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 774702706844860440) (lf 108863462883376) (lf 18143888236557)) (node (lf 12953526425) (lf 7896071253637961613364) (lf 12953526425) (lf 12953526425)) (node (lf 123159665295518) (lf 119855223963738) (lf 123159665295518) (lf 123159665295518)) (node (lf 3318163) (lf 81373255860236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 119856096296988) (lf 828752501322055700) (lf 581639)) (node (lf 12148056197) (lf 918833285130780700) (lf 12148056197) (lf 12148056197)) (node (lf 116561924366530) (lf 918834386387435574) (lf 116561924366530) (lf 116561924366530)) (node (lf 1666396739890462770) (lf 1103490770423824406) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 100064618807350) (lf 6125039693076896153626) (lf 5436088337)) (node (lf 103915460059277) (lf 119854821228572) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 981890278594658368) (lf 121509793849485) (lf 121509793849485)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 123154362843232) (lf 114359947362336) (lf 100615985504407)) (node (lf 819754100241744018) (lf 8043735273822407524396) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531270608053633044) (lf 112158642585676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3424565) (lf 6051252706886319079432) (lf 3424565) (lf 3424565))) (node (node (lf 12819112095) (lf 8633895965198249279512) (lf 13960151120) (lf 12819112095)) (node (lf 35738356211759) (lf 98964502806580) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 8053899364) (lf 1859683) (lf 1859683)) (node (lf 3309935) (lf 6272613637970259607564) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 882806691430170636) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8633995044390051610648) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 963869283149594676) (lf 175926222913568) (lf 175926222913568)) (node (lf 1925227) (lf 1130511267736879112) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 94564711235591) (lf 96766955749396) (lf 1269899)) (node (lf 12416508041) (lf 105557948629020) (lf 12416508041) (lf 12416508041)) (node (lf 963883583311200390) (lf 1008906380545622070) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523817079) (lf 1130493677161185312) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 105562176995392) (lf 7305676349792728727578) (lf 12013707411)) (node (lf 7449600047) (lf 7822230229749414133804) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 112158239719496) (lf 16040730831) (lf 16040730831)) (node (lf 3326223) (lf 1130534361105285182) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462613) (lf 8456552459) (lf 7305703377987562766374) (lf 101715094462613)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 116556286427220) (lf 1794139) (lf 1794139)) (node (lf 3162439) (lf 7453277314084833198088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 819738704125280280) (lf 7010438369321756573716) (lf 1597603)) (node (lf 8265006124671624741008) (lf 1008889886260592664) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545760) (lf 98964503035956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 827469) (lf 1130511268005314572) (lf 827469) (lf 827469))) (node (node (lf 253969) (lf 864790093830291508) (lf 130851816718356) (lf 253969)) (node (lf 7181017131) (lf 128649974579228) (lf 7181017131) (lf 7181017131)) (node (lf 113813212455107) (lf 105559961960512) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056411) (lf 1130507971080994852) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 9329164360) (lf 111061009776666) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 819749698637578284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 128649974808648) (lf 14027448525) (lf 14027448525)) (node (lf 3391773) (lf 16443375696) (lf 3391773) (lf 3391773))) (node (node (lf 1946378259) (lf 83570937004056) (lf 882806693443436586) (lf 1946378259)) (node (lf 9076626847213796245654) (lf 7822239241346715402292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927827197329612) (lf 117656200708182) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3391829) (lf 5534689831825006821388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 94567060045852) (lf 6272613642368306118676) (lf 13221568645)) (node (lf 1351717) (lf 918828887084204060) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 864791192066850870) (lf 15235375299) (lf 15235375299)) (node (lf 1958065) (lf 16442884116) (lf 1958065) (lf 1958065))) (node (node (lf 1695903) (lf 98964099989515) (lf 936849887629803542) (lf 1695903)) (node (lf 3288703019) (lf 116556688949276) (lf 3288703019) (lf 3288703019)) (node (lf 44535388921925) (lf 954868680964603968) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105569) (lf 1130534359494672422) (lf 2105569) (lf 2105569))) (node (node (lf 954862087250813060) (lf 117657073123414) (lf 936849888300892192) (lf 954862087250813060)) (node (lf 12953460881) (lf 94564711465004) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 963882478899740748) (lf 14295916739) (lf 14295916739)) (node (lf 3309863) (lf 81372987424776) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 7527082313574408159256) (lf 936853188446388286) (lf 1279039888305635340)) (node (lf 172627486720042) (lf 864790091347263540) (lf 172627486720042) (lf 172627486720042)) (node (lf 23623114784) (lf 1053962167626055770) (lf 23623114784) (lf 23623114784)) (node (lf 3514795) (lf 82472767504396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 6845333515) (lf 6272640663966070390804) (lf 1630343)) (node (lf 30239724199971) (lf 1008905279020367900) (lf 30239724199971) (lf 30239724199971)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 16442900502) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 105557948628999) (lf 7010483408616565243930) (lf 11879456909)) (node (lf 103915460010125) (lf 1053965465221333020) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1008911876358930496) (lf 121509793800333) (lf 121509793800333)) (node (lf 3383707) (lf 16443113520) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 123153356161035) (lf 828755800930730020) (lf 118209782145171)) (node (lf 169328347856916) (lf 954857687056285740) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364932) (lf 963886875201421396) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3359031) (lf 7305631303900850290696) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 7527136356769936703512) (lf 107764890763326) (lf 1302683)) (node (lf 8523341879) (lf 8265060178308352278580) (lf 8523341879) (lf 8523341879)) (node (lf 7181492323) (lf 8456700004) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 7305631306099873546252) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 12349177868) (lf 1138821)) (node (lf 87046201075363972785569808) (lf 954846690597830680) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691389105) (lf 981883681524891700) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459499) (lf 16442785800) (lf 7181459499) (lf 7181459499))) (node (node (lf 42334217805837) (lf 94567328956460) (lf 891813891221798932) (lf 42334217805837)) (node (lf 11879620745) (lf 981890277923356700) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 100064014663734) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800679) (lf 138001058627616) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 117656804573256) (lf 855785094605422618) (lf 14161207443)) (node (lf 16040468655) (lf 8633886968994110799916) (lf 16040468655) (lf 16040468655)) (node (lf 1695943) (lf 116556286296136) (lf 1695943) (lf 1695943)) (node (lf 3211543) (lf 16443277380) (lf 3211543) (lf 3211543))) (node (node (lf 88520954912905) (lf 9060728952) (lf 936849888703545382) (lf 88520954912905)) (node (lf 101717107957911) (lf 1053936877919043628) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 1053958869091172436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 936849886690279432) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 82473304375316) (lf 1409359877)) (node (lf 2885984291) (lf 1053925882802765848) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1053941276905127988) (lf 1597507) (lf 1597507)) (node (lf 69826438324327) (lf 1130517865075179532) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 954862082686615563) (lf 84672461881366) (lf 1187979)) (node (lf 96218878664867) (lf 1008918473160097820) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314784459) (lf 7822338327135587500096) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105589) (lf 16443015204) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190675) (lf 112158239719435) (lf 7305649331493499338784) (lf 99516071190675)) (node (lf 12953460911) (lf 7896071249239915102252) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 8456552520) (lf 14027432081) (lf 14027432081)) (node (lf 3178785) (lf 5460866824533992112136) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 7084324427007554584600) (lf 882806693846089776) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 819754094939258932) (lf 12416639157) (lf 12416639157)) (node (lf 15101255887) (lf 1053959968602800214) (lf 15101255887) (lf 15101255887)) (node (lf 3359063) (lf 6124985642184786214924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 98965375057948) (lf 7231844334202947633172) (lf 11074183301)) (node (lf 55528894275589) (lf 94564711235612) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530236715075) (lf 1008906378532159542) (lf 55530236715075) (lf 55530236715075)) (node (lf 2105521) (lf 1130491477466808342) (lf 2105521) (lf 2105521))) (node (node (lf 1140957193) (lf 98965375664180) (lf 7674728322658879438870) (lf 1140957193)) (node (lf 3288703013) (lf 117654589980700) (lf 3288703013) (lf 3288703013)) (node (lf 44535388872717) (lf 8043744292016778559552) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 119853613269003) (lf 104464342564896) (lf 47832447049751)) (node (lf 3557187603) (lf 94566456295468) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1008918473428697164) (lf 14430134419) (lf 14430134419)) (node (lf 3244331) (lf 7305586267904576503816) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 810731502521712664) (lf 936856486981271620) (lf 2214846491)) (node (lf 12953559221) (lf 918833285130944564) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 1053965465221365856) (lf 15101305041) (lf 15101305041)) (node (lf 3457381) (lf 828747003226963980) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 9329115164) (lf 7231871355800711905300) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 98964099989532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 954863185017077814) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023635) (lf 1130493676758532122) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 963875882702389312) (lf 87971265249306) (lf 14026940553)) (node (lf 846771849111306380) (lf 128649974808604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 105559962189888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260681) (lf 138001998348358) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 6845923339) (lf 828759099465662500) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 963864885103083564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 963886876946251860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3359035) (lf 6125057697579801018376) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 864774698050256920) (lf 114361960628286) (lf 1318945)) (node (lf 106115691372703) (lf 918833288083767348) (lf 106115691372703) (lf 106115691372703)) (node (lf 128658095751330) (lf 128651317149802) (lf 128658095751330) (lf 128658095751330)) (node (lf 3252619) (lf 828752500785184780) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 123154362793995) (lf 108861046964236) (lf 1204359)) (node (lf 106113677861009) (lf 954846692342661144) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744801) (lf 1008905279289163828) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411765419) (lf 1130488178260787212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95117487743109) (lf 94567060668460) (lf 104463537258516) (lf 95117487743109)) (node (lf 1351817) (lf 1053947873035026460) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1053942376416755766) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 1130517866417356832) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 9060515912) (lf 12349292570) (lf 1220629)) (node (lf 12819226791) (lf 819749695013699628) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 117655797940296) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326231) (lf 1130517868967493702) (lf 3326231) (lf 3326231))) (node (node (lf 6789122479188201341064) (lf 864774695634042904) (lf 7453376409769309945894) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 94566053888044) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698504347) (lf 981902374564741206) (lf 14698504347) (lf 14698504347)) (node (lf 3490121) (lf 7305766411889671651336) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 6493947549655459119124) (lf 2483134469)) (node (lf 12013838499) (lf 83570937610264) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7527136373262611120182) (lf 13356277955) (lf 13356277955)) (node (lf 69826438291503) (lf 1103475377126588436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 981883684142137396) (lf 6493992586751244533782) (lf 1695889)) (node (lf 783720904639398026) (lf 112158642372636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129207314768067) (lf 918839883811356736) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007229) (lf 138001058676774) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235077) (lf 116557293076564) (lf 828755800662294560) (lf 117108257235077)) (node (lf 11879686289) (lf 864785693300752428) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 954875277900152908) (lf 5839167571) (lf 5839167571)) (node (lf 3293473) (lf 7453115184498247565320) (lf 3293473) (lf 3293473))) (node (node (lf 119857371897994) (lf 8043555118842196099096) (lf 104465416306736) (lf 119857371897994)) (node (lf 12416639129) (lf 819754096684089396) (lf 12416639129) (lf 12416639129)) (node (lf 123159933796558) (lf 1008926171352268890) (lf 123159933796558) (lf 123159933796558)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 105562444922908) (lf 87970862596116) (lf 1105927)) (node (lf 12148056227) (lf 94566456066076) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715013) (lf 100064014434358) (lf 55530236715013) (lf 55530236715013)) (node (lf 974899) (lf 1130500273559961622) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 954863185621057590) (lf 111060741341206) (lf 2214731785)) (node (lf 103915728511147) (lf 1008926169741606940) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301387) (lf 8634040102376557953088) (lf 121510062301387) (lf 121510062301387)) (node (lf 3260675) (lf 16845717546) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 119855223881735) (lf 7453376406470775062560) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 918828888695078956) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1053954470105088076) (lf 1744981) (lf 1744981)) (node (lf 3260721) (lf 6493947543058389352456) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 810731504266543128) (lf 13289062470) (lf 4228112411)) (node (lf 1564735) (lf 1008905279020531764) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 123153758863456) (lf 17248821409) (lf 17248821409)) (node (lf 3457383) (lf 7453178237092054122508) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10268778629) (lf 810742500255236140) (lf 6494019607249497178132) (lf 10268778629)) (node (lf 819750800901554310) (lf 918834384642424860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 963870384271835190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056371) (lf 138001058578458) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252833928) (lf 105562445217856) (lf 7305649328194964455450) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 8053899292) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 105561170165824) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 2056376) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 8053882891) (lf 891813892295540772) (lf 18143619768341)) (node (lf 103915996881045) (lf 8265123224305089069100) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 981901275053113428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522875) (lf 90169080578056) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293663) (lf 918817891968155672) (lf 130855037943876) (lf 53330676293663)) (node (lf 105565935485086) (lf 8265096207105371308084) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603336999258325028) (lf 1130488177992351752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7305703363693911605260) (lf 548869)) (node (lf 53330676293657) (lf 7822338305145354944536) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 954862085505450036) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 1130500272620437512) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 352267) (lf 918828891312324652) (lf 7010555462912068419604) (lf 352267)) (node (lf 12416589991) (lf 1053942375476805660) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 1008906378800791606) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007253) (lf 1130517866014703642) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 105562176946240) (lf 6494019610548032061466) (lf 5570224147)) (node (lf 7449468971) (lf 7084360466799689891884) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1008918473160097864) (lf 14027448523) (lf 14027448523)) (node (lf 3244303) (lf 1103496270666399806) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527668744) (lf 9060679782) (lf 108862657576996) (lf 1261025489527668744)) (node (lf 9002857885867424645268) (lf 981879285223211052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 1008922872817385556) (lf 16577650839) (lf 16577650839)) (node (lf 3506497) (lf 828755799051681800) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 774702708119928856) (lf 6124994653782087483412) (lf 1597579)) (node (lf 1008894837821472912) (lf 981868289704280088) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 98962892423220) (lf 141300197630113) (lf 141300197630113)) (node (lf 876645) (lf 1130500272888872972) (lf 876645) (lf 876645))) (node (node (lf 7527046280383705464964) (lf 819754097556504628) (lf 111060607123476) (lf 7527046280383705464964)) (node (lf 828759099600830600) (lf 119852807815196) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 963875879145504832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 1130496975964553252) (lf 25233924214) (lf 25233924214))) (node (node (lf 46731190542357) (lf 9060679752) (lf 7453376403172240179226) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 819749696892747820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 1053965465221333064) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3277083) (lf 16443326538) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635262088) (lf 83569594826776) (lf 130853024677926) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 117654590095446) (lf 15101305045) (lf 15101305045)) (node (lf 3211601) (lf 111059801817096) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 83570936971275) (lf 7674539170375017906196) (lf 9463472261)) (node (lf 12013887651) (lf 819749693805658140) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 864791190724673590) (lf 14161600707) (lf 14161600707)) (node (lf 131407344681134) (lf 1103492969312894996) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433735) (lf 98965375451188) (lf 828759098526138390) (lf 1433735)) (node (lf 1417261) (lf 116555078336540) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 8043735284817523802176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 210015244697662) (lf 1130517866820010022) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 954862087250813074) (lf 1008923973335646294) (lf 855785095008075808) (lf 954862087250813074)) (node (lf 12953460881) (lf 954857684640268332) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 963882477154910284) (lf 6107586579) (lf 6107586579)) (node (lf 3211559) (lf 7231790284410349322248) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 774702707247513624) (lf 111062486171696) (lf 15944730714125)) (node (lf 864792845495992472) (lf 8043645206227906461748) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119861130412190) (lf 1053962166686498906) (lf 119861130412190) (lf 119861130412190)) (node (lf 3408225) (lf 8781316788803793485836) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 9060515868) (lf 7010501419716539875348) (lf 1122439)) (node (lf 99517413499013) (lf 954862082686615580) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 8633995060882726027318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023669) (lf 1130512368188047382) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 100063611633675) (lf 6272613645666841002010) (lf 5436219409)) (node (lf 103915728511141) (lf 119855223881756) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 981890278728876096) (lf 121510062301381) (lf 121510062301381)) (node (lf 3449251) (lf 1130512369932877872) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 123152148201483) (lf 130852622024736) (lf 118209782161559)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 186922681532436) (lf 1053954471044661324) (lf 186922681532436) (lf 186922681532436)) (node (lf 3473717) (lf 828750301493461000) (lf 3473717) (lf 3473717))) (node (node (lf 1319071) (lf 819738703118647320) (lf 15973417070) (lf 1319071)) (node (lf 35738356211743) (lf 7822338320538517733428) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 8456552548) (lf 6913040483) (lf 6913040483)) (node (lf 3342703) (lf 828750301761896460) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 891813890684928012) (lf 548899)) (node (lf 87046201075363972919820312) (lf 918817894920978456) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691421881) (lf 963869284357554228) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960523) (lf 1130512367248523272) (lf 7449960523) (lf 7449960523))) (node (node (lf 1400971) (lf 94564711235595) (lf 8781442893991406600212) (lf 1400971)) (node (lf 1515687) (lf 918839882200645660) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 100062404050998) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 1130494776672829472) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 105562445430848) (lf 93468823470106) (lf 14161191059)) (node (lf 11879702699) (lf 8043591158634331406380) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 112158642372680) (lf 13893198023) (lf 13893198023)) (node (lf 3195157) (lf 1103490773510832196) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 128650914381835) (lf 96768163708966) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 1008900882584829996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 190221619183690) (lf 116556689080404) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211591) (lf 96766150443016) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 819738704393715736) (lf 7231799298206673846292) (lf 7158066364012550996100)) (node (lf 1008911880453030032) (lf 8634085116382599184408) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595480224) (lf 1053941275965571124) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 827437) (lf 1103490769752735756) (lf 827437) (lf 827437))) (node (node (lf 385055) (lf 98965106786356) (lf 6272586621870053474326) (lf 385055)) (node (lf 7181033515) (lf 8053653532) (lf 7181033515) (lf 7181033515)) (node (lf 129206509478091) (lf 1053947873035092032) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105595) (lf 1130511269615927332) (lf 2105595) (lf 2105595))) (node (node (lf 83417800140907063963435012) (lf 112156897542151) (lf 114359544709146) (lf 83417800140907063963435012)) (node (lf 1369129474381430800) (lf 864785691287486508) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206735) (lf 8053882952) (lf 15101206735) (lf 15101206735)) (node (lf 3440925) (lf 1130534362313244752) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 83571339657240) (lf 909828291207708714) (lf 50029725442067)) (node (lf 9076653869361651826838) (lf 7896026217641687826484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101288663) (lf 1053959967663243350) (lf 15101288663) (lf 15101288663)) (node (lf 3424597) (lf 5682263784414951669772) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 94567328481308) (lf 6493974571253223391252) (lf 10000375941)) (node (lf 29140078338083) (lf 954857684640038940) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 864791192469504054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248936145) (lf 16845537300) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695919) (lf 98965375615028) (lf 12349259798) (lf 1695919)) (node (lf 24741897609229) (lf 981902372551442460) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8634031095177303195712) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105537) (lf 1130500274902138922) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 117657073139798) (lf 12349341728) (lf 1237015)) (node (lf 1466419) (lf 94564845682732) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 981896875664425036) (lf 14295916691) (lf 14295916691)) (node (lf 3326247) (lf 5682272789415183171592) (lf 3326247) (lf 3326247))) (node (node (lf 1279038238836817932) (lf 7822230218754297856024) (lf 12752191550) (lf 1279038238836817932)) (node (lf 172627486720026) (lf 8633941016587685855284) (lf 172627486720026) (lf 172627486720026)) (node (lf 193520556703776) (lf 1053962168028708954) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539297) (lf 5903651734897633214476) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 128652189450268) (lf 6494001592850987663380) (lf 1122313)) (node (lf 56628540203047) (lf 98962757812252) (lf 56628540203047) (lf 56628540203047)) (node (lf 116561924366468) (lf 954863183272247350) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007219) (lf 16845553686) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 105562176553024) (lf 7231844337501482516506) (lf 14026940557)) (node (lf 846773498580123812) (lf 123153356161052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 8634085138372831739968) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3178761) (lf 16845766704) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 123154631426144) (lf 7010528450110397169700) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 954857687458938924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653364884) (lf 963886875335639124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3408183) (lf 7453205256490795139080) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 7822284261949826400280) (lf 7674737351848366751806) (lf 12819095703)) (node (lf 8523341871) (lf 918833286741590068) (lf 8523341871) (lf 8523341871)) (node (lf 6913024035) (lf 128650914381926) (lf 6913024035) (lf 6913024035)) (node (lf 3424627) (lf 7453205258689818394636) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 7305766414088694906892) (lf 1204357)) (node (lf 106113677910169) (lf 954846690732048408) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389089) (lf 981883681659109428) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181262891) (lf 16845438984) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 1053936879865249836) (lf 936849887495585812) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 1008911876090232860) (lf 1450149) (lf 1450149)) (node (lf 1477224663142154308) (lf 1053942375477198902) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8523800663) (lf 1130507970812559392) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 119855827861576) (lf 891813891624452122) (lf 12013756563)) (node (lf 11745452199) (lf 810742498980167724) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 116556688949320) (lf 16040714439) (lf 16040714439)) (node (lf 3227927) (lf 16845930564) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349909) (lf 9329164408) (lf 12349390886) (lf 101715631349909)) (node (lf 105015777091751) (lf 94566053871660) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853195) (lf 1053958869493825620) (lf 14832853195) (lf 14832853195)) (node (lf 3408201) (lf 12349145096) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 8781325800401094754324) (lf 2483101701)) (node (lf 2886000675) (lf 83570937593880) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1053941277307781172) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 16442818572) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 954862086377865268) (lf 828750302432985110) (lf 1187975)) (node (lf 129204361732267) (lf 112156897542172) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 7896125303430559924288) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105565) (lf 1130534359360454692) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235091) (lf 1008922873824018516) (lf 90170691190816) (lf 117108257235091)) (node (lf 1450159) (lf 8043645201829859950636) (lf 1450159) (lf 1450159)) (node (lf 15101206673) (lf 128650914381896) (lf 15101206673) (lf 15101206673)) (node (lf 3211553) (lf 5682227753418909384712) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 774702703623634968) (lf 891813893100847152) (lf 120407194820755)) (node (lf 101717107974297) (lf 819754095073476660) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255839) (lf 1053959969005453398) (lf 15101255839) (lf 15101255839)) (node (lf 3424599) (lf 6272559594774731063308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 100064618266652) (lf 7305631310497920057364) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 94564845453340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 100062269603894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712305) (lf 1130493676490096662) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 107762206408726) (lf 2214731789)) (node (lf 3288702989) (lf 1053959967663112220) (lf 3288702989) (lf 3288702989)) (node (lf 5436448781) (lf 8265105220901695832128) (lf 5436448781) (lf 5436448781)) (node (lf 3195139) (lf 1130512369530224682) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1053962168901124186) (lf 7305793446681575456800) (lf 84022336846697872777953286)) (node (lf 450611) (lf 7822338316140471222316) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 8634085144969901506636) (lf 14698569923) (lf 14698569923)) (node (lf 3178801) (lf 7674521149379438624776) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 810731502655930392) (lf 13154844740) (lf 2214846487)) (node (lf 12953559213) (lf 954862082686779444) (lf 12953559213) (lf 12953559213)) (node (lf 15101304993) (lf 123153356193888) (lf 15101304993) (lf 15101304993)) (node (lf 3359079) (lf 7010456379322219577356) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 9060728860) (lf 7453232284685629177876) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 98964502642716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 8265105215404137693238) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 981890277923356679) (lf 6272631660065350516762) (lf 11879587985)) (node (lf 846773498580074636) (lf 8053882908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1053947873035321408) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293449) (lf 138002266783818) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900678) (lf 9328967780) (lf 7010555471708161441828) (lf 7896026205551489900678)) (node (lf 103916265447589) (lf 8634040091381441675308) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 3391803) (lf 828752500516749320) (lf 3391803) (lf 3391803))) (node (node (lf 18144022470681) (lf 8633941001194523066392) (lf 130854635290686) (lf 18144022470681)) (node (lf 864796144030826654) (lf 918833288486420532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806341) (lf 1130480481410842632) (lf 6778806341) (lf 6778806341)) (node (lf 3375481) (lf 7010501415318493364236) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 9060679691) (lf 111060070252556) (lf 1335431)) (node (lf 123705863905425) (lf 963853889986805784) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171377) (lf 1008905279423381556) (lf 106115557171377) (lf 106115557171377)) (node (lf 1126030764498763978) (lf 1130491476795719692) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 112711552868493) (lf 94566053412875) (lf 7453367392674450538516) (lf 112711552868493)) (node (lf 12416589961) (lf 105561169854492) (lf 12416589961) (lf 12416589961)) (node (lf 50032947060803) (lf 1053942376819408950) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986667575) (lf 16442982432) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 6711476235) (lf 1071957876719599642) (lf 15944596496403)) (node (lf 16040452263) (lf 7527091331768779194412) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 117656200593480) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408153) (lf 16443293766) (lf 3408153) (lf 3408153))) (node (node (lf 720660063086346376) (lf 83567715778584) (lf 108862791794726) (lf 720660063086346376)) (node (lf 105015642742935) (lf 94566456541228) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 981902374967394390) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162443) (lf 7674701293364533772296) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 83571944226840) (lf 828747003763834900) (lf 4630618117)) (node (lf 15235063971) (lf 1053925883742339096) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 7822284278442500816950) (lf 13624713411) (lf 13624713411)) (node (lf 13503516619794991923246) (lf 134702523645972) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1008905281637974068) (lf 7305649325995941199894) (lf 1302667)) (node (lf 8633859947400709554314) (lf 963886874261880860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456770) (lf 8633995066380284166208) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1810621) (lf 1130507971215212582) (lf 1810621) (lf 1810621))) (node (node (lf 117110136316053) (lf 116555078336523) (lf 93469226123296) (lf 117110136316053)) (node (lf 1450157) (lf 8633941012189639344172) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 8634031101774372962380) (lf 6107603027) (lf 6107603027)) (node (lf 3195173) (lf 76974940848136) (lf 3195173) (lf 3195173))) (node (node (lf 119857170497674) (lf 8264916047727113371672) (lf 7305793455477668479024) (lf 119857170497674)) (node (lf 12953526453) (lf 864790089333997620) (lf 12953526453) (lf 12953526453)) (node (lf 1008926177661403294) (lf 1008926171754922074) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 9060286492) (lf 8781370836397368541204) (lf 73735)) (node (lf 99517413499043) (lf 819754091852234780) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 811091) (lf 138001058545686) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 981884783653765174) (lf 114359276273686) (lf 3288473609)) (node (lf 97318390292621) (lf 119853479051292) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 963875881427320896) (lf 114912724082829) (lf 114912724082829)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 119856096591962) (lf 7674737335355692335136) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8633995055385167888428) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647172) (lf 112158239916108) (lf 186922681647172) (lf 186922681647172)) (node (lf 3309873) (lf 828747002958528520) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 7084369463003828371480) (lf 1071965575314260038) (lf 4228112407)) (node (lf 4362592311) (lf 98962757976116) (lf 4362592311) (lf 4362592311)) (node (lf 123709890896033) (lf 1053965466160939104) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162479) (lf 7674539165976971395084) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10268844169) (lf 819749699509993516) (lf 828755799856988180) (lf 10268844169)) (node (lf 11879637157) (lf 963870381587218460) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 981884781036519478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 1130507970409906202) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 105559961894923) (lf 90170288537626) (lf 1204243)) (node (lf 4228259887) (lf 128650914381852) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 105561572819008) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 138004682702958) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 9329115236) (lf 936849888569327652) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 981879283478380588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 981901275455766612) (lf 14430134471) (lf 14430134471)) (node (lf 3350935) (lf 8781388844198808289288) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 954846689523990552) (lf 114362497499206) (lf 35736342732825)) (node (lf 864796144030826654) (lf 954862083760619572) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365639) (lf 1130491476527284232) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473785) (lf 6494019602851450667020) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 96766418878476) (lf 286727)) (node (lf 53330676293649) (lf 8265060162915189489688) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 8265105214304626065460) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 138001058430984) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 614411) (lf 954857688331354156) (lf 7231916391796985692180) (lf 614411)) (node (lf 11879637129) (lf 100063611633692) (lf 11879637129) (lf 11879637129)) (node (lf 117661100425350) (lf 8634085132875273601078) (lf 117661100425350) (lf 117661100425350)) (node (lf 2007221) (lf 16845586458) (lf 2007221) (lf 2007221))) (node (node (lf 10134659219) (lf 105561169854475) (lf 828755800259641370) (lf 10134659219)) (node (lf 4228243495) (lf 810742495758942252) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 112156897542216) (lf 14027448519) (lf 14027448519)) (node (lf 3260687) (lf 1130517868430622782) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 8053899275) (lf 114360215797796) (lf 88520954929301)) (node (lf 1499191) (lf 1008900881242652716) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1008922873220038740) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522881) (lf 93467615510536) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 810731504870522904) (lf 6272568606372032331796) (lf 1335443)) (node (lf 1008911880453079192) (lf 981868290106933272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 1053941275965554740) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 876621) (lf 138001058463756) (lf 876621) (lf 876621))) (node (node (lf 918828891648401546) (lf 864790093561856052) (lf 8781559987581718446100) (lf 918828891648401546)) (node (lf 1400875) (lf 123151745351708) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1008911876090298432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3080313) (lf 1130500274499485732) (lf 3080313) (lf 3080313))) (node (node (lf 46732801155093) (lf 9329115208) (lf 7674737332057157451802) (lf 46732801155093)) (node (lf 1369129474381430828) (lf 8633895976193365557292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396644407632502259728) (lf 123153356161096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293467) (lf 16845979722) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 83569729044504) (lf 828759099868315690) (lf 1269787)) (node (lf 9076653869361651925158) (lf 819754093060210740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 1053959967663226966) (lf 15101305037) (lf 15101305037)) (node (lf 3342673) (lf 114358336749576) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 83572212826136) (lf 84672327663636) (lf 10000343173)) (node (lf 15235113123) (lf 864785690750451740) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 864791190858891318) (lf 15235342531) (lf 15235342531)) (node (lf 2105583) (lf 1130514567077117972) (lf 2105583) (lf 2105583))) (node (node (lf 1695879) (lf 98962892029963) (lf 7305703369191469744150) (lf 1695879)) (node (lf 26941055131685) (lf 1053958868151468060) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 8265096213702441074752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 210015244632126) (lf 16443031590) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7822230218758660702340) (lf 117654455762951) (lf 882806692772347936) (lf 7822230218758660702340)) (node (lf 1581233) (lf 963864884029227052) (lf 1581233) (lf 1581233)) (node (lf 14430150867) (lf 963882477289128012) (lf 14430150867) (lf 14430150867)) (node (lf 3227943) (lf 7305577260705321746440) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 114361021104176) (lf 18143888187405)) (node (lf 4228276267) (lf 8265006135112823734324) (lf 4228276267) (lf 4228276267)) (node (lf 1843297) (lf 119854821326938) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 5682272791614206427148) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 6711115787) (lf 7305649324896429572116) (lf 1237127)) (node (lf 810742502000967812) (lf 963869282075574300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112163408068740) (lf 918834387595395126) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056437) (lf 1130514567211335702) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 100064887242806) (lf 6493974574551758274586) (lf 9731940489)) (node (lf 97318390243469) (lf 123152013983772) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 981890279936835648) (lf 114912724033677) (lf 114912724033677)) (node (lf 3514795) (lf 1130514568956166192) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 1053965467167572064) (lf 6494001601647080685604) (lf 100615985488019)) (node (lf 29140480991253) (lf 954857685714108460) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1053954471447314508) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506485) (lf 7010483398720960593928) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 819738703521300504) (lf 7305793463174249873470) (lf 10671579287)) (node (lf 69823350956087) (lf 7896125296833490157620) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 128650914381924) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 7010483400919983849484) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 909828289194442764) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 918817895323631640) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 963869284760207412) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960491) (lf 1130514566271811592) (lf 7449960491) (lf 7449960491))) (node (node (lf 1663115) (lf 94567328940076) (lf 855785094202769428) (lf 1663115)) (node (lf 1368201) (lf 954868679756480540) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 1053942375477182518) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 1130496975696117792) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 112159246352456) (lf 7305703371390492999706) (lf 10403111059)) (node (lf 11879702695) (lf 8264952087519248678956) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 116554944118856) (lf 1695947) (lf 1695947)) (node (lf 3227925) (lf 1130512371275055172) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349911) (lf 128651921178730) (lf 882806693175001126) (lf 101715631349911)) (node (lf 11437512784544503578646) (lf 1008900882987483180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 190221619183642) (lf 116556286443604) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227975) (lf 882806691161735176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 83571943997464) (lf 7305586274501646270484) (lf 1089541)) (node (lf 1335331) (lf 1008889887468552216) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 98964100399156) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 630829) (lf 1130512367516958732) (lf 630829) (lf 630829))) (node (node (lf 647199) (lf 918833285130780683) (lf 828747003898052630) (lf 647199)) (node (lf 7181000739) (lf 8456306716) (lf 7181000739) (lf 7181000739)) (node (lf 120410282221763) (lf 105561169920064) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413))) (node (node (lf 83418980732527781374738436) (lf 112159514984524) (lf 130852219371546) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 7527136367765052981292) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 8456536136) (lf 15101206733) (lf 15101206733)) (node (lf 3490077) (lf 16443621486) (lf 3490077) (lf 3490077))) (node (node (lf 6107144219) (lf 6641602569237720039448) (lf 12349423658) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 8043600170231632674868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101288655) (lf 117655798071382) (lf 15101288655) (lf 15101288655)) (node (lf 3490133) (lf 5903624713299868942348) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 98965106622492) (lf 828750302298767380) (lf 11074117765)) (node (lf 55528894275619) (lf 981879282806915100) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 918834384642572342) (lf 1613893) (lf 1613893)) (node (lf 16040730801) (lf 1130534358286712852) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574581133446) (lf 98965107228724) (lf 104463671476246) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 1008923970718318620) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 954868682172563520) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248821441) (lf 138001058709546) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830836387863) (lf 117656804851798) (lf 1071957877122252832) (lf 47830836387863)) (node (lf 3691421747) (lf 1053936877918814252) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 981896877006602316) (lf 14698602707) (lf 14698602707)) (node (lf 3162411) (lf 828744803935240200) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 8043591147639215128600) (lf 891820490707484740) (lf 1279039888305586188)) (node (lf 172627486654490) (lf 864790092555223092) (lf 172627486654490) (lf 172627486654490)) (node (lf 193520556703776) (lf 119855224127578) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375461) (lf 6051225687487578062860) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40133852274697) (lf 9060679708) (lf 828753600833699860) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 98962892029980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8634031089679745056822) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 1130534358420930582) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 954868679756480519) (lf 7305631313796454940698) (lf 10805715081)) (node (lf 792728653582860428) (lf 123153758814236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 1008911877701107776) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211529) (lf 1130534360165761072) (lf 3211529) (lf 3211529))) (node (node (lf 6715326495144419672198) (lf 123154363039840) (lf 7305676355290286866468) (lf 6715326495144419672198)) (node (lf 169328347742228) (lf 8043744281021662281772) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098995421161226388) (lf 8634040113371674230868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3424567) (lf 7674566185375712411656) (lf 3424567) (lf 3424567))) (node (node (lf 1302679) (lf 7896071238244798824472) (lf 108864402407486) (lf 1302679)) (node (lf 8523341855) (lf 918833286875807796) (lf 8523341855) (lf 8523341855)) (node (lf 15772442819) (lf 128651317035110) (lf 15772442819) (lf 15772442819)) (node (lf 3473779) (lf 7674566187574735667212) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335429) (lf 100064618266635) (lf 104463000387596) (lf 1335429)) (node (lf 123705863954585) (lf 8634031073187070640152) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744825) (lf 981883682867068980) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076604459) (lf 1130534357481406472) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 1053936880133685292) (lf 12349243412) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 105559827677212) (lf 12416491657) (lf 12416491657)) (node (lf 1477220814650114056) (lf 100063612026934) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8523800631) (lf 1130512368859136032) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 123154362794056) (lf 909828290133966874) (lf 14161240211)) (node (lf 12819226795) (lf 810742499382820908) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 117654455763016) (lf 1958095) (lf 1958095)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 774702701744455704) (lf 104464745218086) (lf 101715094446217)) (node (lf 105015777091735) (lf 94566456524844) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853147) (lf 116556689244244) (lf 14832853147) (lf 14832853147)) (node (lf 3424585) (lf 1071957875511640072) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 981868290710913048) (lf 6051225691885624573972) (lf 4630585349)) (node (lf 3422871587) (lf 83571340247064) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 98964503199796) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324303) (lf 1130534357749841932) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 963869282075574283) (lf 7305631311597431685142) (lf 1302673)) (node (lf 129204227498147) (lf 1053954470104891420) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 8043699256020504772672) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105533) (lf 1130496976098770982) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283283) (lf 116554944118791) (lf 7305658338692754096160) (lf 117110136283283)) (node (lf 12953460911) (lf 8265006130714777223212) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 128651317035080) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244321) (lf 5903588682303826657288) (lf 3244321) (lf 3244321))) (node (node (lf 86871821664394) (lf 7527046284777389129752) (lf 936849889374634032) (lf 86871821664394)) (node (lf 12953526455) (lf 8633895980591412068404) (lf 12953526455) (lf 12953526455)) (node (lf 14698602703) (lf 117656200872022) (lf 14698602703) (lf 14698602703)) (node (lf 3490135) (lf 6493920523659648335884) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 100064886702108) (lf 7453205263087864905748) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1053936877918584860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 1053942375476953142) (lf 55530505183301) (lf 55530505183301)) (node (lf 140753461969072) (lf 1130494776001740822) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 3288473613) (lf 864791193341919286) (lf 7674737329858134196246) (lf 3288473613)) (node (lf 3020201997) (lf 117655797940252) (lf 3020201997) (lf 3020201997)) (node (lf 5167947789) (lf 963875880085143616) (lf 5167947789) (lf 5167947789)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 84023517438318590189256710) (lf 119854821228555) (lf 7674728328156437577760) (lf 84023517438318590189256710)) (node (lf 417827) (lf 8043699245025388494892) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 1008918474770874444) (lf 14698569875) (lf 14698569875)) (node (lf 3211569) (lf 82472499068936) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 8633886957998994522136) (lf 1071964475802632260) (lf 4228128799)) (node (lf 12685058221) (lf 963869282075738164) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 123153758847072) (lf 17248821457) (lf 17248821457)) (node (lf 3408231) (lf 7231817308207136849932) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143287027277830) (lf 9329164316) (lf 91269397528596) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 864791188308672540) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 963870382527004726) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056419) (lf 1130496975293464602) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 981890281211904064) (lf 6493992588950267789338) (lf 14027071633)) (node (lf 1433647) (lf 8456536092) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 105561170149440) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 138002669437008) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 128652189450340) (lf 7305703376888051138596) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 963864886311043116) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540295949585891398) (lf 981901273710936148) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3440955) (lf 7305649318299359805448) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749213) (lf 864774699392434200) (lf 108864805060676) (lf 35736342749213)) (node (lf 105565935550638) (lf 7896161325630509187124) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806309) (lf 1130484879457419272) (lf 6778806309) (lf 6778806309)) (node (lf 3408249) (lf 90169349013516) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 83571943637016) (lf 114358605185036) (lf 1597575)) (node (lf 123708011454617) (lf 8634040080386325397528) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 8634085131775761973300) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126030764498763946) (lf 1130493675819008012) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 112711552835717) (lf 94567329103916) (lf 107762072190996) (lf 112711552835717)) (node (lf 1515697) (lf 105561572507676) (lf 1515697) (lf 1515697)) (node (lf 58829979623499) (lf 100064014827574) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577650871) (lf 16845635616) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 9060532296) (lf 104463939911706) (lf 29139004465171)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 119854821228616) (lf 53331750363153) (lf 53331750363153)) (node (lf 3490073) (lf 16845946950) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635278484) (lf 918817891967795224) (lf 8781541983078813581350) (lf 828750302635278484)) (node (lf 135802505322663) (lf 1053936878858616876) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 1008923970986836054) (lf 15101305051) (lf 15101305051)) (node (lf 3195211) (lf 104462731952136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 83572212662296) (lf 7010456383720266088468) (lf 2483200005)) (node (lf 11476983971) (lf 1053925884144992280) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 7896071254737473241142) (lf 14161584323) (lf 14161584323)) (node (lf 13503584176538181550126) (lf 1130507970007253012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 1008905281906409524) (lf 90170020102166) (lf 1433739)) (node (lf 1053937981860438154) (lf 981901273039798300) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043708269824413548682) (lf 918839885153534016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058959936684220) (lf 1130511269750145062) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117110136283269) (lf 116557293224020) (lf 828759099197227040) (lf 117110136283269)) (node (lf 106114751766673) (lf 864785694508711980) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 954875279242330188) (lf 6107619411) (lf 6107619411)) (node (lf 3227941) (lf 5682263782215928414216) (lf 3227941) (lf 3227941))) (node (node (lf 981871590588432522) (lf 774702705502683160) (lf 107763951239216) (lf 981871590588432522)) (node (lf 106115288703129) (lf 7527136372163099492404) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159933796510) (lf 1053962166686482522) (lf 123159933796510) (lf 123159933796510)) (node (lf 3490139) (lf 7305577262904345001996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 116557292929052) (lf 6272631656766815633428) (lf 188423)) (node (lf 12148121765) (lf 864790088797028380) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 8265060179407863906358) (lf 117111747289283) (lf 117111747289283)) (node (lf 811059) (lf 1130507970141470742) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 100062269456395) (lf 130851950936086) (lf 5435957257)) (node (lf 103915460059301) (lf 119853613269020) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 963875881829974080) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293443) (lf 138001058758704) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 123154362826848) (lf 108862389141536) (lf 100615582834835)) (node (lf 12282388643) (lf 918828890037256236) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647124) (lf 112158642569292) (lf 186922681647124) (lf 186922681647124)) (node (lf 3375413) (lf 7305604282303086018568) (lf 3375413) (lf 3375413))) (node (node (lf 10805829787) (lf 7527091320773662916632) (lf 936859785516154954) (lf 10805829787)) (node (lf 4362592287) (lf 1053941275965325364) (lf 4362592287) (lf 4362592287)) (node (lf 141302345375905) (lf 1053965466563592288) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244399) (lf 84671790792716) (lf 3244399) (lf 3244399)))) (node (node (node (lf 684626317392527492) (lf 864785690750451719) (lf 7010528441314304147476) (lf 684626317392527492)) (node (lf 12416508069) (lf 981884780365135900) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 8634058111277509328950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 1130511268944838682) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1053947873035026443) (lf 6272640667264605274138) (lf 1543675923)) (node (lf 7449485359) (lf 128651317035036) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1053947873974894656) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 1130511271360757822) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 9329164388) (lf 12349374500) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 981879283612598316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 1008922871475208276) (lf 14430134423) (lf 14430134423)) (node (lf 3375425) (lf 6494001586253917896712) (lf 3375425) (lf 3375425))) (node (node (lf 53328528777241) (lf 83569595187224) (lf 130855172161606) (lf 53328528777241)) (node (lf 105015575691422) (lf 954862083894837300) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780423) (lf 1130493675550572552) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506553) (lf 828755799320117260) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p40406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d0c1fc82e70d621ab41ff83fb076e10c2390c8050e414d0e1fc934106224d0c9a2c1f107f54d0e1fc930f26831ac4354933b85e20bd4046831726790cfe1fc86b10d5202cc05b80b907f60cfc99d82f1267f0bd499ec23905854cee1fc80b701720fec19f8eef08024b9405d80b3058a1ac435686ab0d52027407680e901ce130c7968ea10862385c79492fd072a01740438ecb05f64bba99cc8030f154cde4028702a66b078c188841907f50fe61fc8efca6671ccc10552e38d621ab4971532f81624bc439952e78cf619bc033806907564b9a1fcd3031dba4cbc9938ea107f23bbc20983f7070e0e5c1ca8e6f1d96017c11a830105220a741378eb51c2e1d0c01a80db02fe1b4c3768070a64f078c20a83fa87f34c0c76e83f9058e3ad41648e37009e022417c86ab1d424bf414b8e17014202dc97281bb070e0e5c1ca8e891cde3b2c0818235264d4cc60f492dca65f0fe49818edd017202fc1888eef058e0b2475a8e37265b013c05046dd8dba05e40c0817f1c9e39bc995c10702dd1b7607092fd04121ce436e875b06594ca6030826f0e861b4c37680dd25fa4c9c0bf800100e14c9e030817f02aa4c9613787170fc21d22991c15500e24c86388931f90061bb298ec7350e1b2014386531b868e10c2989d2ef26254c667509317882a3bf21fcd30307f23b72987c4131df94c1e35886ad0d560ffc1db922108614c0e35492ed811a4c1a1fcc3f908024c3c0f893030d56021498b80b9017e033417b831b06223b2c777806125d94c5e042840100ce0ffc1c38397073a3b2c0308235060209bc3a187470da61b643aa870526323bbc98b8324a6334c0c1a284191d424c6406784f70a1202c40718f2ca6333a84044808b1c6e3a240e1884ca62f034403386b10d5a3bbc21880d701ba38dc70b8045031a01fa98ac4dd09850fe61fc930f83e24c0c3558e6f261e0fec06683170b8a3b742ba930da61a4b7e07e810325bd4c3e737805f03e24c0c3558401261e02e405f80cd05ee0c4418b8eef1dba0214976d2ed25de3a84989d2211e594c3e0f8930ea623023c91e530f87fe0edc77e530d80be0fdc1fd838705ee0c6c0ae8ecb0e3208d4137930b8dc21d2a984c74b01621b8438443f987f20fda97ac6ab25e94c1e18b82bea6074bf475093031d1207647378efd260b0e5c20a83f6a6070744980c6ab25ff022c0dd52fd83a21aac0e981d51d1239bc04592f4a5f708d413752f987f239ba97bc6ab03754bd608781bea5e70c94058875525e3200c38052ef8d561aa407283250eaa1b4c38080b109f213ec97452ed8d560384192875b0dba1ce42e085c7041e4bb40dd8e88a5db07040e18e4f1c6e4bae02680a0a5d33c842868f28a5cf030c06283fea5cb02dc05c83fea5c702e407892e188620fea96fce8925bb1aac96dc08b037d48463459210a51f144c24243f9872e3bf21fbc3f901920fda3b8c6a9063e191406583fa8dd31ba43b84243a51e1dca120c24104861a0a96cc55f25af1ebc35286e78dce1ffa96ad29d25a74aec40452d183fe172a967c3cd0cc2163a966c4d50b994b2e0b283aaa5931a3435052c7835e0722962c7af06a21b9c3b3836aa5871a2c3625281a5021dca960c36b257f1fdc3b0c8070ec14af63fb86a4a55f1a1c95746e58ff21b943c18404a5771bac3fa86a4a5731b4c3d18522a56f03dc11452b58a76157a959c69908f215da958c5190cad4abe1ac837ea55b07c41fd80cd0b854aae08d836aa5531b9c3e485caa54f19841b552a58d161a92951c23b00594a86375877ea53f14f42c7529d8d2e1b1294dc205080d4a66375877f080d4a5e203838f0efe1dae405876aa52b1eac40387c4a527080c20352918a7e163a3b1c763080e1b943c1528f90161d7a946c34f06d54a2e2d186bea51305441c747ed8fda198a943c5330cad4a1639687ad8ff61eb238fc6e70e3d4a0e3d487b990161ee2940c80b0fe949fe29a85e0a4fb1b943b7838ea4f71ea43d9c80b0f6549e639692778ff61d8a93ac34b066e033a939c027005217ca938c317057549be2d184b309d949b6350926b8b9249a63fc87fb0f8d499e34b83e70719499629d855ca4c700540148464a4bf1ad435e85a524bd498635a86bd0b4e497e113822503c610a292ec37302160502914c44324511436047850d0886131a92dc687077a0f4c1be5259830e495e0838140a4ab0ca4929c74324a3200c3aa524f816e02ec2e0524d87aa1afa925c0bb01960892924c06b0909491e03280ef032601fa922c7e10e2d490e0f285c0a4830304063802c847708ec11e8682a47f01ac2868484890701ac2868482a47b143c263523b81de07840c68222a473145c0674559821a156291bc5a709e148d607781e1031a0892919c1872463041c0a1522f8b4e13d2116c0b5018608a2113c22d016e089a916c0c9045148ae40187a2a453023c28684bea44f1ab435785e08bbf177c2ee86bea44b175c2e986bea437023c21e921aa447141c2dfc06b087612122ddc5bf019616ea910c1e50bb2487e28485c0a43b0194079807ea437136428284bea433141c2415217847e0aea3e8c8070fa1485633c866b2427169c35f52118d461b0c3fa920f901620220dcc68f0d49045e08b81b8a41b1a44352520b8a961534016520986aa0f741e55207847e0c5413d52058a7e1632901c4790929) (q (ReplayFast.packedGroup 6 0x282157ceed274e0b2c15793a7010a19dc9c681ed25ea0cfc77682ff0d5a228473a8235270a1d1436b87510562185c7418a55a62a195a450c6ad0cae4e9c45082af0cee4e3419f8eed262a1ac415382ed05fe1aac354829b14aa185c6e281af15f129567618e0f270a037492a48a1855e4e9c0f692f5067e1ab435586a916fe2e6430b8657262a3a0c0d78a54855f4e9c0428677271a07b497a833f1dda0bfc35686ab0d524d049b693ad275e0b2406b8b7f17324e2c52a82af019a195c0d788a11cea39c45c481f926094ebe0428e211c3638749c280e103a64c22450c6ab0d5222845bf8b9914aa185c29781af09863a0a9d6c6ab0d5213dc27e85031dfa3c6c04784c30a5e17029c5c2ff0d564e2c5bf53ab83a6070c058809727531c0440186f6a74f4e9c33b8edb27331aa40468317057e4e649a053a783da019c35886ad0d524e9c0468317057e0b0c1fd83ff2682005c1cb80e700fe063421853a78cee4e3419f8eed05fe1ac475b936b01e60a6c1768ea5046209c43a186d30eaa4e8c71193a581ae0b4419453a38112011405053a180621b8403a82710dda0034369878b08f94c5628293149dfb14042818f188dc71e4c05886e30e151b863a1874b0da61b8437687911df94e7e28480cea73b1b649cdc70501614e6604481ed0d520c5c15f83ff05c20e5c152539781621c0438286d30db21bb43c78efd9dfa01d29cac7f30f1d4e4e18b8ecea71707b497a83fb07fe10041c3832d0eaa1b4c3808743016209cc9c553918e961f0c3c8538f8eba0ca29c6c06100c63b029c5c1b11ce94e2628785c4a70f08bc1615385846a09c29c1c50926e6018435593151dce17149bb857527033b949bfc601087212029bece9124423ba298ac0890d561aa498a537b8d621ab433d866f075610c41fb5379804e0b0a9bbc6ab26eb160c2e253738d561aa4280850326e33b9c2868ee4a5eb022c97a4677863619dc0e883fb07fe0edc35686b108624db6355922126d71ab432b4677867e4db433b934126060c6c034936b03c64c9c1fd83ff073a3b7c71384010d560b2400384f71142033c11085c091431aa445088970c66224a9b5c31b0d621ab49b5843126894dbe05887010da61d54194536b86364daa003c0850592035c003536d8cee4d04981831b1d9e4dae1ca936983e20ffa9b3c071000205529a9d35309fa38429b2c095064a4d8e37c9361900a1d5a9afc08f0a0a033a9aed35901614d5e9ab80b0a6b71fcc38a53598e2a1fcc38253578e0e4d5692281548cef0a0c33b535385fe3aa4979475d8dc21d72920d2210cad3bf6002847c800f0bfc35586a9064a4bcc3aa800700be018c3698e591cca1d3c28682b10c2e399a756c083010a39da754c0e501ba384233bc31b01120fe4034833f0d6219ec33c82ed1dfa07c41fd83ff08020e541ce8ead019e4c049a781191d523b3c72e8edf1cf60c140ec808309ee022433c867700be4bcc07280dd1dee381c02285050a0e029492084e708994d369a69351058e39e40ec8e5aa6a339dc0ec8e58a69b39540ec8e729d533b7c9a68ea8a69f0224975534d858e3b3a9a1c8030e214c7e02f803501b605fc98cc07125e302c497886eca62f0fdc200832c8e4b1f843924efd8d620c6c356827707ee0ffc0f1828d08613ab635886ad016e03a497046dd9d5a37fc2478eae87f31aa498b433f8d621aa41fc934301121b7419f831b1dfa0bb498bc23f05853bf619f8efd261f104c97ec39507ed0cfe36e8eb51d9608c403083f9058a1ac419f80ab015a074497e8ea1266a3bbc176831707fe0fec986c38708024d2a929d25306490cfe36e8eb51d9608c4030934301120cfc1fc930d1dde0c4416e8edd010a0c0498781f107fe0fec1c3841304de1d1c3f992e70e0a033c27b80b0a61f0fe49868eef266a3a8406d8e17262e07b498c930f07ed4c6633d866f053a0eaa98bc31106720fea986c6dd1d6a3b2c118934301120fe416286b10d520c8c17683170586009c9988e8901064c3498280e11d424c9c77e530d862e1aa49a180890586007419f84f703e2033a982c2fb00c202c4979870508021b641fb8747070e09ba36ec1f10db94b7e97d8401070e0fda36ed34307f20b9c77782e11dba0be404282c50d621ab49808e890dba0c6c1ff83fb072a0e7420084311cde017c0ec92de8dbb4c04744934307f20b8476e86ab1dfa1b747509327082a4c140668e6f03b24c3497cc5750b891b769a183f905ce3bbc9a68e1701ba0b8476e8ecb046a018436e93011d12013c19f808901460be404282c525fa4be41fb8401064a4bbc3aa8f2d0da6139c26e86d11e2e3ca401b84370356003a989d31f0e854b7e35593128dbb4c640bc934326023a2498b8387269a385c02e83f905ce3bbc1708edd05f21b7436987110e864bec765839d1cde4b7c994c1d902a91b7698c8179262e4d0c1fc82e71dde4d3470b80dd00ba1b7475082e11dba0be4162867b0cde1bb43aa807126520c9401984011c9e0fec0ca934786360eaa98cc6dd1d420cfc11186dd26314c5e36e8ea1262e0fda994c05d02f2061c03880331c9d1b7636e934d1c2d1b769a183f905c23b749a3831b1d9603141738eef05f24be41fb84010db94be69a183f905ce3bbc1708edd046a0be41c3932925f14d3614b8efca6970c94929826ea693200c3a1534783e6) (ReplayFast.packedGroup 6 0x9bc038838702fe0fdc20a8e98864f0b1416393031dad00f61519351067e3bb417f86ad007a3ac475787df0a06180432b8dff1d5e018435593152436387c36e93a0807b4d447938231067e3bb415793510dae19dc19386ad0d561aa4047803d0c02195c28c850525be131c04082d100524ef49988e86807b3bb43ef823100c20cfc17f8271007a3c7a3efc0dd01ae3aa498a8df4807b0cfc28187430da61bdc0478eed0d561aa464a936b262a141490d8df50986382c04082d1007a1f7a64ac7430da61bdc376808f0d561aa401a86e100e21244247817f192a3a6c7889327087a03342634c95811e1aac35493150a0a486c71584c301020b443efc4c901311b5e03082ff0d56399c72a8df91cca08c406e85030c0209c43708491091e39a490d8e60864f4d44157833f1dda0bfc33b86ab0d5219ec3378c9507ee0eac3ef83271cae399c28682991cca395430082c7275d0c9e33b8eed055e4d4464a87df010a19bc33d83f707560e1c19f86ab0d52017c9ce808f0dae3a2c99380cd098e00a419393311ce91b5e33b866f0d521aac19f8eed26a232541fb83870cf60abc1d587df00be4e7428682a7010a0bfc11a92fb0e8a1b5c3a882b1058e3a2c151829903c63abc6ff93010a0603749a69316a73b021417f8ec3046a4bec3a286d70ea20ac416382991d611f7e9ce87df1dae0c5c9a247df80be0fdc1c3833f05fe1aac354850d268a0c5c75b8ed50a06180413987470db21f7c31e539d8d561aa47338e59011e0c5c16183fb0056032c2634c95a6a20abc33b86ab0d524f2464a8e671cb2023c9ce4c95a7924d441578eed0cee0cfc35586a92796023c64a8eb7273b0c5c16192e100564dec26383b72727032c1ff4c958cf619bc64a83ab27264da264ac6a90d561434047805f05fe4f741db841526d2033418b84c71daa3a3c01484330a06180407081d52662325451c815109021e3c756939ca7973b5c18b92e126f60edc9b453c98cee0abc9e484151d154b7e35586a9011e14342618e2f09ba3c6a745c08526a20abc19f8eed05fe19dc35586a91d163b0c72b8e8d0a1a4efc2818ec09d173bb415193b1053202149a882af067e0bfc35586a925be0b1c72a8eb11d1614340ea8eaf0a064c5a9d8c0e101ba37f29a8ceed27964f3c07080dd26a210549e95351a7624d4411a833f0c2e01840438eed05fe0fdc1c392fb0e8a1b5c3a882cb05614f3e19f93510c2e4f3c9e593b10a02021c77682ff262e07440ec92df058e0a649808e729d170a6474552df846a0184158874f0ea21b4c36b87550e8a4b7c19253dd87864f6e1dd83f6a62f018417f80b10e021c1436986d90eaa1d1c98b92faa7b30da49ebd2bf0d454d469e793cb067e14040438eed05fe4d4498193d71d1e4f641518e02a7b3075498f82991d494f5e9e581e3264e105405c83f70776088a9eac1e926014d869b086f8a6a34f2c9d88061067e140404382af1dda0bfc35882c527aa0bb414b8e0301ba4dbc0e8930126a14f569a08089058a4f3c9e593b1067e140404382af1dda19dc354831705864b84013822f26624f4498280e101ba4f4e1518dfca7a307540ec8e70a79f4f2c9d8833f0a02021c1578eed0cee1aa49e78e59011a0c5c15f82c325c20b14013822f1ca64cc40708e5103a64c129e7c08705fe185c11a82a3053237e472a80dd058e0ac49e6c75126c34d8419453cb8cee0abc9e4d36d26f5491e0239246a76319dc9d88ebaa78f00cc03853c383b24c0473a53b1867e19dc77682af27623adc30b8e570d621aa49e18e8d082a0fdc1dd83b305460a6470082ed1d460b1c5d08b9f13822c4c345817d278b0d44960d2c10d454f0e19f86771dda0abc72b8501010e4f0617f93bf83aa0a8c14c8e01263e3a8a9d8ce5700be140404382ff0d52023418b82bf05860b1401393311cea07649708e8d01c24dba970c67b0cde078c99383ab07fd0abe33b92e1055d1e7676186011e310abe0f692f5067e3bb417f86770d5a1aac3548ead27621e741578ec3011e4ddc32b93150a0a486c71084c31d7e0b2401e84c906524eee9b18098a773201437c43278cee3bb4193937781ca035c76293151c410c9e19f86770d521aac2868ec10a064e3477682ff0d5a0c9c19487550da64ee45c08a5526810c9e1638ea305323aea157c33f0cee07b497a82af0f3a3a1c9d88ead26ee0cfc300823500c23bb417f8f1927760c9c9dec33f0c023bb435586350c664dac98a93411c5e2e1406b81b126094eee19f86011dda1ab41648a551c5d4ece1c392fa9d0f1aac3548e751d0618042868e808f3b07b497a8e87067e4ec430b850103da4bd47568eed05fe19dc9d98b7f271a3b0421c82cb27760ca43aa86d30f3a4ee425453bb8d5603840728e8d24423b129dcc7010e9e0ac411981b11d4602c414d80dd1c014ece19f93b103da4bd47568eed05964eca375c6eb10121b129dbcb7f1e354ed65bf8e2ea76708d4030861705fe0c9e158874f0ea21b4c36b87550e8a4bec1c383f708020c9a9d8c1ed055e0cfc33b8eb70c022dfc76a5317870e4c5a9ccc2ff26dd0abe0f68b7f055d4b86354808d062e0afc9cc934103da019c35886ad008a039c14d82a300fe0bb40c6831725c14ebe0428061046a4e149d6c2b1274f1d149c5c8050ea14dde0f68b7e971301849c24b7f8a264dda450c08901da))) (q (ReplayFast.packedGroup 6 0x19ec33793d5074e0eec48080d1044524069ea838705fa1aa448083e1132249549f5c0610d524faa480c0610d52240419287590fe61d1c9f5d2fb04de4e1c73b53e78dae39d403093d31cf239f417e81bb0d52075c20180e111fe340419292f307d61d6427b87f30e8e09cc9d786391d114f8e36b8e7d0cf619bc9ea81ef075d1b5e9e986d726f639e236bd3c303d21b5c9bd8edea7bf104c73d53d3868e06ec9e993c326894f4e19e93d31cfa1aa45d083e1068e2cf29eecba107d62c9a9eac6a927aa0f741f58d00a7ab1aa464e83e118914f4e14f93d2a5434a843b953d3a5ea19ec33786a907524f4c19c8ba127aa2c9a9e9c67b0cde0ea435493d3189234049eac3eb1de14f4e33d866f07521aa477883e107ba32729e7c27d074d38fe95f8368976f14bc32b42a983da0eaa0ddc1bb27aa0aa2333c34707f50aa61548e7a878f1a5436242a983764f0c0f886d6837706ec1548ee3053e06ec77842a9878e06ec73e82c5176e3b4415486670ee6202c3af82c71c7e4f2e1a88368878f0f1c9e4c1eb2601496e78185011e152ede04586a927950f1e1aa83870376199c3b9880b0ebe0b143548e7d26064f0c1fb83ff1cee07b40f18e511ce239ec9ee83bd08264f3c73c8dfb058e05fc1b489d683770b1435886ad0d520f6c1e38bb7070e0fac1ee8991131e34040dd8e7705820afc013823f01920c3473a842907160f0c0b78e5083771aa44c883db058a19ec0dd925b186a4f249e5c2c1057e009c06492dca7931aa49ef8ea4976f0f1c1ed86670ee6202c3fa82c50d6219ec33786ad0d524f2c1f08bb72792022c97a83a9189210a419982bf1d9d4f2616286a91cee4f8c04693c8a7970f1c1ed82c50d5226449e992f51cee4f8c9e4c22f05812ede3548bb7076e34049528cfe976f1aa464e92a51935199e33d866f0d524f2c1ed83c707a20d5c1aa835127c64bd49e983e127ce199c13f93c9075e3122333d2f501161ac433386ab0cf619bc35686a9075231245db842b06fe077c08481bea7cf19ec33786a927ce4f2492d83a9176d4f9e35886670cf61aa45e68c4907660df29f1c2c50d561ab43548e77011a0b0415f8017005608e411f80b9019a0bdc1868319098e39cc73a8e791d123a0c168806104de021c2808e1b0e9602943e184c90f42129421b8e7f09ce195a1e3c2a9078e4f8c9f383e127d639ec9e7827f052237ec73a8e7900ba037401ed2fb007a1d0a9f5ce73058e39e49f4c29f1cf54f9e1ed86a9193a4f9473982c71cf20a7c33d866f05120e9a9f1c3c70d520fac1ee8d0127c64f9614c8e7aa7c719ec3548e7324b630d49efc2511bd10f1e1ed86b10d5a1aa41e383eb07ba340498081df068e10b20ddc6b10d5a4f8404586b10d561ab414881ba878f4bd404583c707b61ac4355867b0cde1ab435493d307c24f7c9f1827f05220ebc62481bb885a077c0dd53e3a5ea1ac433d866f0d5a1aa49f153dfa5ea1ac433d866f0d5a1aa49ef93e3875231249f0c34708514f7e33d86a927be0ecc92d8c48a7bf4bd49e986a927be2edc64d868b27b2094464753df8cf619bc9e853d38cf619bc3548c9d07524f4614683aea7970f341e7835506a20aa471fce3f27964f546fd8e7b279f0a7414b8e79058e39ca9e5c2c51c124f2c9b58e28a7970b341648eab05263b8a71fd3cb1cfa38fc74a81df260138fe97a8e5f01b605fc71f52f583ce4bd271fce3f00ba0b1403886ed10061d0c97d8ebd279e38a416682c91d5609f477153cf81161aac0dd81bd016e00540504e3f81161aac0198e3f021206f29e5d3c327aa4d143548e7b27930edc1de8bb6a78f022c0f481baa7870c7c1888006a7830d541f583cca77f03a49a748099016202496152bb86a20f3495d8772a77b39dc30b8e82a5c702dc07792e2a75f1aa432253a385f20bec75b539d8a2e17029bdc323000e4dde18f86a90a2e19129b5c0e727454bae05b80bd25d54d560658644a6a3019c0f6839702dd32561a88c94a69b4f4472881d31ca54cc69aa80610e0e1d24058863904e94c5e35586a91dae143476a5305811a0c5c35482bf05860b141179304a5c3018497d82730c023b52754c7f30e8d3a2e0be81549cc31cdc715c7f30de1389e03093c68dbb185c76146d98d561aa428085031d86143476042af80be02c49ac815c800f19dc19f86ab0d523bb417f82af26a2001c7618e5726ee023c286805f1d82140c71386dd1d6e021471583f7070e398474681e3264e03342638029266239d40ec810301621c1436c871525f20572730c0850a064f02715c0070cee4d44761833f1dda0abc71386dd1d6e021435486ab0a1a3b042818e5705fe10549df8e8c9c4f1aa4355850d1d82140c72b805f26ee0bfc33d866f07564dec1fb81e325c2100418b93c31d6e0214369c0b10e0200f636987550659001e157833f1dda19dc35586a90cf619bc01e83ab26f60fdc97080bf019a0c5c71584c700524cc47368ead0d521aac286840100c20bfc7678ef31cf608d4281860103b209c400387471c4e1b6498a87051dee03940584e2b807a4d4477a403d853200f264ac36904860f323efc80b0ee51b7604786ab0d520c5c161802b098e032c36bc3fb064f0edc1ff403da6a20abc19f8eed05fe1aac35482a3007a14347338eb11c1e08c406e8035064e0ca403087550eb21b4c36c87430de2) (q (ReplayFast.packedGroup 6 0x3a9631a81d127fa4f8c755860f1d493aae0dd83c91d4b079474741d183e618d49fe86b10d5a4e1c33b842d26ce074414182ec9cab05fc9fa498f9dfa3c8427f8f2883a307ac31a93fd1d5a074402e8ea502fe3aac76d898f058e3952755c1ef1cbd3a9631a93fd1d563a924c7c4030792263c9798b410c6e3a22755c05d006a01c437887f30eb20ca4a0882c71da13a9631a93fd03d650647558e7307923a92a0cc2830c69502e38080b09cab18d40f7817f1caa09fc72e5367a82a0bf47685309a6120c241858ebca6133b2c1838f0a8e2f0b1419447098c024e12369d30904e118d638b81ef03e2397c0f28e530c6a3974201829f1cb518d638b81ef1cae502c0f58e51010607c472f830703ca394c06d867b0cde0ebc0e880cb0192017435586a90e1209c431a86451cb639bc3008e650a1a399c28080b10e02200c37b93668c6b07ac72880831cbe074435886ad064610b49ea93871cde18d4369540b819202f4354822f046a0b0c72c470980ba1c5c0f781f11cbe07ac7288e5703ca394c06d8709060e1d0c401875528160cb4a04540b83de1c5c0f58e5103e2397c3a587c30dfe4d9e9b383c91cb14d9e0f581ef1ca2020c0f28e5301b6032405e86a9057e0b7416294191c311c26041830703a2032c06480bd0d561aa49b3874b0e861f0c40187090eaa02c41e48e5905860afc01582c5098e0c947338e5b0a0213e4a05540d8d561aa428085032819505e30b8ed08da70c2402e80dd0da54cb61638e29265a3aaa71cc631000d1c5e71c871727c707940f88e948fd7201c3f58662a6470cf415f4717a82e38e40f5871728391d269f1874a8e2f0e2c183814d03a2017403681e51cda4fd438b87e10e924c8aa0ec1e51ce1505e71c81e51d19503e1ee940ea67b1aac62083eb19d138e60f88e389d470174a0e4e399e120744a0b8e3902fe036c183800a9c73505c0f5933d02fe036c0648e751d7a040ca0f93eb1c42070471c92eb1d460f2475b4ea3858a017416e82e11d723a8c17e8035064a01c4a10ce2b0eb1507e0f58e7501064cf40bf80db03a2032405e86a90386082439c83c90fc23adc37e82bf058a00c404a533d88024cf41c383f7282f3b241c58f08a74715d42e385baa67b05fc06d81eb03a2017499e8e7501064fd4388871710061f843768707282e02c49d18ea3283b00d403853a381b602dc05e805d00e200bc0188e2105ce028475c82e1274550660189418a82f032c06486a90db21914765533da67a05fc06d81eb03a2032c06486a900160c243228e88a67b0744a0d933d02fe036c02e93f50e22200c37694171c4a00c4038541b82fe036c17d800aa82f01740bf81d127ea1c4440186ed01b6032c06486a9282e002c0388309006a191475a54198386025275acedd27f63ad2a0bc17f03a2036c180800aa67b01740bf81d128324fd438888030dda05fc06d81d10196032402e86a9001601c417d8301061200d499e82dd282d50660bf80db03d60744064800b05f60c0473c82dd1ced505e3228edca82b0c0c17c8ee2a8270c2c76e541188060cb29c3c0cb01924eba9b3c0c9017a1aa497d826f270e3962991c0c9017a1aa497d826f270e3a3a005c05d26ce1f0c3a5826f0016000c991536780ba1bd438c9366a81f1aac1f08c82a81b3a642868e96a81739a43278e6ea8133b8c1c58e5a8e474d6c3915337801e02c499b86d4a80f07b41d3533d8d523a9c766808d26795016a018e88a7f708e49fd540387923b729a8c10726a11e4e3be879285bb022435482dd057d4ea69d480b0a8031c0c05853ff9d9a0f2477153fd811a4eb29fdc6a9011a0b6416053f99cc208229fbce2b0df54fd60818154a7e70c441fd4e9f9d3e02c29f8c3e108094fbe18682c2a75b1aa49d653ed901a1dd64038774a7d7017406d81d5041205549f3d35b0e6d4f8e3e186fe85cf022407582e726594f7699a8e78a7a71fe43c153ad847e0c541614c01a6da275c600812514e14db69b68123024e2b1a9b6ca17025626a2997c7c30dbd4bde997820e9d3f1f843834e6d9cda3a7c0bf8e14a53314f496c46e78dce1eba928d2690b95240640687bb900e1eea47fd35b0ea51dce94c87728ff31fec3fc47ab8e1202c23a7d2f51cf51b5e40387aa87f30d441b541bb83764f4c1fc81eb27c64bda1fcc6d71cfa23fc1fc840127a90fe60dd86d71cfa23fc9ee93d31cf20bf435886ad27aa10a41fc8e771d5a4fac1768e75052e08d46fd82b101ba1d3c928832487f31ab435893d30dae39f447f93d5085a0fe418c936c91ff0fe406493d31cf21b5c73e82fd037619ec33786a9070e09e473a83a7075e01841db890106323a249b68e7103ae100c07088ff25e6140c5bf8e80931f1aa45d083e1167924060308e771d5a08d49d692fa87f31b5c9e981bb0d621ab41fc8e751202263c0f2842c87f339f49f186b10d5a1aa41fc93eb27ce2e841f08b3d076e10a29f3c6b127cd4fae73e86b127ba4f9e176827f1cf54f7635493dc931f06ec9e993e30dae1ac4356826912021004214842d076e0f0c4c753e38d621aa4046808905e2225a4c7d3d31cf21b5c73e82fd03761aac4c793eb0e86200c3aa832501ca4884742498fa7a61b5c73e81bb0d621aa41f5838b1742263c728816f004e0b0c14c82ec932303a41114901a7ce39c49f186d71cea4f4c73c8e7d0376) (ReplayFast.packedGroup 6 0x17042e385c50aea017421c847b04eb1e2c40187a30a4d06b624e85130a2e06b4780800703a2033424e8513289e06b624e85170a1206b4783800703a2033424e8509035a3c1c1fd84131ded06b628b85090d5a195c144849d0a2e3c2c0d683050a1e13dc066808303a201740d880b10e0a1fcc3c787471d7608d4300943f04ea513478141ad8a2e142435681ad0cad1e9617f83091d7106b624e81ad27fa50ac76841ad893a13dc066808303a206c40d787a50df206b416e8ed107f6104c76741ad893a145c785850f09ee388c0d68e208f4b127428b8f0b0a1e13dc76b8ec3035b0c240d646f9806210e426680970df61be43f988050f1e1e94758449d893a036c06e80d301be4df41e48f10a8a314242898f1aa86b01a418780ce9c671aac71992211c394df6355937c9e231aac72492211d1e0b7470e4e499c660b7476c449d879212723a1c08f0d561aa428784c7087a10cc014801f03a21704261852f0606020c0e8805d1d8a3c4411a8037091e01d437688030da21d0c00792fb0202040c1c38e491cd205bc0c58ef6a867023c35586a9098e10f400f84c3061e50e406780eb245d3c562478f14a85f13fc79353bb8d5251829dbd3b71cd14e8e7908b7f1cdd4b7e0ed808328a94a3e28985171e413c5e02e800500e93c3e3548edf0c8a3cc276fc5090a2e3cb2758c05d0d56124423d93a30a4112760ed80830d561aa424e849b011e143428784c3098e1324015843d1d623afca1882c305820c341628edf25d23b9478784fd006e4b7c9dd94329dbf1aa4355850d0a0613ec78b942f1dbe00dc9fb80989d7f023c35586a90a1e131c21e81d109360f6c35886ad262e3b4c28184fb091e3b7476c9315286a488471183131d1e10b40e18ecd08062a2a758c6ab03a2143c2e28575011e1aa4263843d0866007c015850d07b6017476d93ad28620b0c984830d01621c0438288030fe61bb43c78edf1d623abc7604eb180ba11ec240848f0c023afa24ec1db03a21aaca2d9467093a140c4c784fd0a0250940358b7f1e4602349d6942924421b641c58e9928363b9c1868e1e893b127438bd3fd1db51276a33830b03b651940d6849d03b6020c764808d06160174058870110061d543548eb1018a3abc776928f0e2e0b02947c02b251d3abe04687050fe61d1c38088030eaa1bb418581d100ba1aa47729433058a0b04013822f047209bc757838707163a8c732817902dd50ce18583289d6302340e886b10d5e1aac35686a9057e0b0c162801d04720bd475885130b82033ca1980e90bc13ac638088030eaa0c2c1948ee4893b0234185808303b6017405887050fe61d1c3c7870110061bb40e886a908de1274761879d04e209cc117800d00060e1c1c582c3090201c473380c50aea514224ec0831d9210e4046805d01621c143f9878f03a21aac3548601090215d42e280cd058608bc36941ad811a020c02e80b103a21aa418693fb05ba0afc16182c5003a08bc0d68e1f093a3c6270fc6af0d561ab428985c1019e03e407a85e0893b1c0c40286d50e02200c37b808300ba3abc7178035093906b6041805d01621c0c40286d50e02200c37b8e1f006a3ac47618e21087206b2758c05d28a5387e38188050daa1c0440186f7010601747588e1f087200c40d6c1ad01295196185808303b6017405887050fe61e3c0e886ab1dae3adca358ed516fe144ca328e58a8d7074402e86ab08721804240943f0aea3b64a34c5090b89519ea2d8f30a8cb1714081838b28c715d41574eb58e0a1fcc3a3870110061bb476e808d275a3b2c1ed930903a201743548eb5061a08c475182c304de05e400e8027070e0e2c0b78e6ea8c30c74322545f8716002aa2ec2fd060e3ae2a2dc5170d52191418c8edaa8b3145ca2bc6a906261912a2ac10307160abaa29c6010da551460bc817485bb0c3416e449da88a025424e81ad835a003aa0ec2c928394ac635692b0a83b5074a22544f9e020fec2098ef29d77074475e8ebb07f551361c383fea873023c35586a92871512e21e80eb09e950e628280f92872131a75dc4131d753c2e19f8f0a9dbf01747908edf1e2d512635694478512195aa22c03101313a963008ea4a88738ac3a95435811e144435586a9286950fe27c805d087250faa20c05d287f124423e543d81ba034c712543b8a161912a1ac4c7003e50d2a19c6a9011a0b0c00e9432a86b1aac354808f286a130aa19c6b10d52023415f82c3019e08e4a195439803e033aa1bc50b275d50d629980cea86703b417a5431811a1aa418c82c300561aac28884c68c6b01743548ed71e4602349d6831901be18d2a0fc6a928270c643224635858612447618239060e3ac40588035283d07460f581d101ba034c06f86351cf2386c74293150c9e504a31ac1e50c6950be71b93151e5918d60e880dd01b618d4748942f261e3a4aa17c1d101b618d49fe8e8f07923a52a16c3c91cbd50ae9878ece8e171c2c05854299cde14047335427a7fa4ebca12d3170a023b72a11cefd28454ba635586a925d1508e76883051e15507e38088030dda01d2a0ec4c90985506602e817f02ad074631a828903a1504e31a93fd03d64f8e0dd93bd1d114e5e30b84a89dfb0c0ca094edf806e123c03a4eab8c8a19da0e8c1d10c6a0a3476f41d181960324354864503a13a9602e939683a3074475281e51d41)))) (q (q (ReplayFast.packedGroup 6 0x20143cf84a90c4e128a182c1ad03a21aac354847f00d20c3c18284f7067e1c5ca1393af07923c2c28086f901f2033c4ae863712a91c5e19f84f7061e11bc27f86f92872193c4c746f98d563c8ca1985c0867f13dc27d84fd09f24eec974430588fe0c3c0e886f9060a076c75d944e860b1be423f830f27fa01a40d6808303a2017435586a90e2e3a9499a83fb07fe10041c3839d1b8a4ebc19f8e5d060a02c438287f30e2a395407c9439019e02244aa861710c63a640e18e309cbb074476c8e8f1cb203e40bf8103019e4fac04481c31c453716041805d1cba371418280b10e0a1fcc38a8e550a0e3ad272ac05d1d3639547344ea58e2e1be423f830f00d206b40e89451275e3bdc7838f0b01f250e491380ce9b8b371479685071e41397676c85071da9371628585151e351c5e37c847f061e020c0e886ab08de1c5c1ed83ff261e0e1c72e8dc5067e3a9408185c5285615d418282ae9cbb1c5c23f86f927fa06b4041805d0a2e0cfc284850f1db23c8c1828e5c9d4b1c5c23f81d1061e0ffc1ce86f927fa06b4041805d1cd23964a1c83051cce39760588eb1093a1c0a38bc6f908fe0c3c9fe81ad0106074402e86ab1cba4ebca1180b10e0620143cf85c128661c5c7938eb11e1d397623f93fd0106017428b942301621c0c402879f0df211fc0d680830e2e14242878edf1d623c8a37cc47f061e01a404181d10d563a9472e81db03b2513c99a80f51cbe033c2e285830112023c7808e291e0606a437c4e5d9e2e11fc0e8830f07fe0e741c3930f266a0f6c75293fd1cba4eec7854f179d4a11fc1878069035a074435586a91e2e4eec77b8f0b1e02143470f92278a423c0a76dc3c91db53c5e752847f27fa06b404181d100ba1aac325942301621c0c402879f1e2e3b447858eb10b8250cc7814f1788fe3bde1e487169d6b399472a8e969cbb020c02e8ecf060a02c438287f30e2a39749fa817f1d253ac621c93969d4b145c28c944908fd12f625e8f009b8b193c77b447f88fe0c440e886668f4b074418883fb08264cd474947a386024bea290c6ab0d520234a0b895488ff11fc29086551e0d148623f81ad03a21aac33d866f0d52148427b94570f463c7c2868b7f075e50a479886d90716320c31b8c7e8f4707440d3846f0a06263c7969439061a5012290cec908fe1e8c0ed808300ba07440d69457261202c438287f30f1e3cc4290870110061ccc35585c10b8e17142ba806d0cf619bc96f93b724423c7c5bf83af1ca639b4a0782108f4706b435586a901820334284850f1dbe51447628f230c0237146e4861707c251946728341057d11fe23f8f088f1b1e3424ec8050f3d11fe23f84f709f613f427c945725d111fe28c81d10d5e1aac35686a9093a17142e0857528ae4c2423f8f311d9201ac2868b7f25be50b42f0946501ea023418680ce88ff1aac0e885c50aea515c04181db00ba02c438287f30f1e11fc78f479d811e130a23fc05d092211fa24ec1db035a020c02e85130a2e143c98480b10e021c0c3828803100a1fcc3d1879f0f1e1e747608ec31d9610e424e8eb08f3b020c0ed805d01621c0c402879f0e02200c37b850f0a26033406081ad0d523a94248928f1e321e7425384a30c2e00143d24ea58106076c02e80b10e0620143cf870110061bb428b85130a1e06b47528f190f3a3c5c2514ea58792020c0ed805d01623a9475a4eab80ba02c438088030dda01d400186d29c731aa40468e33857e38be1a180ce8f4b3b5416e82bf1c5e0b1404c479d899a38bc16e84bd87923b5224ed397099a3adc16e8e2088ff11bc23d847f086610e4973879d1e5106b60e8849d035a034406d80dd01a6037c74a937d1c660c4499a83fb01123a6c20985090a4d06b635481ad097a38e43d2831b1d5538e625e94670d5607440d685c1093a01b41878ebb0f4a4c3c1ff839d244e03e473681a3286a06bc41044bda8c21e9471c87a5097a1aac0e881ad0b8a19ec337831107f60ffc20983ab0b063c7aa30c1ad093a518478553079e160c7c0e8930707f5519e28c81d1035a519c3d280070d56170435786ad266a17829acc0b126b2055a958c6a928a91e9624e8f08897b06b424e84bd0f4a4eec33b8f088f4b4ac425e81ad093a020c02e94671e16140c29087a50f1e1fcc38280b103a6001c74ac6ab1d29519e0d69461893a1aa47849455863e191274acf0724423a52958c4bd0d5607440d685c10b8e17142ba849d256209d624884fb00ba4ebc18f827508f610cc21c92e71e0512f614484bca89f069c0e9934d1d2a51361ce83fea8574ff435585c50cde19e476883ff073a162275dc6ab24424cd478344bd893a06b4a2b8f0b0a06020c0e884bd1d760174290878f0fe61c140d880b08a43148421984391e4e4b9e35586a91e23023c2634ebb85ee0c14184930907f63adc7628413011a03e4293d2e7019d148628186ab03a217142ba805d0902180476444bd893a06b4a2b8f0b0a061aac0e885c10b8e17142ba808300ba124429384bd0a42180475d8ebd060a4cd405881d31d19148602e81ad0d5607442e285750b82171c24e94571e1612442904ebb88de1aac354879d0c02023c2638eb700564fba290c50304ea11fa25ec50308de1aac35487010e0a200c3f987a30f1e148423d847f099210cc25e879c8a4f124424e81ad28ae3c2c28186ab03a2) (q (ReplayFast.packedGroup 6 0x192c9848077000a074402e86ab0d5217142ba87030936023c263802b005210cc96e8e891cea3a1c28184810f221f0c3a593ef000a01749c28e768e0701dc35581d10b8a15d4237864b261219bc33c870325ea1622381c46f131e001402e8e891cea3a0c293860108724fec2408e730f2208c43e1874b04e118d60e893008a4f00149f14485800a06ec0e88e851d1250e49de407780ee033406080050376074435586a90a123b7c2878e851e4606fc30b802705863b6203bc077019a031c0608005037607449478e1f0a1e18d430b8f1880ef192c38492f500ee031c35580c103a206fc01380cd0e0501de06686a901821aac0e881bf004e0b0c08480fd25ea00140dd867b0cde0ebc287807703ba39bc73386171cb101de77e80df09ee00140dd805d00ee1c4404280b10e0a1fcc38a848500ba18047378e4f07163a2a03bc0df09ee0334060805d00ee3ca476185271cce391c11a8085071605f49988c988e233b743008eb68e1300140dd8e890e124ff43078e768e130014744830b0922037c27b81bb1cea1804384850f27791c26002805d05ba4e8470d47038cf619bc13d828507511b8e23d86dda6721bb2290c00503a21aac3548e7d1da2022c2904635800a074435586a91d02148476a4527800a074435586a91d063b5c290d379037d0c1605892b90e0101de02e80870dc650fa002c1d1000a034406d80dd01be01dc182943d1d223ba40448007063e142c9938526860b01dc00280db0f4901de00280dd01be036c03b937c835b0cd40674077800a037406980df0caa3ba478383c91c9100161828005000e001403b84f72561001629083c900ee001435586a924b63c2c28685031e3d001631a8005063a50da002c63500ee02bc27b800503a2017403686ab035a1c0c78085c51d2a48842c185751cbe39b408194190e22200c3768071006e1b72381c3c90a4106b631a852100ee00140d686ab09fe1c0c7818e95262a486c7148f1503862a92381c077000a1d0ca1746358c6a148237cd40f2679148603b8305035a074435886ab0cf619bc35686a928b612f42908f310a061404a12808d275a488478f842d281a14345bf83af1e06100c99e46f787760e9a290c077000a1aac3548f2d0a06140478f850d1e4512f69b98eee867f13dca0f4077860a01dc19f800688ff017423f433f80ee0014354831f067e50ec76284a78a2e4eea19fc33f094e0be40e88077007b0c7c1ff838707f6100402e803c894f01dc18f833f000a19240e883ff070e0fec200805d0d523b6404693ad26060b0c76282c5045e0bec9a54077867e001418281ad0106017435586a90df201dc9fe936701621c0c40287510f3e12f438486f707923c1c7858f010a1a3c0c2908617272e129c00684c905620b141648e2901da029a37bc709097a001437c808300ba0cfc182807727fa4d9c0588703100a1e7c38088030dee06b435586a90e2e3c1c7858eb11e06023c98a8505283a38a238bc3c90e1301dc9fe8ecf0e1201dc9fe80051db23b4437c833f060a4d9c0d681d10d621aac3568717281e4cf4910842c8e2f4ff404186ab070e0e6472c85c50206518a384c07727fa00142848ed8897b001403b86a9063a12f41e4943b1e0d12f618e93fd0d5250ec76c4077800a1be40d6808300ba1aac35484bd261202c438188050f3e1c2403b83c91e0e3c04785850d1e064e5c21b86dda4463bfa242c6dd1d9501de7848ec90e12001437c808300ba12f498480b1067e0c143548717011a01dc06280cd1e623abc9b782c5090a00ac16047178e1212f476e93170936519203bc08d067e1aa403b4709800a1be4041805d097a4c2405887050fe61d1c38b83c91d7a1c247854717897a4c2400286f9067e020c02e86a90e2e3af47688f0b011a18043698955845e0b04162936e8e2f3b240d68005097a1be4041805d261202c438287f30e8e1c044018755067e1aa438b808d26de0cb4162940f05820e1c117826e8e2f11bc3558edd25c218041f58dc880ef0b0c03b82be8df3076c0e98e94897b12f43248635800a0f2478344bd8c920cfc00286a91d8a3b647838307011a0c6416182bf03b601de11782c500ed0cfe1828eec800b1aac354800509ee13ec27e84f925d24ac419f850d1e060f24a2d433f89fa13ec27c92e91e023c64a1883c91d7d09d635586a926e1001628c83050d5a001432b40778106017405887050fe61d1c0d692f304de0e1ca074005a6ee001403b93fd2776145425e4077800a0744355851700ee076c0ec8f0126ea397a03bc00500ee145c041805d0d5209d475e941f05f63b4432280bf01724dbc16282c9265909d61e4800500ee0bf428b941f1daa1be40358493090a10ec7694077860a3b9428a941f27fd001628c83050d5a195c31a86a928aa18d49dd81d10d5600140ed85c50b8215d42e38274800b18d424883050106074402e86a9067e505405887010e0a200c3f986ed0f1e1d1c1e48ebd25f601d403b8387000a05e4322847b018a15d40a881751cbd0cfe182833f0e2e517417d8ebc8e2f0cfc31a84910d52504c37cc08300ba02c438287f30e8e1c0440187550dda3adc7688075000609bc1ee832c867f0c147718ecd28620cfa31ac519060a1ab4254c5170cad11fe06680c10d520b0c15f822f058a4d2a19fc519060a06b4041805d28ba18d405884390e06) (ReplayFast.packedGroup 6 0x383223dc08d000a1aa40668509057e0b149a9439580c2038420181db010600143558e17072a17042e2857508661cdc39c87f30fc21c5438380b109fe4e8c08187088867171c073804500ca08440bc807e872b018404686a9019a3b7c15f82c525dd02aea2e81db01061aac16e80cd0b8217142e3857501563a34750940d1c3a018406b80b125be1c1472987f316fe1e3c9bf8e968157076c041840301c20e5471081c310b202aa1cac1db0106018405581c31c6e140496f80b11c321c149da87f3087218043c7848081571aac35480aa85c31ab4a2e81db01061abc3558eb91d2212f47778061072a10cc2e085c50aea1784170847b16fe396ca048103264a057223dc66f0cf23b942c4860127064e4413842e1811a1aa4117823105820b84753427180c209c2219c0611d22023435480cd0a12144c1618ee91dca08bc0719452872b01840ed80830d56389406a80b10e0a1fcc3c782dd019a17142ba92df1cb62dfc9c042dd811a1ac4354933f057d01de356800904ea0c8403b806505ba022407380cf067f142432b42dd80121ab4358842d27fe0f2435882f10d523a3c71184030386291c3148a9a84eb09d43548edb06324d5213ac6b100121aa476d808d06320afc161823905ea09d4074801d247109d600486a91db60c649aa86b10d52023418c82bf058608e417a801d058a51740ed8083000a0cfc28b80cf01ce38140028e011bfa4ec4030840325e507461e48ed6837f001470a40ab841e2a6c549873909423a7a005c70701610026354800b017a0324004938726464f8a004c00901560014707829d1de902ae3259309001619ec33781bf075e079405593fb05ba0a8404180050d561aa47008df91c2e37f46ff8df500c20e2c280803b0386035454293ab093e29fa0dfc1ef00150026002800881570a8403bc0050792380a005d3e9000a002404180ab00161aa4046830d0586007415f82c505ba4fec0ed81bf03a20a8400280771c1d074607c8507019d01de0028e170a0238040308076837f002c354808d061a0b0c00e93fb05ba0afc16280ab0106076c150898f271a00147078077015f03e49cf40ab8016145c354808d061a0b0c00e8e3880ef00147008e111bfe37d4183803b099a036401ed3a90131002e005945927c60a8400283c91c11002e0028e03053a3b3a004c2a11c1100160e88009015e001418d83ff073a002c99a86352699002e01e80050016002201ec635000a4ff42538526800b18d40df808f00ee02bc05580ad001200140e886ab0d5239d473c803d1cee0c5c1fd83ff058610041c3802b08fe131a01ec077000a39e473a8009000e02bc05580ad0012074401e41bf8c6a01dc05780ab015a002400281d100ba1aa473a8e79037e0234981831705860b141fd83ff045e4c320dfc005015e02ac056800903a2149c01e8e768017002c33b40af83a24c040e88009037e18d405780770012001473a8e7905f61c4400340af83a24c0400480af03a206fe18d83ff072a001473d40af815e18d406e80db001200149ee8e70815f074405793010012074417b83fb000a39d417d93df1cf102be31a807700120f6c0028e791d0639d4057850109f24c1c74240af800a3a0c043800903a2017405893050e0a149c73b87f3063e1d1c9d983fe80ef002400281d10cf619bc18883fb07fe104c3a783aa8013001400486351cf9002603b800503a2017435586a90c2a023c286800927fa121400581bf015602bc0eb850f0b8a170497384c30e0615d4219843d09924bd47408e711e2a176423d8e850f1648ac29141bf8d521aac286808f000a074435686e31d0206fc0148275098d1b8e0e893010dc5148e24885228dc700140e8805d0d5639e47568e8901ba140c05887050fe61e3c37192e7086610f473f848f25f211ea371c6ad04eb141432b400b8a224eea004c6a90d561854286800503a2017400480ab015e143c2e292e70e0615d4219843d25ea39fc7408f15006e1b8c03a400980ee517435486ab0c2a1434047849b000a074400482751d023b0406e92f5037e0424005400980ee185435486ab011e074400481bf005248f2004d45d0e22126c002805d1d1239e473a8e870a06037428792e7087a39fc2478eab0dc2002413847118d521aac286800503a20174288943125ce00a421e92dd1cfe39e47408ead006e123c06e80750dda200c38080b109f6192474246158c2a1c5c30a930900ee1c4431a800503a23a242938e791d063a0473a80870a021d0c0ee8b7f1ca11d0e06e808d000a017435480b10e0a1fcc3a387431ca20e2c4aa826e8e8707445bf47118c2a1c4438bd3fd0c6a149a388c61500ee4c2431a846f131e001435586ad1d123a0c73a871103ae490473847118c02021c0028e7901ba0174369823127ca39ca30ac51703a24c0430a470987160572005ce650016390a30ac0051d060014a0f8e770c2a06ea005c38b02fa002a381c1d10a431aac33786790b121712242d41526ce3b3203bc0050376074435586a90c9601dc73e8f0b011606fc01484850c2e48f4781448580ee14841868ed080ef192c0e886af0d561aa403b870327fa0c3c98084850a4e146404784c3098e512ca1a470380ee00140e886ab0d521c0c384808f0a1a131c7408029037d1c26381864b00ee0744980800503a21aa4740852700d602341868e328e07))) (q (ReplayFast.packedGroup 6 0x9d2727c0d31c9300c40384e478b521afa721c31103e202ba712c1f11c4938e60a1814b02160df271bc641019d38ce08381769c630e1c3a74e29a7721cd2713c43f08d1383e2898e0e9c4b0c7c91c4e238e1e1bea710ce610415387e1a883ca9c3b16a42b64e1ba48a1b6a70cc5070a6d385e32886be9c2b03b427480a2882f105c35f4e118056119a405c0e110151c8e0ab872303652dfe164803116fd383e2c184849c1b08ec1334e0b8dbe1d7a704c43508f9381e16280a09c0b17641144e03820e05ba700c2eb014137fe18f83fc9bfb009c088837f04cd202e17c880a9bf7040c0e986fb0dfa4d6c39c815504120e1c6fcc40107e937de71580708c6b074c0e080330c69029607684e7014937d621d84689b8b4e3c37a4b7f8562510c0384aa581ee089242cc2f910b1263e2d38228887f110421f868292ab0be416388598466202e9e682b0900f1efc2e4480581ae00ec16887ec900703dc29b43ad875a05c23f9c0d70fe51fee29e84550ab91fce9b080948e9705fc3a543ad8d3e0e9a1d2c3a50cea0eb23f8c2c5099202923f7c04501ce01fa23dc06108f5122e00c848a8fdb02049b2403d810200f2369c0610da51fa634892ba8fcf03549d546e180c61b823f2c1d5263d1f8e221923e8fc30bf4a0847dd860e4b7a170c1d505c11f6e0ea94188fb30754a0d47d589f651023e9c081288901d602e807480e30174038407380ba01ca137c06104dd026604080988563021415841b3810606ca23ec06308f902560408094894b021c252448180c61202139c06104e5057602f815c82af017c0ab415980be05620adc05f02b5055602f81548947021c25140978102025a3e5c7fb0fd91f263fd87d88f6b1fec3da47978ff61e5a3b7c7fb0edd1cae403872a8e7f1fcc39f470f8fe61c3a3e1c80328151b4640186d08f13200c3ee47878f121e1a3bdc7890ef51da63c487688e631e2439847bf8f961f223dbc7cb0f7d1ebe3e587b68f4f1f2c3d7479b8f961e6a397c7cb0e5d1e963f387da8f331f9c3cc47a38fce1f4a36fc80b0dbd1e7e40587d48efb1df43f247918efa1e9a3c7c7c30fc51d063e187408e731f8439c46d5900a1b5239ec8050e79198e3f886628f171fbc33146df8fd2198a007c6df001d1b6e36d800e8dab1b5400746d18da2003a31ac0db00ba18d23a8c05d03a603740c08033038218d23a7c0610f451d2e081805f26511d1e04692708e87014c92e471780d6486225fc08f097d02a604480a8814b022405243818d0e0e021c1c6870705130604784c0898b023c262461f8d52187a13dc06904f50b0e04682c28577023415d42bd811a0af215fc08d057d1c56046921685830234160456d8d0a15b2311c6a90c451676355859c82df019c0b7417580ce05d20bbc06702ed028e04480a28143022405040a78112029a0b9c06702e505c603381708ae71a142b9456f8d0a15ba2b5c6850ad515c634285708c431aa4310461d8d5218721bfc68706fd0e16343838486fb1a1c1be41178116045a0dbc08b036d06f604581bc890f01ac243448980d61222209c49b08250b7604682dc8e23062c9a844838886120a384c069240d1c1e0028e0e8e0b00147064703800a382a380c0051c091be60028dfe8de300146fe46e3800a37da36cc0051bf5199e0028e088c6f019c0f0818f02dd18d69fc80708c2b078403381872655149e2f7802c8a471bc43f987590659143606e8e2689ef0f5c17644c788461afa253c2fd01c2129a25ec1db097a4f9c10444c381ae018411882d124aa09ba25ec1db00c20e2c9fa44a788060caa245c02b04cd1216035848a88ff17042e1854f0b3910be35a86bd0851109e21786b7084d104e0048413068e0fda209c009062219bc33d8413075607b4333441380120c44209934488f74bec15592528867020406b82d100760252004d3c900110e56137833f801e4cbc3a542e181fe05ec0aa42dd8d524fba058c0051c0d00260028009016237ec1458e7a84eb078406740b1816200240028e0905163bc20e8c15f023102c677b8009801202ae73d8005054637ea03bc04b2439002600480051c120a8c778400984ea002435686ab248201da03fc06500fd01de13a800928ba076c04186b10cf619bc35686a9085a01dc05e80c901563b0c7738f291d32018420180e103de0ebc73393d5071631341e4863708fe3b5a055c077019202f435686b1001210b413a80050d5207bc05582bf072a0b1433d866f075e1be4a2e81db010602c420180e127aa12843068ecb00c24bca058c67b0cde0ebc19f8eee815719ec33783af0d5a1ac421693d50c1a500a03bc6ad0d620024216827528ba076c04180050d5601dc7078ec31dce3ca474c8061080603840e880ab0162170421987390fc21d6ca0840b189ee1212055cee71d32038404186ab0d5238c416e81c3019a2a7c54d85c10c6e171c97b40778d5a1ac4004842d04ea001403b82e1015602c41cacdfd05463a4a19fc60d27a902c6a2e81db01060014355840301c20e547658e010db20cfc2e084330e721f8438380b100be4e345bf8e56867f1ab419f439581c2100c0ed80830d5601841ca850101621c04401873308f6121421985c0890b018404686a9019a11fe15f82c525e511ee0ed808301c2018428080b10e0a1fcc3c78403000a1aac23d85c50aea4b7c6fc8b7f26fe) (q (ReplayFast.packedGroup 6 0x21cc044808b0eda444c30a927091d323a443948f1835e444a42dc3d710b523a60c7818b1ca918de1fa863690c70f54478463791ce0fac4ca43f5817a008443183f507b605bc31b83470d7a1ad4217818f0859235e044808d01163f4487281c7207118de1fa890d11d20f8446b43f590c60fd431b88f7109a260e316886891ef1af4478c089011a23c231bc3f510c602f405f83ff0c6d224e4c18629112523c619c82f08c6f008405e816f0c6e1af435a818b0c2a10aa31bc0211caa18dc3b6c089011640221fac86307ea1db446b485b84be0bca3b6c6bd01120234979887d05e20bcc191824b080a1e043b093cb04be22921fac8630d7a0534044808d06aa1a441fa885b071e1db43b787750f064824202832305960bc442643f5817a02fc1fa802102de05dc059808911e223dc2d682291caa062c938808b22253956044808b12bb3f5495848f7a4ba23da478c69106aa053497b4863817a00840bb92e9017e4bbc478886307fe02f4010817725d223744ae80891caa3f9e84d81c5202d3f569479051038a3f9a72ac08b223d23de43188dd0d220d540a680bf017a02241fa88f707ba4b741c7928f079a1dd43b648f1817a00840bb92ef1dca02fc044808b25be0fd4478885711ae06bc47483e1207e3f540e390eb0c6e444a478c8f1121b0f741f5890c91e3053472a81af06aa022404583cd207e3f543bc81c70f6e4b7494f88f09cab1a441aa808f011a218442d853d07ba0e3c3b687750fd648242f186131ca949f6961927d101d4ac695890eaa5bf0084977814d0112022c97a863724b64b7c42b52f5a5de4be442b81af25e94be605e802102de05341e192dea5eb022404592f5208d4b7e97c83db25bd4be61aa86e98d220e3c35286e910014bde0d783cd24fa1dda771c6871dc54bd687981c71fbd4bbe05e80bf07fe4bba4aec3eb12b94bce31688e0a5df02f4010816f03164b7a92ec615004202f40b7818b11ba218c92e88f6a5d3023c04592e18a9e167223fc08b08fd4b7e046808b223646bc1e491cca5bb1a441aa83dd252d3f760e381c11fb94b563e5880e92e70f544b952bb8d7a10c295cd01303864532958d03f038e3f52947c1c103863eea847c1c51fe140268899009038a423a92ec08924ba0f74938d0090386451292ec08b07ba444a92dd097223607148095253a6420552920c1650a8e15ac91fc589247b144c2df52398ec20b5c1b74245848a091c34152358f7648ae3e285ca8da3018411886d0a44f140421c86010901486606b80e11e6d485e1188254a40f04e41c24fed8c160af27b6c6930d853cee0f180ce9e6303d40f280ce9e5b475424991e29e5314542444f2784720aea791c04900fd3c866f18f1f8c5a2e6a404c8090fe93c6e75e920c9e33420c30b90aa920324042c74f1785f60bfc83c4f159bee1bea787d3f701293c2e8c691a501ba14047684f09811a0c5c0674f0781ba01c2781c4370daa1bba768c05f26b13b3e02b802c9d7f10dc21a91c09d6f144c2444eaf83aa4d740ad4e45a4ee1e0a4c5c3eb25a9261e90786c09303172c3df881092e70ce4218496584be0df24a9c13d077e0dfa49ec5a50d7d24c62d2856a91fb1a2c94c414b821206da0a2c14b002a0512435c86b130d11b6221924888c7118c00c846c918f0144270843d08c922462d085490ad921ae4c5886b0fee4a92435c9731d7e1eec4b98083010e18ac498886b0b463b3a435c77512e618b44488eb70d521eec76880871e02254c4c08965127a23f435f86871c8a231c095886a91fb1cac47e496592e61aa43ba862d11223adc39586850d7e23f636586cd12ca3abc47e4f018106021c2c84eff8a9215c277ec3e1079d3b5e3548ed69def0efc1c24ef58d3e0ea2777c347084d3bb62a3856e9dd30d3c1f3838e9dcf1694772c5470ad93b8e1e986be9dbf0d641c04edd87a60dfa76dc77724ee0fe276cc69f02ca0ea276bc6cb0d7d2606312862b13013b563d68776930324c425989809da71f142e44ed193161a2c35287f70e5621ac08d808301020732767c59112a53b36366931a9d970c5c1fd4ec98d9a1afa762c7c50f8e1b5c3fc855f1d8719643524ec186d6196c3524eb7810602141eb8eb69c5f0cc47174ebf8c4a260275ed3d3080d3aee09581cc9d731f7c3944eb7918e3ad61a883d09d630ce42144ead810602047564eaf810602044358ead8406072a755d2911d4f1ef43fc86a49d4b14f42c94ea1810e14043e14e9f811203a40674e9b8d7a13b274cc5a30b391e2e3d2878a9d2f01440514e058f3a3c4421e922e8dbb03dc702447d88fa1b7403a4e9583ca03dc9cf4e93a3863a4624791be9d1f3a3c7b680d31fd93a3e06d80d51e753a3602280a29d17006c96d4e8983ce043c0db4599a46a06342d68170822f166408b4e29812a38a41054e87822a06da742c1dd071605525bfc0dd060208d45bf4e83834a05ba740c10903be06da707c43b1c1d39fe9c787188a4f17c42934e7b8be61a0a73cc0c9044539de22384450d0539d6023807e9ce7169c2764e7184aa1d0438c4e6f8a0e4922728c38b1ca139a62a3856a9ccf025431780969ccb08c4751931304dd397e1ac837c9cbb03ac9a74e5b80ce07b4067422b8bb208aa20ec41d0d7d39660c581409caf07bc0b74e558c4621b2729d3432665394603082e10e324c2c3a7427580ce) (ReplayFast.packedGroup 6 0x1b5c90787bf0b96046c2b28f3f10614be61c583071d5d3cfe2ba806b00d2019c86c919d249a2124344869f1e7e1b1297bc06b003e00440ca91f722be11a40358069233a019c86c8575018a030c926869f1e7e4bd61e192f387fa47ba958c78d21d701940358fa29eb315242de47dd846243aa3c6c0c70186170c28e851b09223d6432392b10fba1e3403480651f011e362ba858b00ca166c7d4878d1f494bbe92886a68f1b10e4913878d09454b7e1f092c28fbb147c28d84911eb21b3406180c70b8615d4062806900ce01947ab8f8123ae3d8434f87dd25bb0ff47cf52b1818e030c2e04f59891a12440328f591f413a2e0618e8aa52f007c00884689eb3007c00884690922146c28f80651eb23e527c8c29f0cad3d6603480651f02019c7ab86851e6e031c06280c3003600448eb85c30b821a7c2ba88910b421afc1bb814102f206547b88f3f1f3e3d0620683fc9e7f016c1c58307102e3aba79bc0c701861aac2e04f358ec20da23b6c76d0d4d3cce79a8f411e66070c79f4f359e6a3cdc0e28f589e6b071c0e08f349c47025c711812e88fb473c7c8400d8ec60fe2001c00d000611f2947c5a31dc53d1e7a3848d1e89473e2488493239d4a260358067092243640bf915ea4f701ac0328fa90c023e8a900c0c300d6019c86e91fd071618048f98dff2401475e06380c300d6019c2e191d70b8149c685f8f7b02fe44d292ec06900ce01947c090c102fe44e2926c06b00ce47762a38588a3af153c2c451ad80ca3e527a7c17b1e9d40a68d6817f030240a28d6d04f02fa42d28b6c0c3016a0892403c807102144261f3929d080a22c63c38812909f213c4585105908220bc23c8834a1ff01a40338359075543d634f8e76a1d70bec36946e18dc209c2873c1d903b64a5a856c67d0d020922842c23120ff0c2413850518a2a492281ec31b289940e605d80b90c8940ae27087a1887a12fa3c7c2ff01ae4e6a252c4a50c7a1e3c3d0415d83b2040c0ae502381d202827fec5511fab112c3414187830e05c2391c1d9020607040bd87229f9b08147e3cebd0d4d3eee2888619089613027cbcf970ef13ee60d383cc9f5b3eb47dc89a5024e2b0a7dcc1230256284a7d6c9d314da04945fe48b1903e20c40958826909f22c4427812710bd22c6092812311613e5e3db858e9c77151c4c1c69f0d0525de367924c92a3196432d90509287078c784492f896613ca47bc35d026e0e0a470c02d241615b409a822291bb0f9c20348d7a3ae3e5c24791dc91770a44044808d0672097c17748a584be0e1244bc12525690a461488889913e18b44be488787a60df2442c2d11ffd21f621c933690f7169c4a14857843e10c2429c08f011200940098856904b18bc47b42918522023c04692f30d221a943fa920f0c5218b44bb862112fe238431886c285230a4443e8825110e0d54348885290ef413c81e81c31f71214e047808d0d4a1fdc429888510ee1fac2f18623112e184430991ac90ef023c04585390a7a3a64444482585222184444808b109a06bc88d476d8fee1d841fc463790a62212148c6370522218c43e83bd10f60f0c41283550eda213242bc46909e5214e315888e907f0f54486482d869e048c1b5482987860ef40a0476d8246131e1b5876910024832148c3bd078624bc1fa80bd0166008400981410522108420a841f044a20a43b6882d1f5a20cc34285a5098d20b60108013028202240d783c910a63eec16490848edb02f40598225083e1054210802100260504046808b0eda229441681231c7640e40d788dd0b3e131a3b6c02100260504044808d011620fc0d78ffd10a63ed4168876c90a720cc4308839024622ea3b6c76d20fe417c1c5827f20d520fe7e890ad220a44241c582d121fe09fc87a482990ae21dc1f58853058a0224009808d0046099c434825112a245b2148c98300420f0c00983bd02820b141fa80890046022c46b8fd51f5a0a447e38fcd02f620a4133883f04a23f3a7eac3c3077a0084009814111ae02fc05e80891fa93ec682481c31f613f561e483ff1fa90a4616482cd038e439c14890e09f5b02240458fad05920b3481d8291206d40861f5921091c323841f5897e9ffb02240468ffd038a41ea7fac7f71fc71d849e549519fea0b248ba4943811e022429784f091af023446b894303860714825494391ae02240468fb503823f8a497c0bf017a023c1ff800891ef18b449748b58a7a157a430c08f0116168447b476d8eda250c20a902a9067218445a8829025620ca45ac125024622d2430c82110a6049c4304943a0423eac0e190228edb409c1e490208d3b1a74944463791ce1db443981af12b225442d089430c6e0d54095836b0ebe483c4ca83eb253925463b68873035e25644738355011e022c974859d12a214e42a4894321d6211c1df88cd02560dac889c7670f4e4ad2875c69d02a204942bc927b0abd439634286bea0a3157c81fc36b20131da43d8476d8eda21ca486c089011a0bc247bc5490b3923a6044808d05e51db63b688e901120084009808d01160f0c1de8847028223340918fad206e0b3481c48e981120084009808d01160f0c14883bd108e050446681231f5a40ec16490388edb227c044808d11d2227c1ea8089011a0a441784637877a23321fac63707ea02f405f83ff0ed923a619c82ee8edb008405e816f11d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7424991f70eae258a082c43500ce01ac86c86030bb2457c0bf80db23b6041412a91f7006e01c4033806b21b217648af81d502fe036c034919d018a030c37987390422100414f91c30fb2100c1c392f284ab019c03590d90c0610d42ec915f02fe036c034919d23b614642278299092a46143ca803504623a8c3b086ef0e7a0a7c8e187d9251a0b4c12a4dff8d3e49024c3c0dd00d601a48b48ff9006a0b4478a87d28baf12442eb85ff23c525be36780c50186019c2ed85d722c643743ec838707160ff48f9496783ba517a21ac603057a01ac03284351f4646b403285211c263e9c2468fa10eae1b2c4b1480990124a924b1c5e10d7e1df60ca801b00220ddc0a04757803e00442b4870b8b4e1192251c68b254a1fd490786c10c02210221ac603126a10d224ec3290e7a1d5a21ac0c70bb2030c035806900ce019402d801f1f463d5c7c08f7103aa257c79e808101aa4bec7d084350caa19247c6927b1f520bec281939b28021c2c9ca849d0efa120431e85750c161714260858b1f4a133c251495f816a00440514521818e030c03580670a4125161e18140926b14bc30148bd8d2220ee9eb928c903b0b347c14707803e004434284688827104c383481ba29612448a44807a2aa12448ab460390360414403883b092220744b180c7016a01a423c8603128a468c926853709b219244b786710c3a469431989669077206c082806900ca3e044b1860392d2180c30086a10fea261c4b74807820a019449a8807252e20ec7d04807820a25a440d848f126a201c353481d891e124403491991d8e17f240dc10500d6206c40e893523ee20ee22c895e903b01ac0328fa31036031c06180b500d647dc24991fd0a6e16a440e481b820a206c15e80c300d6019c03288bd1d163e8c8ed90d90532037c8c2829f23860bec720915f251207543ec87e51076517c1c384fd078647bc6ff91fe917b007c0088469020a0af44b492fb1e2e13942278f3700d61a148ed84950f2a1e6470b87610ffa0ddc35088bd0cb60daa78bc06b23f93a2e03580692339201e3fb86d70ac90af603582bd21451e3e27380a2857b201c2478e8b1e161e3c03286e305793c2e24890a89d17201c24784911d1642a403380650bb240cc82d819d02fe4412745cee70b5a42a40328067003e00442ec909f2066416c0ce846502fe139c7458fc3208e070c40f4ec78c02258a747c6a10dbe1fd2403c0651e9504162e3810500d601944038fa29c173b8c0a04b7f8cfa19c42c4494f803600440a14807820a201c324832b00d201947d48f810c022dfa3cdc79b0ffd20762b585471eb1201e19580651f4d041619590ef02091e5e183945e8bff0a7c8e3427184e20e1c90041059d1e123c3cb93070656007c008898508f204144a785fd08d249344c98689100e1b022fed1f90c9247ea082c5030c6220742478f37018e02d403484790c0217f42ff8ec72346466429b86510caa139426c86bf231a46841bb82ff11920414421916d24b90416034918d01ba019c860805b02f2065489c81d51d5e3c2c1a781051c160daa747d3070f2e0cac06180b500d647f4324865523fe470c8778e8f2602457a747c06b00d2467406e830900ce436406280c302fe07543ec884328be0e1c97a4e41832a45b25bfd0ef13091f9e3b0836e8f2f4c1c19587e70f2d22562d48ee48f2f225487789790b921f1c3cb85f90929225603590668fcf0cac79b848f0f1e0af4854478f803e004434284691c810af606380b50a6e192415e806920e6428430083090a061324062801d0f1e427421c84a50c16185c16190808f1f01a48398655210e037485083090992031400e84db09ba385c7de80810fce0aec84082c917121d243e942bd8992195426c84e709ca385c3c790a5018a007404384ff0fce0aec15e916d02f2422c7e18f1916fe420a3f3c0c3016a016c00d82c507aa06dc1148895209a3edc846903b00620c243f3489580ce016c06e82fb26de0ca43ab93b90fa63ebc0ea8faa8f1f030c05a806900ce016c00d906d204a41d47d980dd1e2e13fc018878f058a0f5401e81b7045207640ea90e28f1f01a483c9075018a007415d862120d60b2430b8894857b019c02d82bd206a423482e90a71f8a037417d817f03aa021c27f803126310af6033806500b6140c15e8e8f20ae40c48448fc102fe075404080310f1d0af630083090a060314033805b003a021c21c84a50c16185c15e90271f6a41ec825803101a605fc0ea878f80e238ac3c753078656031c06280b500d601a400e919523b6478c24785370c92475426491e509b2140c184860123c210e4252860b0c2e0b0c8d750efa4d61a9a3c6c48f23a50cae035878d0656476a833c29920cd388e0e38e229fb33f6487781c51fd53f660e381c11fb14c164488468a603065411252fb803e0044233432b86564ac606380c30b850cae958832b02f245b4944524382fe40ca79fc06b00ce42dc0be905486574ac4249878d00d6007c0088f3f0656490c23491f6a487031c0338065033a2244921432b89261e3428d851f10861a9c3fb87fd0ffe1f443d287bf0b9620f4195884090471a2c360432b902a01ac033805b0d1a179430486050bf63a8c184862d0dda1bd43f288230f861d7419e81fb0656431a97bc4b30c393cfe95884930f1a146c28f92f710861a9c3fb87f50ffe) (q (ReplayFast.packedGroup 6 0x108a116c26b003e025c0828065045a3e9c24684fb1f4218f421086030e0a03fc032805b26ae02040438f3d1f4a13844af470580ca07647b48f608843019404b822d1f4e007c08280ff04d613ec21080691f020314061838707164b7231ec06900ca3e0417d84228c0701940728423853e3e32210c06900ca3e0402d8421082a3e347cf82fb01ca0e2c0ee9357102a0ee440b422d80ca384c0348f81037e007c08280c7016a176429b822d0d9a105420f8f9f22da1afc1c583b9077e16a446d88550256228a135c065003e025c08280c3016a05e40bd8f7104d63e842468fa70446046c8b685dd0ae6259a135c065020a05ec7b88179018602d41358224875f19cc34083ae84d7041400f806502f63dc470981bf0e1609ac2118435883e1afa135c065020a05e40bd8f71018602d4111401f820a019400f826b02fa3e52135c067219902669ad8156803f01947ca801f01ba034c04b8491091e180c8db91b30f1e400a00fc105006601c421a809904d6007a15ec267054909ae03281050236019c382401f8dda4d0c37781050066025c08d806900ce019402d819b102a0af48a690cd232a007c17081d501fe478427f843904d50af603281050236019c0cd88150dda4d0c3778097092200cc034805b2296432c8c982e103aa03fc0ab847108ea09ae36a826b0f85026604b848f00d2463c24891d30dea1d743768789269203140358065003a192432a88d72366140c30082ff06522e2431e82c51fda46aa04bd0eb020a019c0358099012e019408d82bd0e0b06842ec916c813301ac14f91c30e0a041487580dd1bf605f404c8e8b05f6143437a875d0e0d007e00f801109b2486c4488464813337ec0be80dd006601ac745850d0dda1bbc9a193b90532406c00f801101321324233409980d6007404c8f19058a0b24432874722dd37ee035806721b11e3e05a80110f1d263e168823105f620144c784010df61cfc754921704de0d941c383c4931f0b4404a486580d6019c85e918101fe3a12382c09721d601ac382886492cf087c1de884e8e0b01ac78e829f045a105420f806b00ca1c1406180b50bbe08940bc8e9301ba01ac034806721b246748f782fb12cd08b62ec822c90cb47dc24991fc8657030c05a898e812f01ac1959149012e0a7c8a0481983ba1e5a04bc10500d60cac8a490eb0186006c04b8fab020a43ac195806b02363cfc03491370a1a1bd43ae82fb01ba1c1e05a80111c0d025e0358067216e03fc08d8f3f00d244dc28686ed0dde1c349dc80dd006604bc2ad870722ba21948aa845508a2025c7f5829922661b44043881909ba456a432c06b003e004423284c909ce025c7f5470780d6007c0088519092611a4403432b80d6019c38388650656075486c432b80d647f487581050302036c0198e210b8e0caa432c707020a030c035801b038221940db912690cb006c061810521d6124c0db8864930f168c27848658382060406d806b016a01a4033805b00223f6488091152162448405181d509c2449414f808709f2443c42fc50d05f64bc241ec0db1e6d1c1e061806b00ce006c38381d503a606dc8584707a1d604140c080db0066031c06180b500d6006c41e85370992261c7458faf0e0e3afc2d485a309ca4b6c7ec885f10ca0314061806b00ce406486891211f5203fc6fd86fb23ce4d6c742470780d6019c3838e631e1a38b407f81c71c46219622c88649f5f031c05a853700d613a478e8ebf80d601943828e169c0313a470b4987818e02d441e8537099243ac082818100d601a470086551d7e46448c58299130d3afe32a818101b600cc06280c300d6019c02d80710dda1bbc37a934327721d747d48fc9200a0b843f082fb065a0e1c6fc90149c03031c05a883d0a6e43ac082818101b600cc00884e709ba01c437686f50eba380405a80111d7e0cf40504ebf81b600cc035806900b6192475f8faf2336467c17f8ea09f5f036c05a801105f6381e70383289d7f01ac8e0808700d601a4033918b218e46f48bb80ff1d7e1b4241ed0eb020a060406d8033107a37de6fb8736907b171c87581050302036c061806b0036082c41e8fab836e3f6241ec18100d6019438280b50022028c27384dd1f5620f47869224907b02d400880a309ce169c08d806700ca06742b9883108b220f27d5c0b5002202840e0818101b600cc061806b00d2019c02d801b05c60bac0db912521f6442c8909101216210dc75180ff1f561bba7d4c1c71f513eae04282350da93ea606a80969f071a7c1d74f6f807207140974f698186006c0db470b803e00442d2870a8f371a843cd84969eb316a42a385709eab3da47b7848d1ed53d062468f548fb30e2c3ec4f3782fe388671080709e330b4404c4f17a05a05fc8294f15846209ba763c2ab2411390637386a692c71ec43b4836e8eaf3d0c84984912129180e32a843580d646b415ed1db04ab12448f14105857a180c21a81050922123c3ab82550caa0a7c8f14935803600441eb81408efb0a7c8ea47578eae174c8fc4255886a041424882bd0c061b2c12a893523c61df42f049358c0610d40828255091e0314061806900ce176449a915923aa43548cc8e9101b605fc0ea87d905f6517c1c38f4123d524d649a92fa84ab123c3ca86cb04a91e563838f1284ab001435f4105857a180c21a86cb020a01ac00291db23fa) (ReplayFast.packedGroup 6 0x309a8aad2a70ac545063158cbca26f18ac6b251278c562ada5f8cc270c562fc2892c6250c4e2ad2890c6270c4a2fb2887c6251ba9442e1a78e3ea20b0c7c32b51018b521364282856b0a96152478850fb840607f45144fb387aa3eca813d0270d4943be95f86a691af023c016814111ad3c6678c8a96a1d73c4429584f4a1c7032c1fe50dd840626a286cc5cb24d21a8280ac43d0ad52f7e80a8bdea1970edc1d250c7840642f61ee8f1aa163007c49248ed803e23b2853c3e71e35428600f8922837706bc0dd509d835e3ad284ac1e907f53b4e3dd8ed2a11f00a400c8146a11b0d3c1b6508986463f22843c33d05e9420634b83e70d8541fe29786cb206141e62f5868d1d1d41d6095906aa0e7090c70f506d87c24a949408e1ea0d70fe495f92a4a0cf144418c82c300563c42729ce53101d41761008304a0af07042034e8b8d4a1fdc3b086d71d15413671f86a68ec71d8c946504b8fee1a9a81ec203039d40ee14b829d05e940d60958127135940c619e8656a04f1f9c3fb50258aba15dc24685c8a033154c34150158c4a2f72802c12b024e266a7fcc05708d13fb6722840a9fd7189454b4fe78c4a31127e4c40b27a61a8a7d7c53b1f5d3cb67968f949f8b18946754fc1824a4a627dec52b0a221c1a40fc81f03453ede93486a69f6b11649324fb386720bd22bcc14d0af13ebe0958fae9d930f547644faf8d1e4b62263c34f0256131a7d5c2031e353ea61a087069edf49dc9464eaf80be3aba7b4c77524113cfe1f08c949e6f18946964f1983fe27ca787c12b12c53c3651a86251479217600f885c92c7258c2b24f0784060722768ca970c4a2a6a75fc23f062a0b0a753c3dd0fd1077e0ef82289d270cec17a4e919afe18946c14e8d9ca61dda745d2a70abd3a16345869117753a0e3128bc89cc7007c4564e538ff24a92252c501094938ee34b898a9c5303547144e2d83de3a0a6fec1071bf91fb606b87ec8c7f036c31f4e2381ca0cb22ccc1e10b3115ee347857a9c4304047b74e1580763c62497c5a3125d381e3428e3a9bf700d490b4635830218d23f0c0e10fc118f60f5863c845b07ac116426b9dce09aa6fcc0391f51343e36689729713169c429418783c2061a4c7c1ed207925be06e921892a70f4c4a9496987ce4a724b3c0ed01451b760f286dc85c3017c17047d381a61f4a08bc1eb022d257e0268e148e2b0c5438a48db8f3a13042a488d7887a15c2451c4670ad5000e300800290cb020c0428eb490bf145c18c80ce8dcf1b9c0dc4843824e4ad2420cea7240920de0838015005211a444a8466906b1a041d5481f82ea38cc0d246e181da029a001c0030dc1205e28b81f10b81205602981488af714ec2bd47959fce447a2fec5fd211e43ca3c7c5a50ad91e2634c868f0d2a37c23becbdd1a1e04ac554470580621c12137c231060e09ba3a5c0e71d191d2602381070312050a39eca4b14a61174526471b83d6052a06cc0d909fa00f2195c68b06551c2e21d87168e0f1b3432b470581a63c3c038463f83b205fc729874a8c7b143c2cd85c08c0717bc258861c8bff00cc78345ed8e7a1d122ebc05101411436025807e820b08944bb8222812f1794747405b8c0241fa00fc0c7016a01a40338105012e007c02d850d0066123c24890c121aa43743c7829f1f96432406985d70a6e192426490df0c020a6485f8f190e9242122ebc06700d2016c04b8105003e143486080650922437424790d5053e43243c78fcb01a600cc08d85d9033a42e414c81c7131e42fa286c06700ca3d5a240c6fb0e7e095a210c5a90ae10d5e29e855c86574b4c36042738e8a09ba138c3e7101108b62cd92da82a707540708ed080b70cac04b822d0922123c02d91f90e1601a48d18105003e054c2f085ff00d2468c0be80ff01ba143417d86ed26864d2414c8e85230e47cc7328231082a09c20a9c097092225bc2eb405b86560414116817d012e123c01980ff0236019c032805b0842067440a8153106a3b9c2d68831109220dc29e855d0f521ee42c6858f09fe10e40ec81570e261c6c36a879309021a4c2f683570dbd054e082822d02fa025c032811b00ce10840ce8815091e01a402d847502a646643be91591d22036c0ea885e82a7025c23a8479020a08b40be80650236019c210819d102a007c034805b0f1e180c7f8913901a60a7c8a1850d05f61bb49a487c302a609ca301c17d1ed2019408d8067033a207c2fec1c703823f7a210c5d90657025c2108969045a04140be849101fe007c08d806900ce0194421819d03e6173c3e687870bfa0cac8d183c3120a0a7c8e3850d0dda4d0c74284068657123c3ca8005018e02d429b8e1700d20cac2728415077246648f5838b11c517f606180b5083e08a2210c421020a08b40be80970922123c07f80690caa180c74891990bfa143417d85030c021bb49a187891d0a202431f4603818e02d42108537020a046c06184e5252e224477285bc884707cc2e84421820a08b404b8491091e046c8fc929704d7031c06188910b8108b608280970236019c032826b045a06742108477108110861358065020a046c033822d033a20547b880691f02007c210838707163e7c0ea806900ca3e0407f80c70186016c14f8f8d05f603840058ed10e7215d42e180c50186171c6fc8210884320540ea806501fe016c31e935701c2))) (q (ReplayFast.packedGroup 6 0x22c047859c9cdf1f8c73784eca90f05ac5bf548582d6513c2c4548382d60eaa80cd433203152060af83aaa8ff19cc33a8118a8fb19fc33883a8a8f709dc12453fb8d164feaa26c69f02ca1622a00d44d1a054dee05a80c70a6d4dce34f93728f131e24a00531da072195a814c2f305ea0cc41614f4f8c860c3432b4f43a0523d947a78f42825f4c740974701a6f61c02a3cc4791b6d51de28c9202a2d70d5c59a465b8cb61b12442d1a7110a45aaa3ad1af23720b248095461811e5182a38c6ab28e145c68b891a9200e0b348bc5171a2e20b1c1689000a2e33fdc1649170a8e70f841e65471a8660c4a4c1c5090b850c4e2a78982861b0c34189861ea8df0c3415d5377816e4ddaa36d17f20260b448dc41e783ce05c2a35c2390581519e0d1816503da0ffaa32c1e7021e05baa31c45517d1518621e802ca487448c82d92431e95517e07f8156a247448c7ab81812171448e0bd817d1ee11d468ac8fa1237e427c3a89122a8bb0c5c161545ba87a2c52a2cd2e70011112622484bea8af0eac1d381ed02e1505e362929d282d4f7605b93dca8a70f6c77a53fb8f124fea9a6d34d0b395146888840321e5513e2899248a87750ec5d14ee98d2e3ba2a26c3dd193d4b661f08406875b0eb41d2481b90363d926b8cd7125b235eaa25d1690f39485e0438501242d49f6345927ca8570f84a15544987c2333aa22c3ab2887044c3415441817202dc1fd543d855630caa1dc2ab1be5406634f9018a873188c32182baa86f0d5c5bd543586b60d74016543386be50caa01c069018a500a052c051014950ce1b0802ca85f142429b47718ee20022a16c6c10d8e1a4c1f08cfaa8570fac62554278756509c1d354298a3a1742732c30901be3992a13c31703da0feaa12c69f0aa60d8434154238a7e4aca965c69f2595507e9e58c04a83b05941d2541b9f2a1c1480954198d020e9aa0bc693192d50561f086c2a82747348dc8403229950461f083caa81f0fac61e540d98e64824668540b82160434341540983c60fea839d3cb07c241caa02cff52549434e28e90d2a807019c06183fb074950063468db098631a8c9528c30a1a711548fc50d1a46e381425593109ea3434c7a8849121a14ffe72b8588a7fb007c44153fb8d2636ba1fec0b9016e0ff29fcc27707554fd621d8486a7df4cf435053eb877a3b329f4c6cf1dc54f9e0a890cca7cb4eac1be53e387ce10129e6c45d27994f8614183aaa7bf22c436149018d2a14fc48086c0a7bb02ec2e253cd88b2342a44dc62d113535c629e853f1ae14ef63168b828a5314c429480cea77707cc92853b78c562d5a9dac62b17d14ece3158b60a763117c2b853af81c60c129d6c6cd27c1394e72983c6a757096c131802ca7530f0c76653578d3e4d5a9d1c62919e94e865ca86291bcd2e7e3168625173d4e6607293989d1f1a447474b818c5a18945c053978c4a37729c8d0090ac54e3e9b8875ea71b1a5429f89010d8926064c086c4a70f17943f553858cb2163a9c1ce45080d4a6e94d8e459c8a0daa9c0c50f0b794dfe21f8466a6fb162428985c0a07f049c81f53798176170a755c68f1d554dde0658536a6eb044c0b953738aa21a0a9b8c7b90b1d4d9e10285ca8f5b1eb41ab4d198d2634629b2c50f09814d8622a9264a6bb1ff43d28606a6b314642e4535787764b2a9aac3b91db14d4e3188706a5af115496b8356a6a3049c5004f8382ca3e0a618c68d18614c069808d92a69f36ec29e8d84a69b143c2e1534b803e20ba99fc53309e14cf634586910d1a326299cc6910d1e30fa875d0eb09e54cce21e84c0a6631a2c9604ed39da64812953d2a70b1d4aae29c866125554cbe28a8484a5574aac2b844c5887a13123dac7b50f794cb63458691193943be877836ea65718ac63253298406172a59ec62d16790cd619a82a4a64f0f9c1e353258a3a1722991c5a10a9215ac448931f887a4c6e02a8466a63315242d0856a9ac71a2c3468d62a62f013427a53158c4a33da3eec0e10fb94c4e08d8890a61f189c630530d84062372984c5a10a92015c983c0530ae1422684486568dcb1b9435153018c522daa97ac6310646195a979d26b25494bc63158be4a5bb466c57952d98a76366a969cb810c5a36fa95fc4590ab94a6631986930d813a3e1a78e8ea51318943148b7ca4f7049c4a8526984061d8a92ec12513b5490681f8564a44b11e491286a48f3f1e7c3fa52258ffa1e9430252018c4a48028fdc34f0d361b7a589c62d16254096664862d16612da65b490250c5a3622812c62916d32d9c3128b688f5f1efc3d787a70d2a14ec8124a57a3f6189452b51fba3f62bca90cc1271339485e07f8152a217442c9064a578c5a295a900c629167147fe31291fb8c52294a8e0c091039d46f61a38706a36f18943148b94a35b46b48d9cb130c5a309a0d6c349035946b631286291621469628c91a18c62195a8cfc04f01513f561a783689ab711247ea4b5da33e356c316862b16b9356e5c9862f1ab5467e31386250c522d6a8cdc12b12a1466602780a2a32734f43158d88a323189c3128d3a9d170c8c176495192a23a2a3b1c3e70ec5463e31386251aa5449e8938af2a283450467a518d8c4e18946ae518b8c4e189465d51818d1e337a8bbc44b0be5409e0958951204d45be26091698a0a144432b515b825620ea8abcbed0c4e) (q (ReplayFast.packedGroup 6 0x37dc1094f5f8a1e1e8236cc47501aa056c7a5840101aa002c2e386d9208d399e77385a503de15b42a681708db3074c1078735277200c473344758b4a11d2005c00b0db21034a71481f848a1d1a2c2c1f10742161440f4945a8420c9236cc5a50d9e1a1406a815b03861b6435f482b9ec205fc8594475822e15b2005c1f31dde071c0e185a5001653e42b6400b8e36015436781f30d0a16949cf882b01aa056c0e186d9083a10b41e98401128a171c07e8107244642cc005817f1ec1002e06a80812166017c0ea82110e6e1ce4715935b02ae3d7c23a911f22220bf40054f5f9c923d7a36cd3c90db13a860f783f11d42396a72cc1071cb120ae36785a501aa056c0e194fb0e361b6477184010b8e53f438d81c3012207cc20094e5031620aaa7ec05503860504083882b81aa3d84859803103aa05fc4158210a9f71e3c0e381c329f3045c82341779dce16940d2819d0ada0ee40f7811302ed4cce2829332a73f07cc88ec6cf207d2ba600a8ae8a22f0d541e650c583d606da861c1ef02e93a8606088610b89056e0f986cf0b4a056c07985e0825f03fc0974ae98052119a39dc02b00521cea097c1d502f6071c01c812f04211cee1b1843e82b707cc36785a5243e056c744871b15d1056e2d286cf03e6487c0bc84010b8e445c0e982110e761d742f08ea11dca06242da815b078614240328401068e109c78490c521860be4196511783e61b3c2d2921f1d423b940c4817902b60f0c8574ea18b4a1b3c0f9921f0bc20d1c1e18509084e07c488b85490b89056e2d286cf03e6487c0a685e115d207541e184010b8e084439b873326b63a840ad85751dde159c0f8814b222f07c4284911709b2447288bc1f10a12445c88ec59d0b893a862d286cf243e05342f08ae90ace0f0c2848065070e0d1c218842707aa07c4148871b273e389417b8ea109b2445e991921a9d43017c2ce85c50aea055c08191171d42447290fc0770bc12ba61e1819e95332ba44d382051531079e0f7921e821f043c0f35257808e495aa7bc17502e602dc00a807ea9eb53d41028203134153d64f781ff152128c65188cf113f207fc54f4a31a9ea2bbc0fe8a30a9eb081410189aca9e713f42e4439180be01841c854f187aa0ce417654ef8fde0a92a76c3d507864eb2a75c4b31d3153a60c594e7820e05caa72d013229a538e0e381c3212e1c6c88d54e1835e2d5aa6fc1650345537609e83849b8b03746e28074a9b71b9c93254d980ae099aa6bd435005a04cc1bf54d5824a1592225c67d0b3a112c9b252d5a5aa1b12a69c3eb19091e2e3c58604a9a345a4320861ca9971af42b654c7842a2a561f9842695030f4ca6344f795ce2a54a6587f70ec218b452884f714d62a04559c24b27952a06a6587f715da18ac559862d14a213dc53583d5068e1dd448b8fb305da027415394d1076e2a041f58e1ea9a30f543668d0f08520f6c4a192110a56533e3188fa889ef0f541a386cd077a097c97c84f70852397c0f1831707fd53363168a50a9974a9457654c987624abaa63c3b11cbd53161ea83410d9a10b2947c6ab251d530e02b94608db710dc02186daa73f03cc03281f1273d0c560468315019d530608081d303654eee15f82bb048e187220dc41b08221afa97dc0ed0a0a13740518019097d26164c28780a22705fc85f4fb9a32a0e2c8e64ec9a2260fe2485d2a90ecd23564b488b191624b62000c001216121d61ee886e90ab0d547dc40c781ca102a000c001018e215446a8e3b1215215606389170d121a943ff87bf0fea483c994885512d221d2063c0c701861a7c2e14e618c3e0a9c75a49858eea21ba000c001256124fe28c91bc91c704ac946486f86a20f32415ce6100e500068588673000220ac43788c98b5215aa437c01f1252031c05a8537121e18bc4418fa9106318c4195482b8cca4bec00f85210b52246c3168ec91105209e92892c880031a2448b806700ca006c0088001119220ac471882690571a2403380650036004486c81f302920672000c91710de24fc2ba84010d12019c032801b0022261441581a3028e20c486c801f212e3e54866812b000120ae34f83c3105638ec424509983e643624c2c1f30d12436249fc91710de1a240338065003600440bc88e3828e1a949dd924290df24fc838869f130a21bc09588e2a0e3006c008814884130f0c0d1400181b6075410487371c564d6c039800102ad264e095856491c7238c4c980c5018601ac03483ff07f20fac3af90712132483c3008f6ca1ff1a7c1d990fea97f19fc33883aaa97b0d4436f4917803e245aa5dc5a10d7d52e61aa83dd071952de15382eca967028c17a433f876a0dfa137c231067e09ba711c2ff1c454fae0bd94b2a5f30f4c9f550678c36419a70ac0d71c29061e0838186a1cf018497c447b83a6439a156c2ad08f552d616f8266a9670754a2f4fed9fda0fe281fc5a50bc1210e4218351207d52c60fe928492cb0f5c4b254af8a7e52b60d7858ea95704ac1fc54a987ae1afaa53d2750cad119602a8464a94b05dca51c35d06fd528603e80cea93f4b1c93cd27907f152762ec8656a937046c3c754999d7a1a8aa4bc351292b048c960549385320bd2a48c31122094a1629e81250abe4a149634e459c8a4b62a47c1650341523684b8f9502fa43323cbcf61223e440c3cb90b2a917022404784f2a913) (ReplayFast.packedGroup 6 0x6cc43b551587c233daa89c3e11991543ea85950f0c5a544664983dd19f1543e316950d87c20fac622550baa162c641f58b40aa170f841ee8b2a8afb15f42c08240aa1349741ee89f8a4bb49744f35401a8565002621c3eb1885541e2f28608aa0b333c54e812b179d540e5ca95018c562d7aa7fd03514352c2ea198ef4937326e45858a4d024e290a585c123024a2c2a4dcc9b9132e04ac4d754fd8366413aa7dc0e512a953e692286daa9cb03844aa54e3809a05226fad22705e52b160288df48bbb177440149a7934e2b140938a6e8b2f07ac2cb92fea4bb0f844ee5035a06a497453a516b8c5a11648b554bb8b8211fc06754b581e639d2a47cc7307ba3342a33cc7b07ba337a68cc6951a31517e316862b16855066686862b1a5d4fde77181448b2b4eac1c044df89be16547af53df84064b1a9cfc0bd0166218c11453958a7a04942af485ba41a4a0490445fd8112023442d420f8bfa083a9c2c02100260502913c0130046489a999c6cd1dc5495643080210026050a913c33d04cd45d6047808909e1438633e916688ff1aac06080bd011e11fa830c089011a1adc1795049859a0b248304e4586a239127d8cfb1206d3f867f090e1038a412243ec4ff10f93f660d481ab266d08267ec820885570aac4425167811e023431151138386082a87bc3d51d610d8e015802906c543b60148555218a3a62872c2f301d6028a85dc3d704be0bb2821c3e127be4b6280cc353023e0daa7f4c3e1130a4b627ebc6b90d6617827e9d3f70fa53efe0778f229f17218c1484f358fa23cd432f85fa846f08c411b83689f1318ac5064f858c562faa273c4e71d2d3dfe2f291fa9efb0774a2f4f79843e4ea27bbc19d0546067a7b9cf731a252a8e1dd948e93fb27f45ea8123154537d63428df49ee704ac5564f698c56342a7adc9d904a228d2750cac9024e29ca739c62b1ac139b63158c669ccf18ac55c4e59877a4eb2724cf690f01390e1ee9209080a38ce1538e8a9c431a141d383ab03da511470381709c231c6c74c4df7802e384264ac0dd1d45268602680a8928b06bc64a484d81de0892425c11b1dc920f680c802c903b017402f80631ea520164a28ea28eb7151ca26473b8d0a1aaca5d47398d7a0bc239ad459087a0022390c5471dca15ac02a8e588e233b9c2d2848180aa15aa0eac3eb06aa0f2a0d9c4810366075237fc2d101ae49522c2c3b31cbd141e2978e728903071c0ea441d8ce65062001c5030005104e283848886f3483c3dc93850d810cce2d485728427084c0e281c11fd1084e7eb81c721d908261048fbe841f3f0c82381c320b5082682a81c3208507567f281c11fa506ce0e290e882b725f444f8251119904be01d82d109023852057c7410dfd002e06a815b015e06cc0f98e6d0b4a1a144bb800a815b1ce43ad400b81aa056c05781b3012a002c1bc8212812b3e540bf90cc801702b40d980af0b4a1b3c0f9812f0bc2002c06a815b0b8e1a14200803b012a0b340f98e6d02f2015435f841d07a6050438d8027105651bc0e982091f09025606a884b109a025472186fd0e72083c0eb81d5219d02b60d980af001603540ad84010b8e0c3405681f3025e06cc0bc86cf00aa0de421883d306650de609781b302f201541bc83338282009ca6c430d9f1a05fc86440ad815a084e8898f7a815b035421988050dfa02b439c820e841300c441e90cc836703540ad81b3068e08243808008841307cc06a815b001604bc05786850b4a1b3c1a380551dc625dc10982090282265c01394d9012245c2109c5a50d0a25dc3678ee30d7e07cc06a815b001604bc05784010b8e084c39b8735277206cc20987331c561c6c186834700aa161420683c306651b6603184770f850cce38a80d50282265c01394b505aa0cca2c2c1a3084e05040138746897b009c0a0430d868e00ec04a82c508660204864830d103a3d6c7c58f890e2a040c21c86d11efd104e2d286cf03e6488c2f0440f8206055a0d9c5a50d9e07cc09785e1243616b4005859b081e26844d686950d56162c20085c701aa084c39a87210e6e4d6c057805502363b8c0a0899901fa0fe43af920f0d8a075c1f581b302aa42ca207c1f301aa02bc0ad8208866742ec8ba90f7097a459a186c03b00e102be2d286cf03e604bc2f0856700aa002c06a815b0802171c3428067020e07bc36c82130e6e1cd49ca8e2b2772104c2078333011e136490d843d28c24ccc2d685f11c6650cc34183a1084e0c34057440f820e01540c58e5707620502199c5a503de159c199814b0b390cce36785a50bc2041c02a840f08560f4c0a0842703de019c28485c502ca0fd419980ae881f1b3c2d285e1082607bc0838e0f00ce14242b380550d0a1c441e983d5081e05042c2881f1bee38841f8831f063638cc39d8575005a08ec724881d1cce3de240ec03b0866207404a4e679ee63df49138f769c431b3c0f780670bc21424067946727b937de059829102ca3a82388c6cf0e1f169487244138d561ac490d8009131e1c4420984308db31b3c0f981ef020e17840bc81710b5a486c36c80b10e22002236cc10700aa382a23ac245057504be06a815b03e605dc0978e67248504be06a815b00161b642ad85c7080204bc6fb81f302ee084c39b870f1c4211d27a6c3b71ddd11d623a8e671e9937de2e3840101aa1b6401c800b0302)))) (q (q (ReplayFast.packedGroup 6 0x18ac3138edb273150fe92485889db73b6c5368c1b17920f847838c250e521a4c3754edba88a3b6c54b83e1276250fc578544599d60f849d88dd1287f1dec34995a89db750b467a8edb1d6a0a9c3108631065633daa16cf071d724ec2a0bc6bd11221324991957aa7a72f248ec89d2a7630f8443753998c5633e457b8dd71856080c1fc87670e5e1efc966d2cd039d4a6e67b8dd5146a5454614835125354e0640492f307c233aa336c6750cda19ec3409526a54743142ce5257822a06f2912c53f0aed47de1f583c698f71a443458c7aa3c304d409d802c8a07074c28151d9840a2f32876c6950d8112be25790eca2271a34a83422b83ca08aa0bbc21f02ed4376366957c84cb0f5c1324fa78b524ec2711c18924ad08f611e94d89c130704a60431580d20c526fec3b9298d1c462a3871089cf03b427347d5904650b23c9d2c3282d1e461b0944489fb13f49cc47898d1e489204bc68d012d1d3600a8dfc86271aac18947458d161e22222c43b088a15c2385c4830e1613c2369c0e91d2d166e2cd93808a4b014c951450381aa444a187c30f1e61103e0a0814500aa4c620fdc1d9081d039e10a842680eb01d4073901280eb08c402d93490dda0c2401d80751f2a1bfc15091b881cf08c402d874d0f26180470491d501ce42148f040e78462016c3a687930c0238248ea805121ba3aa43ac87910e8a0c242818063087250fc3ea8f952372039c3f780e51c4614947d386d303f6453286ec60110d54216028843d09c2119a7d3d247031a425c866803f01fe1b523eac601210a1d343c987d505423e5241ac67310693e8e7d38fa323ed11f623e91d89f6f3edc0ff820515353ede86e89f4985b28cc31689c0983f04f47724bf19f6e4b425e6d2d914e34f4c95249d7985a275c5e68bf1183e080c5384c3382be066a34ec3dd0d39309e0a8955896271fdc3ba911693af309c4eb83c3185a07cc6878b12985b30cc5f88c2d183d275e6198bf1183e29c44eb81ff185b209c61655cfa4a206e22bcc5390af2550aaa2c1e52a89573610188d48d3b0d5434e55cb83fa4b62ae4c3dd222e070478d556b824a1b9e37392b4986b1a14ab54bf1986a14bc5f851b3835e0f84aca4c358d9630d432b833d236530d63188c33065630d28fec5e50c093e8e7d191fc9d630f543668eb0ab8f118c2348051246d57166e781af16012cf63128b3cab87075c40455c199a204ac54f55bf896638442ab814300aa013449755bd87760ecc0a2436386c639daaddc35106d956e6a9682a4ab6f06bc0fe83dd258e3ae488b4b4f8c4a2d3aadac1af222d56ce0e088b4ab63086cad1555d87b65572ad7c3550fd556b6a9c867d29d556ae0d38fe8ab53204c36255a787c20f1aad2c5270c45568e1a28430ab4305fc79e559f8246049c547559daa9617cc93980170281566e2a484b31c2215c2accc51b25e5565e36783c4a7b31a349ec5595a586564e40692cf8eea1eec967554d8a1e55323ecd09b211640cc7a5905b0fb241da164c09105922212ac8c017004e050a73cc0b91cf12ffe5ee8bd308ba2f5250ac0551c4d269e4d38a15024a04ac4ea4a15942a048c5ff558f81d2029aac6c0511c4d3c4627a85a31e2213baac5c3bf110d56261ee83eb1961561e28284be90fb021c43e5585816602f4114558384ee4b2aa90d521219556061dd827907e250722cac3c10b4a04f42b686810a9615342ca557f8c56189c6f4557d87aa1ceaabdc71b25c155e60749577809a028aabaca31044e4532ab9c3e1187d55c6317862b16f940ae31182f30a2240aaab7c02b05760b0418c8602aadb1b2c909556b8d9624f2ab4c261210d559e1ee956583fa3c6aab1c6a90d7d38de3218e36aac30f5ca1a8382884311842104ef787a63bdaa64c3d31502014ca6443b586b20ed409c83809fdb07f40918fecaabf0d641da8ed8aabb0a9c1e5555b83fa3f1aaacc6a703061c7c3ff555786b20ed496555558d1a1a2c6e4555387ae097c2c2555185de0bd435e906709e14f3e1e9835915020ec49e78428aa9f13d4278954d887a3c42aa5c02900320502aa4c125024e29aa5fcd547157e048c5fc5547824a049c534442b8d7a10aa9c0c1eb2701551692585c2aa8719cc34083a89f473e9c2498fa2812b02548a65541869e5252a9fc12b258a1592a9ec6ab0b4652a634394a8a7874f0c1fd553b8976187293ec3eb06aa054493e55398966188a132c265027e0e0aa9bc4ed2a6b228427955098cfe19c41d34f3b863e3cea92ed25d07d65422a99c38b04dd1d061e994c882ab05549908ea280eb124403a46f5846200d403a82570e821bd2a98c06b019e00949244e0989f6123470454a78d9a529aa97c3bb084d54b618d827aaa570c7413d8485070e15d40ae55298dda3a8aa93c2450585549617f832caa4716942b85521850e109aa21ce772491145618f90510a2a0094067539b8222510a3e1c1d705fa1f0a181c08506064e6a767c43f1d9d037e0f7817080eb037c03a551f858e0ca28fcc0e50612124400146d98db21d523f8cedb10dd149607284fd0a4a1fc41944fa79f4e3e8424891f89f4f12342478fa6aa3b0df495780530285546e5048ab51a9a34eca588cbaaa3318ac5fa5517aa2e26fc3178a08a76718b49d955178c5a18ac4db49b9aa2e26e285dc33d21751e7e964879f2a0d545e3168fac90ef) (q (ReplayFast.packedGroup 6 0x26ac09589d888db4f045d24399824653fa19dd277067509061208f82872f0f8432d9472867754141fc8bce860f1a343cf42b3a5024832116c3dd222d06de1f083dd1511035e10192d880fb16dc31e869f0a9e1af403e81650b12035c23692e081af16e42db869f0d761ac474394428137284c3128a1680fb0f5c31e85ad1db616e42db82b300fa153c35e833b01ae08b43f781b725c2231c1838cfd0c4a1f8c04d80190976259c7d18d0881370b8c1eb863d0b5a3b6c2dc854f0d7a522435d9365072e51c430f809b1c6d0e5e9b286b70be23eec0168657013650ba0dbc5b90b6e18f42a78307036d08b631e80d70b6e16b4159807d0a9e0f5c1ea86bd060e0e5c11692a2872f089c0a28fb7041e2a349c08aba860f1a7c014816b287d035e35e84af0b5a0f5c31e8edb0b7216dc19d83d5044e0acc0a2869f00fa153c2c582c52492162474492e129d63f141cb839901ae083c17182eb118e027426e94bb064218c41838a3106563dbc5f04307a0b644d48ac85f90ef9035e18384dd01ad0c1e5578a8b155a26745e640d7844e0514183905b22be43cc8a191531fe2269c031847705fa076c01c80d700790c1e1138a990dfa422c83b909b208e428c07084a7060e075c04186d88dfb1bf4704911f22223f7ca2882fd00721fb237ec7270e4a1d7437e8df9202e129c8034fc5844e05148a6911b212e38240e08725133a1bf426e8df9202513763f784dd118e3e8a7dbcd5d1aae2ae469f8cbf17e6342c22c91d72651359e3128d669edf3dbc1fc95050256363c6c28d931b2e1a4c319820320853dbe3af8767241e1efc7b7932919f633fc94c8d029edf37646ee92991bc13ba655d8ea7a33635026efce8d2761376e60d8a6d04062f2267ecfad1aba34ec4a88bec98bf04ac4f64c479f8a33b23b7c1f31c8918f6159854f07ae317c67e8c470ede16b46ed86250c7a321c6ef8bb08c7b0f5c1598cfd188e1dbc62f85ad1bb6189431e83e110122ee231ec54f0c7a2a146efd4eb07c2069c9d8877b10261e4a31ec54f040618f463795ab29d5376e6368a831766321431ec12b0c791dbe6238cfd07ae0b142ba8ddb1bbe18942d68969101a203c40987610ede1e1c7748c1b2b9a29b26efc57507ae0b147db89d69bb733f462f854f1bb653aa623ccfd18be0f542a78ddf188e29dc54b86251bb653ac54d4ddf99fa317c1ea83d70a9e2f245d286251bb653ac4eb4c4799fa317c159854f07aa311ca758ddf069e3a9c312939919993a9e1a785812536499a6efcc450c4a3122623ccfd07aa0acc6ed8c3d02560d4462386932582312a6edc1a707d64f043bd8813253933f61ea83d70566376c6688c4d153e2f440958cfd0d364f146814ddb85660f5c1ea8ddb0c4a16046c68af71856324c095928d0ec21e0420382030b5a375a6edcc5f07aa0f5c159854f0b5a377ca7581a71bb62a2453a8ea71601376e6ed8c371776431c6114ddb9bb6523c63987e91b2d376e0958f6f06a2376c6f0868d25813dbe095919b1e0e327c7b7872c9bbf275c6ef8aff193a36541a7820302560f749c14c5f87aa0f5c03e82b318be33046a08abb17ea31a4095834f07ba0dac3b08781080e080c2d68d5898bf0f541eb807d0566317c61d8cb3177e2a341a7939982560fac933c36b249b1d7c884d20f2539317e1eb807d0566442462e8ba914f604ac72282030b5a317a884c07d07ae442453195cd0b5a2faa884c575058a3ede7db8969101e204c3b787871dd13ede3af920f12d13ba61a783e71dd24424203926706d64fac07082fb1cfd0ace35e82b307ae4932159d3990b6e1af4257854f29120f5c1ea9415078a3b947db856b0b5a55ec0cb8195003a096427084d90b720cec07d82ef0566033aa0ad3990a9e50547088894a82b4e64a0a84b30b6e1af42a783d707aa15ac44885ad081e11842708935044e009c41b85b90676511404a807f01720b0c14d82eea88b0fdca0bd25d239950562db86bd095e153ca4483d71f6e15ac2d6801d04b213842dc833b05de08fc15994a105494f4e1448ebf05dd4936448924d0fc655ea9ccc6bd2646153cabd92a315d215c2926c8910a9e1a7c3ad8589020e103a19dc32f067652ea7dbc54f29123b942d691e1000300049264a2d9f6e33b457581fd145926764ce8a8b040a2a9a804c1c125b10db6804836ca7030f84404529b952e04ac664529588aa14742e891d7a52a264a31ec2031c8901f603e83d70b5a0f5431594170c7a05947d691d7253637aa8ebcfad23ae0fe43af8767241e1efc9c08a9719d64b444f95381a5be38be7178d8ca3af30ac9e98c1a8c7b0f541eb90d30c7a3dde6c68c2b1c5f466c57b463d87aa434c4048581aa1a544203ec3d70c56505c31394450b6e153c35e94890b7216b431e92e1282e12eca1f83d71db638bc31584c907aa1adc33886890b021a7c03e86570c3e146436e853705be1c2407982a5078a3ddc08d90d30d461fdc3b083f9270230aa869caf51bd6375467b95cd192101f61eb83d50c6238dc32484c908c6434c8eb8fad0efa01f47d151d786a20fe4960875f1bd633dc9079414a1a713242318c1b17fa434c5ee4edb8002475a31ec5b70b5a505c31584c90a9e0f5c1ea81a70c7a1c6c74490c50052498c9cc8edaa88b2bcc4eb8de7233636229cccfad287e16043be8f7703be200c0778fa29db7) (ReplayFast.packedGroup 6 0x3b9c36c871b0bb2139c03187210312446c8a690130386506a031c6d924361764773871b0b8e018c0cb911b0db2171c77385d92436018c0cb84e720263b9c0cb85d902f2171c2ba80d3a19a07ec9ad87370a064532062c3eb14ed018e27381790aea018c911875b07ee031406881fb1eae42e40e1870481a34d6c92287370de6140c7278f70818b03d440e8ff11f96407479e9017203607ec06d84ff26b620641818ffb0e124002031c1a309ce1c6c85990f322563f7c06a9223010e05e42ba875b22520fdc27f911f21ce0a34881403d80fa15d41eb83d50d7a1adc16280630e223b9c36c8141126a552c013802101fa041c08480c5216600f490d807709ce48848958f611fbe196c879403d80be1b6438885e1225a16d42d98e7911c23a7c1fd8f3101a203bc7ef911f22223d8417e81dd0062135489587a1099200f427d9249225103160318ee707ae1c440a081070042009caa589350db2034c062807d07aa1af406c8e79244216d42d98f3111c20fec07785bf020a4774318869f06560f14a1591cc820b16cc77387110282041c01386d90b7e477434f83c504f6478c7ca91db23ca46548fc91b881eb076c0ec90ce81b31b6435e86b70bc2488c36c85e109ce3b9c3888141020e477434f83c52571018e06980c500fa0f5c35e86b7028a16d42d992ff01b2019c2c1811d208e428c041806301ea1784107905b25f60b8c17582e909ce429484190692116427c27f843905f208cc02180e11fb103d603192ff208e019c1ea86bd0d761ac41628e790bb2041491d8e9f07f642a406880f51e961e547e184fb211600c40ed82fd09aa00f41cc90a4823b4bfc1eb814507aa05740d79129023a07cc73c8e9f0afa0fec3ca411d80c60f5c0ae81af10664bfc0a283d50d7a1adc2f0820f25f60b8c17582e901da033c17b90f32256444488690fd01c200fc119812103ea047443e412180c606a44e389cd03ee048443e41a980c604ac08f89ed03ee21f20aecbf9142204ac4e740d980fa16d497f83d7028a03142ba83d50d7a1adc06c83f728820fec7658311070e088c17b831f0bc2083c97d862102ba1bf40d781c117f2288c89e91650c2e45820aed05b208e40cc84590ab214a020c0e9810301c2140415740d980fa16d497f85b307ae051406980c50aea0f5435e86bb0d621adc16281a90bc207cc08280d101de03a407a87950afa411c819908b01b20bf483b838b1cfe05722bec3e10afa048c62f457d978a271c9428bc081b31aec35890472066422c8548f4b1f86076c02f82fd00621354852839901b200f43e990ab09f61bec851935b0afa110ca9543998992134c3d0909e835301f497f83d7028a15d4910820f01124bec17182eb05d2139c07681a9019e0bdc344831d07321bf40e09153079244f237ed0f3216644ac888912f02f6485a344c39907be43cc859911f221a394488143df8106070408090b922a6458489a91592272017c21b803f2a650e66823909b03630f2484141a9828a0194034884f0fb1034e0d880c500fa15d41eb83d50d7a1adc16285b525fe0f7c2f080d30352289c0d786890db205141cc90468db3151c4984689a43601dc273912b1ec2083c7ef8055028203f408390b30cb71f6c38993b909a21f4a0d4c1fd024633a40d79047028a151c498871100ee0504083882a81a71af435b83df0bc201f42da92ff036203142ba83d707aa43cc04181af035606a46748a270246416c1fc914d028a1d9c2a389310e421c7c90d84e7217206148b08ff101a6196c7f68689055e0e1c1ee83f722a51a2617b82fd07f6454a32dc4ff2446457a1efc07d0b6a06c406283d707aa1af435d86b1020a03a41ef44d589aa13e401e463f83921cb439492770f724a9a1efc5b51cf20fec2ec81f325fe16cc1ef8ce913f213f60d7812324f207221efc1f307be05141cc90a91f86527c6be953f09aa113c9178d5087bf07cc3888ee7023649641ef911f035e196c6e743df9dce046c2a3893107ba527c641869f0e4d06c6062807d0aea0f5c1ea86bd0d761ac42da85b325fe2f4460c88d313b6234446781fd250a06bc60290f30e223b9c73c85d9020a050408d92591e620fec89680d101fa56dc96390b32222447c39482fd07be1ee415784f90b2103161eb83d5018a29d452f938114e503161eb807d0d1213f49c080c51dce1b62062c5b507aa1ac435d83d703620fec06280bf07ee1a7c2d981452a96151c49887112866050434185bf290d13f635e86b70b6a0f5403e81b12882088c2f083fb063e3b2c37e87250a8e24c490d86211da106c603e86b70d7a0f541eb86890dfa171c0d885e109fa151c49887111dce01dc08d8141020e0fe43af87690ec2483c3ef88010f024a9454e83e112d24ec496c8f9f0c7e433a27ec72527021b620d8c07d0b6a1ac435d86bd07aa0f5c34486fd058a07cc2ec810501de03d43c1872525b20f847f48e450efe47cc7cf91bb01062fe4907805d036213f4363478383e63b9c08d83511c8a4cc454e472595262a3cacf84dc8d132b941a885b30e4a2b2c2a389310e223b9c08d814106d6041c3b488010d121c9e2df91dc8d131a243528b008e4b40d426e46fd935a266c9c089aa8db32b8c23b84dd1591196e20387810f061d843fc8ec08c7b07f475e44dda58a22d2253c12511f911de23b8ea1024a048c60144779432))) (q (ReplayFast.packedGroup 6 0x1a4435287f70eea4f045e84153805e0f5409886bd02a5077635e884a82a7046c1c381dd02a60fac772948e83bb1a4435287ff0f7e07720fac1af19c5077677285cb198d054e34881530d4a0704589415382363b94547413186aa1a442ba82c507ba483478d86e90fee1fd4400817b01fe4fac3ba87bb0ed61e1c38987192412445c1c6840527161c343ae808503821c8c180823501c2054c15884a10b1a14f4a8f910b026106c635e86b7036217820edc511097d076673f81fa83a706bc7f441b783fa101a0d8c1f311a906a600f88d911aa24a20ccc08905dd065ea4883fa831f29c4203418b9caa21ca0b0d03529fe2b2c0918c04824306bc0ae411d856a1882082c16b0231017e008801b00ca017a069d4251c0e0504069943281eb555496040d5a89e2dfa069c43b0eb5034631289d680e706bc29e938f07f101760d7853d1f2e445a01ec1af2b2900be02e803d077600f42da86b70d7a00bc2f085b3043a01741ea80d100e605940d080d501a50366aa1831b106903560b286b704f20cbc88283a481a70fec147941c81a31b642df875a815b02fca1980d880e70f540ca940307ae01cc99a83fb1d960c6c965836129c620541774073832a05941eb86bb0d6251f4a0e9425062a0524a71881500260c3c177405d807a00bc03e83d707aa0172031c12b09b9017635b85b507ee1af42f092ff03e6017403183dd1e36447c46a95c480c701740f9806319062eec54481af223e446c31f819502563b9ca474063a7020f845438c81035e447a02ec05d189a312c53b8ba50d1620241a892c1023604ac773940e80bb01740ca8ee700c60fac71d95052135018e6748bd119a2570426e405da236473406283eb035e33a2017c07d0b6a4bfc017911b007a0eec03e803d0b6a4bfc017805d05d23f7c17290fd007605e42e383d5058a0fdc88f806321e6075c71480d5041e062c0cb82850f2d018e1ea86dc80bf05240d0405d80fa00f42da92ff005e01741dd911a80bb00f403e85b525fe00bc88885c707aa0fdc88f911b00ba1b74a28405d8aea0b1417e817900ba43cc0ca818f0332411c8598f610bfe4c847be405d83ae02b2022c25904c200b2017c02f00ba404c01e80630bb201748a681d30b6616d40bc85c700fa0f5c1ea82c501124bec17182eb05d2139c076807300ca011406782f700be538c0cf816507ee504c05691bb079246a202fc2f703a605e42ba802901fa05840cf810b01b20fdca0980ad2192017c08240ad81c20c94056821080e7068c0d2816129c5017601785d90b6616d40418063007a05e42e3807d07ae034402e807301a63fc482d92fb05c60bac17494e309ce458489e9135228603f48ac8233006a3c0c64a40d38b8e00f42da85b30bb200bc068807302f215d40e980db01a603d47e581fb0e324d6c922930b0e6e1bcc108811d200e0b947518ff6823b0f5464a84031fee405c16f827f07ee40047188ffa81eb176401e80d100da00bc2e385b50b6601cc069819d00ba018c0bc807d0aea0f5c1ea82c501124bec17182eb05d2538c27380ed003603f406782f7020a03d49ed805d0106433c8f891b1230647ac0fd8437046600d470d4105810646a48bc91c5237e432411994f903f503d606d81d3080608444028737217e4d6c0fd40d387aa05940c583f71f86426c17181b080e701b40bc807d07aa046c0808033033a019c0b2858307ea0fdc07a81c101b6034c39b8e2b00e6031480b91ef09ce123c8f540c5836e031454f40f58106457c8a981db1fe2017497d82e305d60ba427380ed019e0bdc8b0913d226a450c8ac843709fe08cc06e933681a7074c0e080db0415034601785d9007a05e42e3857501a6041407a924503f60342082c5c7007a176401780d30202020c0bc807d0aea0f5439b873326b607ec082816503220fdc79e8f9f05c60f247c341059eae3f2c97d82eb09ce436c85f90d5086e00fc368828b218103d62e3803d0bb200bc069817901ea034608281d30382082c07080d103223f2c17490c8820b3dc40c890b881eb040408d802f0bb216d4041803d02f2171c03e83d500be05340ec819d01ea041497d82eb05d2139c1dd828b07ee0f7c08e9161226a1b6c8ac411d8416083407081b7237504160d383d51fe2083c10580e1200e0b6c80083c927e6405a07ac1d90236069c0bc85c701ea3fc4107820b01c2401c16d82e5200208cc7fb40f5823605340ce81d902f2171c1ea92fb05c60bac17484e707760a2c1fb83df01ea44d4090917881eb08cc118918881a705e403e857501a607ec9ad92450e6e03d408281971e7a0b8c1758f8704663dea082cfc305c60bac841823320d103d607a80d303b2040c02f808302f204740cb905b020a0486070820a823b3cf497d82eb09ce3e947bd86db1f41041604181a7041e4bec17584e7214a41a436d909e81eb03440cb8fc305d2422a068cf3d05d23e32017c5d900c600f40bc85c70aea0b1401780d10386074c2818e290e6e00e4018935b03f6034e069818b032e3d5a069d03303223d2a068c5d90aea171c04881a702f203440fd90b90322062c7b8820f0e09034604881a702f21c4c06893b9032e0a7414b820f228610cc89a402f82f215d401780d281b31a7c9a38b0a805f0f5c0bc82c502c245340e181d31c5200bc01c8149212d018e01e817900fa0f5c1ea86bd058a) (q (ReplayFast.packedGroup 6 0xac21ccc5f1056e187a1c6c3d711490de6046885e86771af4217843104363cea197c5ef0be24782192d35924dd0c6e3428e4685f30e74a9642f7a1c25222175d0491f85036e01980db030201c203ad1e522fe478c8ed807523290a1608b871b0b2e15b213fc4f10bae13b2136c26d1aba18bc5ca426d8c5a5402121cb9f274107ee15b85f128f505a63128afc81a70d840e8407d8be20922017c6bd058a15d401780d305f205a41218aed15f60d4403e8ac91dca046c1fc875f0ec21dac3ef878104fe081410389ab1bfe2a1c34d83dd045a0e3ca5c840503f609b473f427f82360fe43b387bf0b962bb203ec0d304862bd413f87a700fa034c1218ae30a7a4afc556427f80fa034c1218ae30a7a0be41a88afb15ea179433186931601090e01780d300fa05a417c82850d7a0bac6c28243023609fa121cdbb035e090c1fc8c890ece1cbc96381fd1bfe28ba175cdbb035e156c09594ab0ebe1d9c3dc872f05d50a1603e80d305ee347c03e80d305ee0be4142812b02d2080c192831b252a353a192c24b12c611646e0431b850a0bdc17c812b02d2080c069807d0d6e0cf46e0845913261ec436b87310f8a073c2e880910a32056217bc16904060bdc36b922a85ef0a1417c812b11690a160b4820301a601f41428d7b035e034c0b482f91fd2365a142c16901a601f417c86bd050a0bda18ac62b1a9d0bde10182f7035e320477283dd0236003217bcee5023650b41218c9e850b05a4069807d05f21af46ff8285144a212c17b428582460fe43b08284848f048c17b416980fa0f540698ce701a60f5418a8ccf0a8e1af42b580d307aa33dc18a8ccf0c5632fc3128cff0a8e1adc54e81af120a242403e82f9089e118422f831b067a195c29585332446486c310861d048e0ad4338802d019e05a42c4431b99f617941a88903120e18c468186930faa0de4406880f0f9e1dd43f592cf0f9217ec9e085450a86181c129826e862b0f540698a9d035e156c1eb929f06761ef2120c203035e0902188c1af04590c3e5e281af14bd0be606983d70d6e01f401783d5179e29cc6108203182e06bc17c43038d7a553a17ccc1718420be496787810f8a203420485cd0646146432b86310d8e30da17cc3e1186d0bde93c93de84874a34121822c85d73c1c6dd934f0b1d09fe7728d8484830f743b9822c824348f43ad40d381a604843b6420d94f618ac54141f7988a18ac61d41dd82ca0eec77a41d99c2a4d8c9d241b38a8e3b943ad91e1087615aa0acd5510cad054e0a9878481a700bc03e83d70242076460880d317f605643d488b482b31af41eb807d005e04840ac81d901a606cc6088bfb035e1ee4752849b03ba1fdc39581cd012213442798bea836730445fd853d035e113c2b193710f51034e0ac802f00fa0f5c0ec8c11035e0f545e381b30d7a1aec35885471dca15ac06992cf0fee07769648c1c81a722fc48b83db07ba034c5d841d982b201f41eb83d503b208445e241d982b20f5c1ea8121035e076410181dd178222d4941929e83bb0f541eb812102b206cc0ec82031156229c35e86bb0d62151c772856b03ba0f6c0698ba507d62f42069c13b0a8e1a7c3ad80d3087619fc12091e083bb0f541eb8159007a2f420ecd2c70e5a1ca43fc87b9035e3b0c2c741b382b200bc03e83d707aa04840d989cf13a2271c0d78f070e621f3499441b382b200bc03e83d707aa04840d98bc7182207f4963872f0f0a4b6461141b397e205661eb802f14d60f5452f8575058a056452e83dd06aa483478d86e90fee200410282070eea1e1c9049117080a0be40ec415987ae00bc53592ef07ae00bc53583d514be08144cc86bd02b237fc532415987ae01f45348121116a1e9c3ff92c914dd04c63bb84590f5904860ee802f00fa0f5c10683d505ca04c4113830302b2048487981ff0406271a0acc3d707aa297c0fb8998826305640f9813082b30bdc03e82e507ae08341ea811b02b20eec88d925b035e0b8c5e291af07923f1a0acc20d07ae00bc9778a6a826301f417b83bb061e05940bc820d07ae07740988575062205645328a6114d214f413f8a6c82b30b140d981c105c60bac857910721f203fc0ac803f046639c2188c2f702ca046c1dd819b00fa0c3c0bc83d7041a0f540988575216a43a407f81590e261c3418883db062a06bc7e38bc4862b08341eb83d51f8e297a188d0b501fe43a408d9145074a0f24140913b22620b8c01f94fd02590c3e92b92ff03d23b62181cbfb2a92274217bc02f07ae08341ea8131176229741088ba485cb07ac97f42afa86600b42f88e06853b189c5f6420d841a01f41ea829d0ab604ac94d8a930a7a09fc545429d83ba0f54106807d0262567c6648c3d13da2a3c66281af0c4a33340b2835107761a9c3fb87750f7621bc1e883db054e51f4311828b89361642142c7c526cd083603e820d02564e045578ae50a7a2bdc13fce41257d083635e811b1dca08349c08aca841b0834108c20325dd083635e811b1dca00bc03e820d042235d40d78ac0842300bc03e835102562b6c35387f70dae0d5c82685f915cd0836017807d042204ac56d853d0b1e08343de4211805e1af408d8ee51bbe361a106c7f90d4d082e4c2840683ef1a9c102925082a71efc994413180fa0f5409883d702a607dc5498a5f0a7a442c74785f7152d07de0958bc5035e) (ReplayFast.packedGroup 6 0x72400581cc92132abc69786910d9a345435287f70c561d8436b8d0d11c62f8c9478d21094714f4251490587a63962032c21f00c9235e45288d71212316a46bc8a518b6315448285a50d0a315431686251636235c62b4905920a29e462886cd254a1fdc31586250c5a1d846278c57163652ac2d386a929522e9a487c6cb12252296452890f122a20245578cb11f5634a248ac90f114a20243658d2f19623c6c0f9862b1a1a244e29789118b4e1782487c8a51012316a484cc55120b314c95287f5241e1a2c411862d24da18c458d85191f51240e15394f091db189469b48e187d6442246cc5a511af1aa44bb48cf867253bc7d948c782564b0242bc6cf10ad22b635488a78b4e52a2452c8a52b1230e2452c3dd07c2316a1a5c34b250d226e29c949a910718b44da487d82461db242fc3c321ed2176399856c899f02e491644cd8176032c11144cb899e217426684cb201521768e884d3201d133e80891df099e474a186c30d2285213e078807e90931c8c90c483dab220e0a1bcc0eb014d000600083788867000421944098002102221cc001087110de00084368677000419d432f80020cba0d9c00103650abe00082ae8a4b0004292404580020112417c00123c102b600080ac835b00040d6482b800256922cac0010b2920a60009560903b000471b45158002145240cc00126bd20560008ece901f0004a6147f980023cea3f6c00116151f6e00094ba8fb30004a5347cf8002535a3e6c00128c11f2600094348a53000429447c7800250ca3e2c00127551eb600088d68f5300044a147a180023cc23cfc0011e111e5e0008e9e8f2b000474a47838002389239bc00124e9033e00080ce805b000401647338002482a396cf691a591c9e14a86568e4b18ac4fd4723825604944e4472182563b221e6c45d07991c663178b4a88bb18ac22e43cd879a341a006c1fd02460032389c68f0a761a843fb86d72b5e17d493246fd8c5a2c1a32dcd2d0c2f18b45a844758a4e11d22e6c5a70a5e178486880e9204609fc00c93108a4f18b45a74521835e4e5476a9116894756bc2fa835688bb1894684444b8c4a34d21e6c6271a5509ae1ed83cc82ef0f542184155ab8e49ba0a3cd13279a34b2061c5a110c2112c05ac0010a4d01a600093e480cf117465140658786109a02fc13d1121007e22f88c8803b03740aa401b820e05c2008d39b02e1000605a8347216205dc00d801100be00040a0826b003e4ac2000c05f02ee000405a806900ca004400e806701860a9437e826707aa128a033c5cd0169017e0bb87250022006c0a4806700ca017ca46884f028d05de0008177016a0f4c1de86cf0862148434385de82ef02d41e9800102ee128e05a85210dce4dea0bbc0b5077a128c0008617122e02d428c92f903e617443e387f90f8a1b5c96486a1123e25c449d8659257d01ae2d393e8800301ac000865b2162007e7738065016a05dc2d28713016a01a4032801f2696398c489871911b20edc15289290496501238cc68f0e451c4e05a86cf0a423b8a32dc06b0002169405a86cf0a42006c00885e1043e382a061c0b500360044414400180021c94858400180d6030c958800122da196a373c6cd0635030e858801f023601a403282a504961c8446c920d0fee1d848468e630946030a035d0b10e4a1c6408d806b003e2444373891280d742c43928719023641c4035891121fe4a5c48d88d90d221a8431586250fee243c49186d724de22d448a406b80d601943894725816a007c1e183b7077a4d2c46c88ad0d221c8eaa0885c8e33019c03281a10e311c8605a806900ce432c1ed880912511c66035806700ca52344178713a52e3e8a000c00104d51c16247915c894702d403480650672128a37ec0b500ce019410f81a28de71a043c746e98b3e3b5a36dc5a11dfd06a635a86568187246c31693fc816b02d400f891e816b42c405a801f123502d637487050de606a41d992c90fee179434680b5003e1bf4315890e816b1b6c06180b500ce01944a7822324851c1636d80c3016a019c032801b0022088c0a092428dfb007c46c88c90a7256ba379c5e525921fdc3e8844f0bf618b412581a9076620043c387f70eea007c47688d911060f5c72146e9a6961b6e0d483bb003e24940d486db003e236400f891b0dd2189485046e98d2223b435187f70eea442c30583dd24121b94a728f1a8db70f0473146bba2720e2c85c4001827a0002251c25f0549051e0358069003600440a388492126128c83746b39f724332331c6cb295106a60d486628d131a041bf41a9a80607cc0d488ec8cc7019c03281a3012a4d2a32dc06700ca066c7a1934a8c7f17949ae45cd8786173230bc89b12f1175e1e195b08b670f4c09e83bf255e173445d85b28b9b019403381a08b6704f44a986810ada16a41df878f07a616ca23acd2b0c522d2a18cc61d0c460c6423a45c7862e19b22d9d3a9275a086ca178e25237907761b081dc8afb15f47d845978b2e07140e190588b2f3f0c0e08fee8b1b2ffc5fe845517d915f67f081c703823f3a2b1c6b30d7610c22aac2c71fe515164c9812b06d9140e04080871fb513ee0d7938c89ab02f41fd44d18d1e31ea250c5a50ae510e69b9883c886f47842b744338d561a0c204c5570aaa00b2201c1e50bc10f7e2758e96860314d432b42b184ee0a9211ac2350602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a744e943e58d421fdc3ba849d117a3e0c31283e513e512763508627067a1ff43d2849d0bd617b413482a50fde0bbc153885b1d0517b636586090c0e11e43188bb717cd12765e5956713a90e2e31289a515a21a7454b43838d961a843fa876b0ffa1e943fb876113ae28cc45e8f3b14723cc423c862b141647f41b8c52f2341054619e82c506ca097c85d83d70e120bd43f78a55044e05447ab9135228644e47b882fb1bf617b478a4151867a0f5c85d870904be23dc0b98a5505ea1fbc11382c51eae44d48a191391ee242e417d838b02a23f1c402415194aa089c12f83d711ee05cc26886a10fee42ec19e83650e12127417a87ef0d7617f4152815101221cac8918f57039d05461eb82f50fde06fc47b8173224a3fac1b883830236054413889ac82a339043238acf02a2309c86f863314612b3e5678ad929ea429a720c3d70636449235dc2271c8228ac35d8fc69c8318946794a5584be0cf41eb82f50d96169461a83f70012390452a449d85ea1fbc1628fb7044e28b489a914322723dc417d8dfb01ba12727dbcc3527aa0fdc33346f5a26a458c8a6828d054644e47b886f5092612448ac93f522bd28ce5798a33105a275a51ccaf9024628e279dcad50246287a78ccf3b21f63c646754ed98d023b627d8c6ab25150c0636583009f571a549124f6f8d623dba585c6cf161501ae354806a9f4f14bc917422b81ee08aa281c0830a053e962a58fa685bb1ac417a82dd05e53e860418fd88dff0bec37f4f87a056187a137c06104dd3e0e348954085930c8c1644f7d876e54827b9c5a32b351f0e07087c29edf1adc9fb480581ba201240fd303103d000e18480029ed317b412b4f619f5a18946004f57945a189479d90fb1e32311a79dca97134a08145734f3182462b5434e8a9a9e1301348754f0793c2048c5414f0380aa38e276ed4e702e60d7476e4ee3813e55a2749c09d1d252c6e00c809f00aa43aa51fca3f15fe3274ab38d0089ab120c00443718d020dc477144c195822c6c26042658d0e09949bf43818d0215342a587c5070102fe05f84d49dff4a041e84ef784c601541c24ee39f4e3b6276dc9630f8a0e1276cc35b12c610843e44ed187821f247684ed58a9601a2768c7cf004e01a2767c6b705d93b2609e8ee69d8705cca73854d0f1d3b0613181391ded3af629d8e8e915b0f5419c88ac9d4707fc2e84dc585f637123f9c2fb0fe53a8645a92b51b393a7e3158c689d2b4f2c3b48801191b1a94348868d19193a1e00b82592965341e1ea8d0729e139fe0a28fad212d362696e8d8888db28cc31489be861f0c3c2364e718d020d749ff4e638c5a542a72cce59164a18945934e598c5218b4647483d86b620f272ac12b2481394607482f09c8f2b0444848759dce146eaa5899c87cb42f40e0887487c7483440087870ffe1efc348929304060f8c1f28fc90ba2147c28d936e9c8352a485d9431001138fe2d4933e9c6f151c2d4801f105e3b92718c5470b42167452f85b91d0d38ae6228c85192647644f04c3998722e1a714c409036a3a62712cd0705d9386e05c942e9c2b2c943148c8e9c1b041c06f4e0ba816050a704c09d09e137e62a98a98867f0d6409e833e882f1ccc6ef440d881a105a6efc82f0f1d35d61ec8c349a7714d42968e5a978f0f845e3493b821e24ea698c16307492a6634f948494572a640fe8203145534ae9bb92b69a0f46641784cfd9f2a425c0c0914c8a5714cc29580ce992b02ec065822898f749cca0547198e32341a62fcb970c5e357a62dcab50c5e294a62acb670c5e34ea629cb390c5e32ea628c3592a3a313e9399424987318bc6a94c1d8c5e35125ffca7104fd2fe68cd8a96974b18ac6a34b9f8b3e1afa59ec09105e1272628589c89637143c5604b13a776188207cc537100603e42134b0b843e40fa560c5490b4229e695181090b3929c605b937894bf1a1435585490d05288e240802c942f011c2b84a11aafe357a4fdc04d05e9258e09f896293a316a44e7856d0ad6117c41749cf8b52152c399882f08c215ca4e6c5c303d616724e4c535019d26d6276958d09e1269e29680ce890312042b6499d8e22119c36c499b86a2092c71f4943967a250a4a7c549129d26663168b40930b07c40674979821206f217ec2fd1b8a06124b8d3c328b1259e35482ae92c704dc016434584420edc1a2842692a70d84a40494f8d0a1aac9848e0c92874e8c59c493b820e083a49ac10707551e463c894568abf0fcc067436d8a7604ac1b6855e876b098c1da4929a1024bd49f149258442568a491c733003d22b61e188568c2f229469c8d2d18b206c455688ad0c2e247e1f5929d035e564a456c8a51a7234b462c81b1155a344c4568be11a720fac689924d11c522b61f58355115a347c3668365123e1b34a9e8f688c2f347c86e861680173b9c36c811b001522b634b853d25aa179469847638a7a4e441fc41b1914a316469c8caf0362349cae68aac836322946578c591a5a34e44568be10ec61a142d2862b0c4a342c69a852f03623b5a3b1cf730ec618ac0f9890f1a1522b64528d2d0d9618ac312862d1a1634d44568b50923f18b4a2f928f160d246e2e5891787b624560f994c491af087c48748a5914a38ec46b4909a53e56cc2e548a591ae229469789090d0a1b3431586250c5a343469b8b530b52244e1ea95628017) (q (ReplayFast.packedGroup 6 0x374a1c4d141023f047c34886070d4620043c38389121e07cc20386250b010e2630386910d461fd490787f70eea18942c08f1b0b9a080c6eb83892411173671d8af68713183c84043438b52307a14ec5471191047e5ae829d0d220e2435188010f0e1fd490787f70f761b5c1a1859f023e189c31291251a9a357c46e90810c1a56cc752411f82a20a7408f83431d92464214ec6910d461fdc3b0829d2322189c312912511c62fb2262c08d0112173214ec6910d461fdc1a1811f0db20a74262853a8b9b37d417843898686054412e83890d22189c5df8a8d22b632ca033c45700cd0e261a1811f1dce046c0a88ec9071114ee0178c3507c70fdc00443438686462a1c1c6d303490a763b0889102364a348904265921e4efc7d3411f853a0994348811f0d461fdc36b87750c4a18a45b491ff16e2572495a429d853a0e0c0a8825d8782097433d89648707099408f86910d461fdc31283e307062b448638d9e870714ec348838287c73a448638ac28707216c30995ae8687463c863912484cb0a740a8834300be099424a83830d6e17321c1c13d04ca1e3c33c86872ad9099609e878f0d0219e433985a50ae609945ae4343853a054408f84950c4a18a48ff90c7170d0a761c18691023e1a8c40087870fea483c1a183e30c4a0a74365852f0bd50f8e34886a310021e1c3fa920f0c4a0f8c365852f125238ba2f5c92918550f8e8c8919b22490e0e1a1811f0d221a8c3fb87610c4a0e0c1f1829d121e07cc85e43e3a51a226c74743838c26216a1a1c11f0686189431491ff08ea22345c3888b07c50d0e162811f0c4a0d0c5688d9f128e25241f18d168687189434886a30fea483c1a183831bb642f21c1c6910d461fd43b587f70eea1d84395834f251a0e4431283832b922b9a1c1c2c50706127675683e28707189457885eb0f12183c42d4343a64e34ba12ec68707ae0e3412f833d12ca55b409c82f50686028a08fc62519ae047c66486910d421fdc36b92b5023612740a883831285047e24e811f02a204f42d2856d0ae6152c09e862511f6462c23089cf12860974414449d893a1a4435187f70ec218945e48a9711c6332224ec11f0d221a8c3fb87bb0712046c448878f0a72189466b8bc919c63a3c308920487131a442fe411f893a047c34886a10fea1ecc3fe87a50c4a32a4664838919e5047e08f894302a2125609e838387820e3208fc151100a05e4741869123161a843fb8761251a16a43128c4719ae2a5c654811f11f21a4435087f70ec23f54946803f0ffa1e943cc87f519e60e0c2f5847923f6113c3048541092a1e6c368851f2a512016741862517f233222fec6a30fee1d842fe46638c4a4c3a2fec625251a2f222cfc6ab0b3e198a2b0c2a703a90e2e802959f13d90d0e05c83430cda0bb20a8c38b0ac2323c72c838b0ac231244f186a70ffe1efc0a8802f150a556c9ea85fd0d0e4ca4643956d265517f62b0838b13c6054401789d7024617f4877456187163f9c31289e11506324c1f0955a87170e2c2b0880511ee1a4435088010f0e1fd49078b5d0d9614bc4948a3e91ef0e2c4028a2d217920164a185618d221a8440087870fee1dd40a8802f0ac2201412f8e42909331ec0a1480582a200bc348838b0d421fdc3b089d71faa17f612585fc8ac31a441c586a10fee1b5c4fa8a9b19ea158466681250aca11646564561871627d434886a10fee1d8454d882d13ae29545f88cec87170e2c312856112851c8e5e38c2287170e2c12f8607241a20043c387f70eea054435dc02f1c85181e34886250d421fd49078cf3253233e22fec3c506e115863148a572ace26fa1c5c1510d221a843fb8761078a0e2c312856114da559c4e94561805e3f5412583708717181c34886a10fee1d843128bc9105a2a5a1b8c33d071505460a885fd06e231bc4f18c792ad62a121b8c5fd06e2158412f83d709a217f40a886a10fee20043ba87871c861fdc36b8ccd13ea336c44b8a9a8ac317f44eb815109a21a843fb86d70d7631bc62b89e318f2323c093853b08b2158235dc15109a21a843fb87610bfa275c9b6928c8bfb134435087f70bfa054436b86bb0c4a278463b889715051bd638482a48d77189463643898a761a441c445fd8d7617f490687f70dae18943148a57137e225c5b846bb8d761a1c2fe920d058a0f5c12f833d05ea1fbc0df87232ada380431282271e321bd2391c7f70dae189431391251412225c6a246bb82a20f143128e7e8d3b1c8c4248a608bfb05445b485fd0d0e054416283d704be0cf417a87ef037e4644ab68e01044e18947ab86f48bfb05441e28625142617f46b546078c4a27ca1c4c5eb20f211e430483890af517f62fe94f727cd17f69f3817529ce078467e45ed93e618b44d94383979233cc2f583828bcf2c643168c44893b189466b43e58c4a36921c5c2ed05ea1c24a7743838fee1d843fa92ab23f505460a88e5902a20e0c90084d10d421fdc8ff87750c4a559c76389be870705441b8c94309a21a841b8956718590dc63fa876b153626a434e8ad482a305441e28371044e3d5c8a6437182a20cf4268861707060e2c1f28371093a18944f0449d89a2525a1b8c6cb17662ed45d685e70c561e241b88ba887cb1894541438b93ae2a14a4b89e28707185c0a883c5067a134435087f50ed60e0c1c583e50496189474a8c091792) (ReplayFast.packedGroup 6 0x4be448281e3092a1702402ce390032513a061c34700d6030c4028a810506555a402c3d30d9a0ef4218842903c60ffc24a831f1006195a061c3d30d9a0ef4214843103c6492c035880515021d04a6483590d3e3a04445923302d60e7471080c30b81222e34f93e0900b0f4c36683bd085210c40f186d107fd185630a94a302dd184e402901e891b184c246848f092647b2309d1e91f3212448f3417f82fe184a109c7830e0d05fe0bf8f5502f622320e1c2091e66123c1098fc31116070c820417f82fa05fc445488d9e8e3d22445d053091e41520bfc18102fe40b4247902e910f00a4234476b9f1a471c24891c28b7b3f2cad08ff0857f0afc124406b877a01aa246cf9b091a3e72035c06b0b660f4c2de860f01de4be22dec06b0b660f4c3b586a90d9a4be44828c350e76078c92585bc907b078c1ff48299dee023c21e85fc900b124480d476b8ed601ac1e98905068e1c0461a46139ea2184c7a08f528ed701ac97c85b3120a0f4c36681bf0636492c401834728aa1c1a344c05708cd19e636884268bfb1f242fe43bf8d1215ba1b9c5a909e501ae1e98687077e1aa41de806b06e6221c1c286750cfe011c92393a91c150dce14d806a8677023c2588ed080d70ef41df86a907a61a1c19d8679068e4be4482882903c6098c12d825f09460dcc3838f291f4601ac2ef948d0286008440e849d14e101ae97c83bf067601acaa2437388c611a421e86030bde50e219dc3bd07a60cec540958b06b61b34402433b877e4be410a83d30d9a175c7bc8347120a1a1cab1825f04b63b041de82830ed604cc1b98187067622ec768881d016a46f430194d110050cee36683ab0e8e19c4288916729a20cea414ca810d9a1aa41e98687110e10a433f81e309463d3c1ff4255a3b609547ca45118c3e188404780b4877f0f4c28883bf25f20ef49238384877f0f4c1df8511107a2a0436683bd100b0d1c308479d80aa382a3c6cf7b230e12448c2472580aa11a2288c3bf07a6144414b8fbf1d9914461de85108bbf1c944ff4511877e097c0df834725f21b341e986870852078c251826307a61b3421483bf03c606fc8de9333063e3ca4288874107fd144631883db02864efc01484691f4640e4a2a92610a22506490884cb1a15128e2ef8aa4877f0efc1e984a305360e140c98ecc89470efc36683d3068e128c540888706b61842251c25f08ea4be476086cd07a6175c12f80a105063de410a8347077e05e43c684a31e523e8c2348463095e4e72251c3470802128a3c6c3bf02f210043c6479ba2f612448be476ba55e1daa3c6c649094511ee23d914a865b3e048ce8491234501c606e832d284201c23b5d4a50341017657e8d9300ba372a3a9c4f50f391c4e014801902851b4e71c83848da302e406482248cf30f4c76e83590721184e249848f21ad1846adc84288c1f3c8c03f813f07091276367892488fb11f424e878d1f25181e76c80688bfb258c1bf45eb8c4a32421c7c38f23a914f65108da303fe2b5a291c6251bc5128e8f28f9523724654809830901ba148c727449da39e12347c74495819a4e4a23dc493228d0e461be837f00a648c21c7cf95091e476a16acf03070909762d386cb0a5e141c201938883eb100c4c841ab83ea2a5a0a8c4af0f8d040e9d8900907f1025e04b8103191e0544624862b18ca32740abd2a510021e1c365852f121e07cc20592f50655054604b8103190e2a141088c48823f30f499c8a770d4204ac3fb86d7187a4ad461f4103812e040c3318625121e07cc04b8c45192616040c74103812e18946228c850d4e1ffc3df93291505026616a840a812f025c08f869107221a8c3fb88010eea1e1c08180991725040e04b811f02060e4434886a310021e1c3fa920f0c5a2d74365852f12522e82081c69107221a8c4008787012e047c0818af30bd6374a081c62d14ae431c5c5409987ba48241658404812f054404b825d012e0b1408f815102f20e4424a81030d221a8c40087870fea1dac3fb86d70eea431c6c1835507ba08b490494b9071e101c23d81ab046a07043a992b50131040e34886a30fea1dac3fb877515e62b1c1aa83dd045a4824a5c8713071e11ec081823511fe055a1c8c11f0d221a843fa920f1a020fac36243898dae128a04bc11f13ae0d3c1c4869107221a8c96087f51002483c3c38097093a14f4095852f0d9624a46ca453d812e2bcc56386910d461fdc4eb910b069e17dc3f58ebd0a7a2b542d68ae0893b275c1a7869107221a8c4008787258212740958d830bd70f74949449d8d220e4435188010f0e1fdc3ba849d13ad025e4eb809713ae17361a786910d461fdc3ba95c92581025e1a786912582046c57985cd0f1e14e404b8af88b9b1a4435187f710021e1c3ba849da2162bac1ee9209217a101410389548723275c1a7869115360e444638ccc872316a41a786910d464b043fa811b241e3b9466d91f71a010e2608f838907220544893849d218e09746aa449d823e0e241c88151224e18ac863825d1ba50e4608f83910d221a8c3fb876113ae449c471919287230e4434883890d461fdc3b0811f13ae4a3408d910b069e22443c785390d221a8c3fb8775224e1fac2fb83111b7d0e4608f83890b9a047c1c489d70d221a8c3fa876b069e0e443fb872b058a2adc6aa849d1a11173634886a30ffe1efc3158af32652))) (q (ReplayFast.packedGroup 6 0x397415245fd9eca17f48a347c993be18ac4f0474d819a438a38cc62d13891bd636b858106fa18ac45a8cb707c23542369c5ef0d6755bc46346758c4a372a303ccf107ba322a2bac57528cd16ae14d8fa28aeb0facab944f98bca17ea255cf371a690efe7d180a8871b361c6b98ed31af90d6e45a92b52ae2350a0c9cc550c5618b45aa40fb88fa02a6a2f871880bb01744b2867b0d0e03ecab680a88317439417640fb80ba0e3408d80fb04be53744b2835b0cea1a04035818b01521f2419e90bb03620efc0c98ebf058616ec15280c903124df20c9d0bb04be0cf417a818b12ca0d6c33d838d00d60fdc0bc868706760ad413d82a51c02064c0c485bb0aea46ec8f991f122a6465c35990cf01ca0bec04384f91d5d0efe035858128020df422c85650f4e1ffc9f74319877e1d346c540a980ba097c19e90bb05ea1d2c37a405d80ba01ac1fb80fb03161a1c18c887b2ada14bc0548ed10d56002404b84ab1c0a50049b58666863301ac1fb83190b02473218cc06b036203ec02e831908c60fdca87862d01864722054c31903160cec5c480a91da2096c246c5ef096d0e1634386f286fb523c1f0940e863304f4303418b84c6481a054c6a9070a0df409c86810cea19fc18c405d8152098c12d806b031603ec24694010da616ac02e87c991fe12bc01087ce8da71234054826304b603ec2d5833b096e19f433f85ef06fe1f3c70888e7132a21cc48f89588b5709b4246c0a904c6096c0c5806b01f61a1c04b86a9091a0cec25b867f0ce217bc1bf8a150f9e023404486210c9213ba246c06b012e02a4131825b03160fdc07d950f0da6118c354806b0362098c12d8687096e459c3f18ed1097616ac70b829b09191b4e2f787cf0c6f209431b40a986fa0d6c33f86750cf61a0407d8385027204cc035818b07ee06c405494010da64c043e488ff00b91f2623191eb0e9b115422c8d5c8da704e418c826c877f115c22c8d3e815301ac1fb8097096e0c643e680a92a1e0efa26bc62d1afd0efe8c1901723d60b5c26b85f916b50d7604b824286331a1c19d8318831701ac1fb80fb027a53741bf825b06ba0efca00818b1db63e9413644b59f4a168430792a3096a236a0c5d58503150efe07d813d29ba096c035809706fe19fc33a867b0d021a1c1df8829063118563168ba28ba707fc0fe8cee896328d41fac62d13850ef633e91670e650dc6517820313ed03ee1b883bd00f203ec14d86d281f70dc41de80fb01e602ec03583fd0fde1d4c61a437186e201ac05e80b304460fdc258925507ea022c04a925d104223c441c437180d60dc41fb85d3291a505a2e9c37f06ba1854716437186e21c4c392874d00d60dc438983f701f614b4a2c85d30d0e385a3a6c06b03623e8c1b88713289d18560f086148de71aac5cf437180d603ec52a80fb06e2181e379837e86e303ec2d2806b0d0e04dc09f87c90ad6181c233843b0e9a0dc42d283f7244206c476b809711f35004402d1f31f3e12448f7474d81f6169409b87c90ad6181c03586870e9a3b0c04a8ed7012e251a3e4c6811da91d3609b80fb0b4a01ac34386d90c0e1d3404a8ed7012e23e23a6c5b51c05181e22f86068bfb123c8a440fb80d6089c07d80b3017e0ef42589255018202f42e044b187ea02240458f4324ba25744104371a6462b0207dc0fb00d6025c1fb91cd285655d207dc0fb04be0dc2078c0f105e9042e92490510fc6033458940fb8216098c07d84b100d6089c1fb829b012a0a54141880489631aa434383910e9a1a0433a867f0f9205cc4a48e7081f7042c14d80fa88f7191c30e444d88f63d9207dc10b04b6098c2fe85ef00d6089c0d88905096e20a425880a904b617bc25b8443096201ac0d8802904c61ccc22680b906920aec07d86490a2111361fb809524ba113225bd4390c3911362f7844d091a12dc29b49058bde00a40b780c9016e032c15d88c70c461f8c29b88291f452016a0986b313b9183e01485a105ab12ec951410b8d5201ac1138687070a0df408586810cea19fc1fb860f1c720b54023831903622014a738483012a49748f58f9f091e47ba402c80527fd183e1be838506b6258c482867f0cea1a04354806b0d0e0c6425b84b10d0e0df4340867f0cea1aa418c92290362170405b837d06b61a1c340867f0cea1aa418c88290c1e14dc23e4991a2e2504c597862b167125262218318928f28f43138a0c924b3e2451a490589762b0247fc4af0b4611fc01648f79b9e327c47b8d9691f3270c3178a0c91ef148458048dda2ce10e2463c4b10c4522ee3158d6891372e0c3168dc087a726c44cb89bb123e27121decf2300fe011c1c2406b877a4be403583d3248e0a6c1c2488d9cee16221ffd10f1bb909f66bf84551aa5030e22b845916a901ae44680c3077a01ac1e983ff150209f442b86872ada1a7c1ac889b07224f8244dc6d9087e267213ec06b07fe1a7c06186cf04fa10649e7427d87fe030c36783bd00d60f4c343893d29be1a7c1ac8a8107a60e4413e83aa87ff0f4c1de80c3068e215c367843104321a1c25183d301860ef43678431043210a488283fe81870ef405880c28ea71abc35586a900121cd43a9488d868e1c04482488b937a2c8c5b28b7b0a422942061c06b111a0d64a6487411502030c1de83d30d9a4be418d9233111501768db805d1935223606186cd251e) (q (ReplayFast.packedGroup 6 0x4cbc1df435b836e00f476f838d06b51ace35b9446871b00f40db8edf06b2058c0a181072b220d74035838d0c92187c338947d075609e49a2438d807a16140db8edf02c6050c08386b700d60e341d285e783e2065a1c6c03d036e3b7c0b18143021a161435e8a790a1e1c4c243810700421194ac8835d13421adc0358279268a51f430f863106560e342d882230bc206b407791711f462d4a1c6d54514e228c403f870482c700f42c286bd036e3b7c08d83590d5201ac34383b5027a04cc1ba85ed0e8a179c31e80b50c2a1acc13b824905721bd428c852b114214bc0b188db074a13cc35083db09361fdc36b88091d420e3237ac6f520ce11a474d46f58d7a1adc35486571cba236c27a463d804a11a4a454615816a1acc01645ed876a1aa41ac806b0d0e557caab80bf04ee02d421c45e7836e1a1c035803d06b23b7c2c286bd076a04f4099837506b512ee9ee85c50f0634c21adc11b0e8a0d6a1aec7150e8e51bc1ae83a486eb0bdc05a83750ce629e425d84b9005a09dc12482b9268a0e943a48163035a0a922e9c511011a02d4a9d802c8b7b195ca5a82a48a4302f405f916702e251f2219d4cb255d0ffe76583ac86e70d641d3806b1dbe4fcc1b943d3895e17cc18943c1821a2a6216ac25b08120b543e24375886609dca13824886e70eac1aec74905490ace35e86b1045a17cc01686830ace522a12fd3dd044508b622f8d5b06e6228474d420590c2277a0fbc22d07a648220dbc3b3007906ae2978f90826308140fe8aec807b06ac0358131007a0174a0080970d5203141e0925d0d96167c52a88a706fa049437a904a835701aca878131807a01ac1fb805d07821a1c09881ab036e097c1eb833d05ea167c52a87ef0cce55b40fb8374841b285450541f783ee3e241068a87190252c4638420d9362399a0fbca35192226c457a41b7835606dc30a8dea836f06ac0db8c910c5a2ca20dbc1b7026206ac4d88a590c5a2bd20dbc05d078212c40d5c131007a1b2c02e83c100d6025c35481ab2176229c15381b710b6222a0dbc85b0f924a94400820d0f0e06da0d5c13100ba0f0440481ab13ce3264544863d259106ae48281ab2ace06c63168a5a8357559457b4131807a01ac0d58cf718960d540fb90bb0b3e29541538ce7199e06c409883ca83ef06ac03589ba835700f402e83c100d606ac4fc8cf9189a2a7c4cc859f14aa33a42908cd0835701ac04b86a9007a1b2c0d590bb114e0a9c0fb41ab80d6179c035805d007a0f042f68e8d24fa445c0d582b30c5a291a159c06b00ba0f0401e80970bda3a3488b81af24fa06ac0d381d5054e174c31695ad166906ae66b85ad035500f6035805d007a025ca0083c105660d746f08773054e42eca1d435d80d600f404b83ff056601ac02e803d012e50041e0835d21760a9c04b8995040a101c3c0877503aa16f21aec06b007a0d72159c06b139e00f602e806b078200f4a0086a70c0e49743ff87bf25a2031201ec03d21760a9c03587850566378464488f119dd1e1602e82b3007a42ec153806b078225bc3c2877291e31a5c47892088ee7290464f82050ee648223c2c995040a101c9548784932b26ac4f28e4901ad25be6258d030d2e23c40ea48f78c5632fa159c03d2176017403583c1056523c63bd95a891173a7c64941f7a54a1fdc3ba81d503ed0ace15382b3101228c47e342b3901226cc62682b30795181e30383e118851f76315862d16b118063168b8c87a70a9c0d395ac807b017403583c1007a0f4a2e9c62d0c562784525955b136d0f4e136950f07a513fe9918e4687a74cf41e986a30fea18ac47888e127650f4e78c85811c563c6c629437591ee290201ec06b07ee01741e081b1021600f4a0089dd051a0a8c1ba43778ba6201c1028aec86eb3c7c8f79197100a180432491f4807b042c02e83c100d600f41ba837707a612cc11383f72a1e454c8c191ef23e20a7c1468a312b86021c27f91bb232e484430087dc87a70f4c35e8994807b00f42d1810b0d5201ac02e81b107ee1a1ca87888a807b01ac02e81b107820f4c01e810b00d61aa473185a900d60fdc02e868711170a8c70b8804807b3c642c08e2b1e362a5c671803d19f10f4e99e81b1044e0fdca8786a522a61fdc78c86d70c5a25bc1e98fcd111528ce81c8300942b463489b4a0ba31a379a504ca09032618b4315835716ad28260c9835713c527d62a3801f12c622524f1d5711a99129e78c85d114522b9c6eb8d7f094e36e24f0c62b0c5a2cba1adc6a30fee1b5c1ad819293bf02d452f496f8c5a45ac59840039ee2450c8b2913922be45644b7848f000506a60d484ec900f27dc2e98a9c8e0b02a47aa880709261c124eecf19192237ac46a8cf6937726ec67b49d590263db24e7c097262a33fa4ddc62d167d26ce1aa8c4c8bd70df42ba94db280116f62f58c9a861b16f493882d1061926c60fe88d4935b28d422c8a1886e30dc44d549a98b52558a4ced15922c6124c7b849959dca22442dd46138c263cf24b2c6450cad042e3f1810b12bb00ac246494995a211e45784947836a0462482c719146d23fe389872480bb01ac02e83f707ae543c8e642238806088c2f048db9c4e236c23148f194f6319c4ef955b1875239e1f583e11875236e23486710d6520e62598e2913062ffa414c3bd0ae12096538807e90434daca5a84f48f9f) (ReplayFast.packedGroup 6 0xeb6a8a8dea870319f42f784670ae10c860018242857f000c13641d18c3e18842f784be82870a3c23e40038006554c01e40a185d6417a001c003007a0d640db806b064207440a180a10046009405e80c10be625c470340a1868616a434f83590d0e0afc09f8137014252d4450833b0056117c15984f30b0a3ff432a82830e020e9a19dc02d0f8a09dc1ff40a1857e04dc09f85a90d3e0d6403581970056117c15984f50b0a02841418335a8820e9a0cbc69f06b201ac016806904ee1adc1d3819707550afe7d28334828707441908003007a06dc15f833b10a6050a19dc6870d5e1af462841438d3e0d643438143255e3b7c19a833b0d62098c7fe843f2a69050e389959111fe0f4c1e090eb009a050a19dc69f06b21a1c95783350d623ff44da43358d0e4abc76f86b1189e1f1215fc1d1062600f20e8c321075a16a4001806b03a21b2c297887b0b2a0efa0e8c321007a06dc1d6800303a20afc43085ba857f0d6419d813f026e20941c0827728ae19c412d8335057d0e0609f892312c50cee1c0843285671a1c09f813705650746035803d036e0eb419080030e8a1a843fa920f03a2250c19d889307ca4a644bf41d1827a3b7c12d92af0d6e3e941da835900d61ccc3e2815f03a211d4299846a88eb1c9c81c846b83be0a6c0cd43bf877e088a1ffc65505490efe1a48a32875b000c035847512862da41d687f70fea1b5c90783bf07ca18a45cb95a716e10f966f495a71b4d0efe312862d1f6a2dd21d6c6a125921a3c1f28dac867718943168ba12b4e2dd2190c00316b9065e0b681968627555c13c80de85ab0c8413a40df80d64d14aaf40c9862645dcabd400381be00f40db800300cf0a0c16a400380ce032406f826304b600f40db806b00060ef4157813708650abe290861480071d1403380c901be098c354803d06b21a1c08588db0232000c12ed5bf0b75000e0db806b0d0e098c1ac86a911b6046412d92af0d6e1af400141198a5e49bc12e40038c7a185435087ff0f7e000c324926f0b75000e113829b052a0a0c3938519114224bc00184a7146218b408c893b132e291c8ec8a50823320d408c93c70749019e06f825b04c6019c01e81b7055e0324354835900d6042c235833b06f604dc61a80a9071a16ac318937707fe1442033c1b7007a037c157806705ab098c12d86a906b201ac343869f11ba0eac1d385ef02d602fc3e24067819206dc01e80df055e096c13183ad00ce0dec035829b02160d640a1839105aa00841d283ab28821d1c33884b70c3e12e432487f91f4602542ef406781be0abc064803d00d60a5408582d5036e4abc35e82f704b6098c1d6829b077e019a16ac35b254a1fdc36b855880cf096c0db92af0d7a098c1d6806b05aa019c30f95090ba70f6c404835a80cf467c79387471cf20e94a098e8912762a5c3a88067151915660c98a090152115422c951a86774abc35e88288193037c131825b007a06dc2ac80c9007a037c0db81e984c6096c035828303d20dec099833b0c2a12dc05f950883d34abc35e863d0c2a057c4a9947f074a19c4a2081e90e8e207430f40c9807a058c06f826304b606dc0648559827a12361de843288d7119c57487cd0919058e1ac806b2abe555c0b285ed04f204cc2a990950231032606f825b04c60eb4064855908d503260b1813301be098c12d85d30a223c9c06480cd0b89156699784830919058e06f826304b6058c1d6810b08d70a6c1dfc649077d0eb6931846b101e1232157c28301bd058e01e81b701be098c14181630a22187c338895282c700f406f8263036e4abc14186bd04b602347938747019203341d2815f05aa171207dc45508b22ad206fc6a9007a0d640db86871dbe161435e816301be03ec34f835d027e04dc11682af011a0e8e044808f0a221924278435d8d3e0d642c28edf0d0e56441b9835d07461924ac8869f0d7a1aa41d6808f0c3210e43ce9316874709e430f86210d6614cc40c810b02da2dfa07dc0df02c600f42c286bd0d6e0d640db8edf00d603ec09f81370a42042c15c8615016a09dc12483a320ce192c3248465854a4dac27843a38b7a195403a40fb81be058c01e85850d7a0d640db8edf00d61a1cac8835d01f60dcc338861f0c9223fc41087cf09e903ee35e80fb0ce20e8c30c8649075b1af435484f11d36013471343a3ab7e1acc1cfc52f0b7503ee38995bf0ab256441ae86a9096e187c3418483073e0e8c32488ff04ca13d4113936b1cba0254a098fa313d1037e01e81b71dbe0d6435480df01f604fc09b8e070c6e02d207dc03d01be1a7c0b1858506b206dc76f806b0d0e5644389835d06e60eb438286490c8209e438993451dea1d24924871308ca03ea382c6212b0e1aca1d6d59106ba268435e83132af616dc30c83ac86e70d641d5940706e50eb635e92e904f21acc9a28ef502da06b4115899085733b7c09b813f016a0d6403585490c1e258c13b824905720eb206fc03d036e3b7c06f8137027e01ac0b18521016a0d642c286bd0d521c1401582771c4219cc45143ada68a0eb40f783a48e0b00f40db8edf01be04dc09f806b02c6148405a85850d7a0ef40169015096d0e36195835ba766317a06fc163007a16141ac81b71dbe01acac8871306ba11941ad8015008e1c1413c838d0c92187c9a280df28f91c16a2b82a50ce2192c30f438d8d66)))) (q (q (ReplayFast.packedGroup 6 0x1d14a8b949718b5152e2a580fb1502163443a85d30e8a18b4307c62b2a2e525c525458d81f6174c1db8a81028a183c7d68463212215942c6460f81f6174c54085650a95174e1a383b70d9e218ca7883d521ee343c24e8e8707e61ea4a2e881d0a5a3ea22b2c9b912a2064a2a5c0fb076e2a04a8c85371f661b84a7845378c5a18ac584450b9d0e1d2c308436d8b4a01fc90f80470db5083e1a8836c816b02d431792b517da04ac55a40fb80ca53c42858631267a22b435080fb07b6531410c8221000103ee3fb87750ec20a9c001921101f6387c107450b868e3ea4180852d0a16146e0f8879e8a171764a62442d8ada12042b58ae902810e362a4860e869700a46fc430d8d0a26a2159c6cd06950a1e35e8f6e838717bc463401f8a96007a0dbc6a92786032ca2a8677050e4bf405841738682341a07cc401145503ce14193d280cf1bd493d82b318b901960328631071901962e9806503860d1c03280e701e61b3410c8427085a1af41518003267a1a843fb8775114a02dc0538b5d06b6545c03385b501f205cc71d830d164905cea748173004e0054574882881f318ac31681b729c2292a033d5170d421fdc36b81930a1626e493d88b528c501961a386cd00ca019c8de8519267a03e2107c0032a3103ee51b8af7185620b46494067868e019c2d280f30d9a000c32b852d0b8a146c7724067868e1b34033806587860194213821b0cae14dc0669169277618845ae40678006051407983470d9a4cf4033865725fe229491081930a16083c07d45598aca1562079c70101e506de315862d036d039e1e180e68e0316c40e1d377237903ce27f80f281f31a843fa920f267a0d6c93687930fba534a079c3470d9a03cc07c83470d9a195c2ec834701e6000c0e18145084e0a8c2d690c30e010aee2478f1283870d1c366806501f350bc32b40f396ba118c05d80b9068e1b3420080670cae0c0407b80f301f210b41e186bd1ede2294085870102de519401381c30ea20aec8b8873c8e03490ca8b46ff9a1e3ac492580e90f511bd64cf94ab14091b8675883171a1e3ac410c879707b614b4a6792108c971a1446c463d9046469497945eda9e20a9c95287f70eea18ac0ea8ba88bbf18c481045bd8c5a2d822d5c6e12b1e44722cad19b1b1916165298b1123362d9a2b2d2a50fee1d840c9862f156a2fb44718c608ab32d9c5888a5311c62c92294cb110c5e2fb2290c6cd2ac514468cd8c2a8a171a843fb86d7141113064f1862d276d12e631581930c5e2c448cd8a52894f05f485b41e9809a07a221bc547086d12362d28dff06e511d66038bc301ae299a235ccc310021e1c3fb87750ec235cc5fb81031579119629f94bc886730146be83ffa13a2b2a1f2c6cb03e608d4844415d8aca0d5caa3815d13450f4eae08bd087830be40d043b3876e3ac21d5c34706690e9e7238891263210f4260439f9bfe16841bc437f8b86260c254437b9616391ca3443798a8e1a7c0b2937c86bb151c772848106b90dd6368924b100625921b9cee70e22151c1aed54b1532050219dc3b910ad0cd610f952e8663087c0b2819e86430ee4213818d21950c4e19c8006857f50dc5b242b383aa3502157c44f28ed099636787070bc2100c131c221103902be122881f28de109a01dc03b1f2a095c05787d284bb3f4c727425b8d7a0bd211ac217043a2072116c50b04fd04be09791b880b708c437f805a83d3062cabb80b9058506de58e93c116c1065e36786f282c72c943178c60827f0adc7c34139887e037a09bc6491f4500f6294803d0f2e2442099c74f274e08d208cc14723a9037e11d8e7a819302e419883171c4a0bc42748656817f14fc9c340b58c5a3072034cdd515ea080c67b406786f21b8432b405580a240a201ec529246d000e0db8687007a554c1ac800300d2019c02a825b04c602d4189803d06b20ecc1bf869f05060afa05ac6b10d7a313c31e833480ab00f434f8359076606dc3438edf0b0a0dcc35886bd04ee09e406480df10921c4c02a4067807a01a400183b32aa606dc0b1806706b901a605a8069007902d6001803d0766554c0db86870d5202fc05a837b2ada07a412e40b5817e000c0db806b007a554c1ac83b30d0e161435e8119026604e41ba863d0c2a02d4015827704920e7c37a4119800600f405f9553036e56fc2dd88ff04c902fe3548003036e00f41ac83b32aa61a1c9578edf0d7a096c13188db0c7a185408c88390b75017623c8a00800700f402e82af000604dc2c28283007a161412d869f036e0d641d9806b074e02fc4fa4137827e04dc0db8343007a1a7caa9835907661a1c35882b3045a008c0cb4003855e04fc09b81b700ba0d0c01e869f2aa60d641d980030d0e222419d42af8756017601e805d00d3554c190405d807a554c0db85a906b20ecc03583c1026e04fc09e805d0a420abc05a802b04b609dc12480690d6e0f4c2de865504be16ea1e9c6490c36192c23243c1807a0ecc76f825b04c612321dad4791a71015602a8f0881bf037c01e43ab912a06da19ac6bd087200b430a9177088254da140c281066a01fa1c8c0b300fd0ae614083a480bb01742a48861027a183c09b87c505710afe02e835906e60eac1bd8390836f06dc02e9553057d0cee05a83b4832f01740cb94b50675097e2d2825e828f0c640a343b58d52388434182770779) (q (ReplayFast.packedGroup 6 0x2f4a054cdf729b1010e00181e901522fb402181e90152357a021c043015207a465d8585156907a600180a903d20cc4021854b08a20f0457b85290d1e3ebc35187ff0f7e156434786a30fee1d841fc811b0f7652bc4488dc28ab34ca46bf4529815236aa1e0c0a914da0f042944451a54a1fd490785590aca0f842284559ab4e2b422a5ccd719d61a3c35087ff0f7e4c946544331866207a4abf80a90a962bdc6158dab06a21a3c96086a302361fdc448878f0eea1eec6e185390cfa06bc2c983d109360a9c311454b81523dda198c68b0d461fd490781e925be02a40218a9719ae2f241a8868f25821a8c390811b0fee0cc46644529837230221e0c7ff0f7e0f02228ce5318110f069948c1a86631eec3c788910a7252b467141e9800607a41e0833108a202a43138af30a52374c2c68a108a533b9c6f4811b20d50f0619880a922ad0cc60f48451066202a42a585590a5216143b6811b02460f0451b458d84062f32294c0a90a51156605480430ab2324c6eb8af70406160478d455981524a943fb88010ec21dd43c3810310021e1c3fb877515061aec62d43318152010c2a58ddb066207a22a5c45100861aa41238c34897300bc61a4451815207a42a584b908a2163460d86a710021e1c06b8c2a88a300bc054845114d9152e0f4854b0ab202a40f4858d8b2a161695285658fee20043b087750f0e040a2acc5ad0152304c8d98c2a8a9702a4536852998b600bc228caf707c21a2c8368e330dc90cc65e68c2a83d3000c02180a903d20cc45e48a9708a20f0408d876c88a32f2462286911076046c448835b99c6247c67c4331808602a45e48a9710fa27ca0f4c003008602a40f48a96848f00bc1ec41e99792466c66440e183d240a2054c00301c2010c315845106b602a4a8c8abb06621684123450ba5024b22123ccc11ab2354410182472b9e527c5078d4b02360f063ad923d1dd90cc6021862b06b633046ac820306623544ae7949f1096352a198c62b06b6358c1a8931325810386316862508a20d6c3158043254a03843fb88010ec21dd43c383310782142c35e85a1020632dc0d7833d296e3ad2285d2a510021e1c3fb87bb0eea1d84285810320d632dc08d94af1dca32d2285d31320d50f061e08bbe88a3142c228862b1acd142e228835b0c562fd42d286850b7a142c211c6a30fee1fd43b0842307f1142e3478ed7005e352a228c62b06b64a943fa920f00864b7c95287f70ec21fd43458bbf20d6108e9e5811b0bee52f429c878e86b7000c1ad43c181ae2faa1adc62b06b603441e08625233634f21e0c625156d0d6e315835b15763a9c5fa435b8c160d6a1cfc12b06de17e48aa435b8c5a18ac02180e1270232cc83a8bbe866318b44f081031611038695288010f0e1fdc3b08a8d14c64fc496c906d2796038442c40b5a6322fa2054c043000602a431580b483272efc5d48a6306222fa205acbf518d233042e68aba8153010c31588e71011019660d8a2915ce20b464240438152010c0328af7000630ac1ad83d506720bb486e8de5054e370c1a892c9035e3bfa032c0a9016a064c6a9806505af4bcc1958519299d01960c980a916b62ad40018bed016a354c95287f705ae545c1a386cd008602d403242d78e5607fc0919239039d064e16b80b506620f0c0c94331a54a1fd490794f11f660d1c36680b50152000c37f83b70c7a28a45738c1b1f06321216bc0b501524a9431787ff170e1efc9928b4a856b08541bc423f87861c620c9cfb30e9653c41a38d0f1d621bfc1529579047e0f02061c00317dd02a605480c3032618ac15a80b51ab20f549d481f31ac6436215ac0b515760ce41ea8a0f1f0631a47d982ed04fb0edc37f419386b6030e36692a50fea483c054862d0c56030c0c9885f049b0f6c4044193868e1b3405a84010c7a1a2c27b9497140d030e1a386cd008602d4061806580ca37f41cf837e81871a2c30740a9800602d4a8c8003254a1fd4315920f0d9a0d1c033c63d17d5010e05a806707860d1c06182b50662108c054835b03264a941a887f70fea1cac3b087750dae483c62d812b132656ec13e804308aa1144acc8b5b125a0b3c16b824d07960f440e792f310460c2c0718fa08663019c1e1834701861b34001833106b64a943fb87610ab1108e7d994ed1a1e1d2cabc82a5073a0682061c067056a18ac6b186a10fee1dd436b80c329e253b4153833587b6387a061c62d0c5602a40c98a4b0186264a198c3d51f66175c28542b5816a000c03383c3056a306c6158bed17ba4a9428e862f0ffe2c443df84231a1d0ad603383c3016a000c315853717d62fd46b194ed1a1e05261ed81f3130103ee15a883c80cf03ec03383b7016a000c0a4856481f7019c1db80fb000639fa07dc003016a30c43fb872b0c562fac4e58be514c614dc09281ff23823eca033c0fb0006019c7d688bd12a231b2033c56529e20a9c3158ee9254a1fdc3b0877500cd03ee00180fa82933ecc37f94f081f73a1405a86a30fee1ffc39587bf01f6306c4e98bed14da3eb40ff92cc81f754642f68536816b03ec54083470ba614a46fe833502920cc43a286a10b0a064c3fb86d701690cd6585848d0a5a13fc2e24331868e0cd41f883db1bfa4ecc1a392110c6246f41808637134d052610f83b70662537c1a5807b029114a607d8a810ba6163443a854b0a52) (ReplayFast.packedGroup 6 0x1a4445e86a32b821fdc40083dd0fd20e243c39056836b03ec0da919b03ef031440441b586fa20220c7c0fb023e02fc74286a30fee1dd415f818f1846306453a82411775063e08f80bf1d0a03ec35187f70eea0afc3fa920f0ffe1efc36b88a5031e4ca40d6c0c5253a29720c7cc1104c62fea08fc0fb00ce025c2598e4700ce03ec04b81ad017e063c08e933d0d4620043c387f5241e1fdc36b8775023d047625985a308fe16dc97081eb036a13c404e87db103a04720dac64d023a14aa0c7c0fb017e025c033933d0d4620043c387f5241e1fdc36b8775035a168c23f850f005e047e45281b5023e025c0c781f70b25063e66883d3256a337a08fc1b5023e25a407d95a718ea15d40c78a7c823f03ec08f910b0bf217ac40441b581f6114423a8fb506fa2fec5e0818f14c902fe033823f035a03ec04b86a90d960c6c017933d036214bc35181b5017d0c8e2f28788861f11e47d541b5a67a108a05fc7f5241e1fdc3ba933d036a0afc05f831125be2eea11fd33d047d0afe1878bd0847f0f9407d8067012e1b2c29781ad03621a8c11f88010f0e1fd43d9920f0fee1b5c45282bf04c60df4235853f0662101419186570c62208c9598d908663332c7bf8c3c857f1a8c40087870fea483c3fb87750ec203ec15f8331125215646be43e581f6019c04b86cb0a5e06b40d886a3047e2294365806701f6025c29781ad0d5200bcab6833d0cae18c435187f70dae1dd43b081b110f6182c1fb83e504c60df49088f051dc25034a7d941e87cb1a8c40087870fea483c3fb87750ec2025c15f8331117a42040b083e51fad0cc6641810314fd0afe6628c4111c62a4a11fc8010f0e1fd490787f70dae06d411f826317c62e9c4948bbc847f20043c387f5241e30145e08929175506d640087870fea483c60c8baf12522f120d8c87b0a5e1b2c2d384b30a1e49bc2788051013a0ba417186572b5a20ac0da881c835b03ec11f81ad0d461ffc3df81b10c5a2e3c52d9329168106c60d8823f035a18b407d86a310021e1c15f87ff0f7e1fd40338331117a442c1a7811b0bee10ca198cb23148a4ca458c42bf9606290c582930d161d06c60d880fb047e06b435188010f0e1ffc3df87f70f761b5c316852906620afc5988b65261a293215fc2bf160e466c52442bf857e0f9c8b542bf88b2098c8b582bf031e293a294c06701f6025c2d184b30a5249bc278805108d217bc1e0452981f6025c033865107b214a211fc68b0d2216320d6c23f035910ce36f83498a72387211fc06701f6025c36583d9061906b60d681b18c5a2c5c5b6919b14b506b607d8067012e06b4418852f0d96180c32b81ab0e4e121c1448074835b03ec0338097106221ec29786cb0b4e195c1a4827f095a16d40d640fb8006189407d8067036208fc2d4843313ae327499686a3221620ec3fb811b0bee3b94ad78db521ba14fc6e64433847e1a140d880670b520f54290423f836208fc21980fb1b2a466c57f443380ce0f5436688630a1e03ec2c986910865164e544919b18e510ce07d86a30fee10cc2acd19b071110ce3ba8761283e10cc125890287132b2c544838915c9143e2d184b31f6219ac3348e9925ee07ac321881d0a56382211fc1b113ae0f5403380fb0d9a3a145dd8c050d461fdc3ba8355071230647d8866b0cd253aca9c81a7054e0f420ddc8630a5e3ea40c9864326d2531205fca5d14d229bc5338355017d06c603381b10b521564287823f0c5a2e2c593869122161a8c0dd85f702363b941a388a516ea2e6493587890a324d4a11fc0670da616a407d84010b1a1a441a7862d14b65254351910b117a1ff42fc85f704a6046c3cc8347047e3b944528b9d090e2de423c8789092e46d417f80708a1f06c4033852f0ab20a4436685a901f6243c201822104fe143c39b8265193a2e841a7825127b237ba0d8c0fb0362156407d862d23362db22c6c62d1655156607d862d162d11466028fb5181d06ee31688bd164d03ee312800301f6275c2ac806708a24a943fb87750b1a1b341ea919b18de437418d81bb18fd156607d8a8508a2275c95287f70eea1632228c0fb254a1fd44708e5881f7000c07d4331948a2c8c58f8909164103ee228833101f6019c36683d50d520c6c1a08331254a1fdc3ba84010ab21636885824b0ac253c22acd2a50fea483c31e84f7233631aa07dc0670d9a0f54354831b06824a943fa920f01f618f45fd40fb8d9a019c35483d5063614a41a092a50fea483c3fb86d70fa203ec31e815d84c62f6a07dc3d5182a2f642f284590bf6057412594ed275203eca7845299f6219a41e044518c5a1b341988067254a1fd490787f70ec21a2c1a384510a521564885834f11c64a342fb87eb023614e470e863d16c91566366863d1645152e2598e468a530d1c36692a50fea483c31e8b0e88a30d1c3668331254a1fd4907863d14a10f0641892f68663019c29788312379063e101818e80cf000c033426388b20d5a0c9c21904c5030e4318fa91d62343c32082210ff1019e31580670086092c8858c630086092c05ac35127b1019e315806717521a4435187f70fa2010c1258bef0bca17ec22787f70eea2f4c22c8be50326162c05a40678c56030c5d486910d4618b458487f5241e2fd41a086cd00cd030e31580430496030c96485e50c4a275c29b864b17ca1fdc3e885fb08b2))) (q (ReplayFast.packedGroup 6 0x569a27cc6d70ec20e7a276c4f909d9145609181ff293d13e668b8d1d09f24e0468d44f986a2347468c8ca51a36185c35194050c5a1fdc1258b47076e1dd41ea93ad2aba53c2276c00317ad136e78590a28723004c1c844c38bb2200a247c7870ed21dec0814451a7962f8a20cc6a3254a1062219ccaf1a3e34e45f08aad035e3cfa218cd3907c232ba20cc68d1a65104e1f08bbc881f0fac594416782ce251a1fdc0e923310f0617d8f1480ab015c02a43b58c8e1afa1a2c7dd187108e611c800304cd0b861e189728477120c20993f509d908260d78e7c821309440018bb881f73754300810912da37549cb802f0b52151c2408003112a050430780fa8213000c61085471192113c44a8dd5026a28bc1048aed191220b43b287a30476092c1288109171908ee27c8dd88213225409a8547005e28bc1048c8900063084576882d0ebe1f7c08488c9106e37543128ddd07ca53ac7c385611bc108261a585471baa16a4240801f12da259c9cb41e1912a3a5a09bc4db0d7d04c68ac915f091e3dc2096c015110d043e399856e81ff3ccc2cb8491041103f6067827503c6550a07cd48d03c205c400a802902260fec23440db888a121a02ecf5d2232124488a4033a01a3ce42489010803b017400e8ef9026e013c019403985f6130a019d195044e55d40198145044e453478c8039085a16842dd4039828a089c8a695750b52120407c86250ce228b41e085ba8067453484b80330fde0a8414d9013237251b401c81c70fe500ce84b914d070e3e5467e803301b61bb4377934326921c34170874f219a043c88d81010c6a0704836812c81f3552c0a087c71269007602e828f05120a0c027917f23723e541c382272aea010c8a695c301f205142d485bb0866103c11d90cd01fa007207cd14d23723e5484b80ff021e0e7488d94130c6901760278eb723b6089c8a688070a7a04c402e80f8820f041c04a4213a4be0462107cf5b138504de339845082331ad495d40ffa19a3e541c3948d212e17fc07f9252809f0d14340804f076e1b3c1f983f1068e10c435e927f0425013e1a283f307e21a041db82210832033c35d804f0fde3efc923807f009600542778171008620d4a918118809f1a041a283f307e2088406786bb0a5a013c28b8fa8809f10641db82a504960fcc1f88221019e14b4793804f076a16942d391bd08c6145409b820e876b3c9c12580cf0a5a0ed475b80a908fa1b7c107d475041d1b7e2b9842d003620d235dc34507e61a0411086ba868b0edc777868104320d141db86df00fe00540b8828f07491b7e3408219068e1b3c1db90f7068a1aec1d282a502e21b4e013801504cd1aee13c80cf0a2e14b48de4681876e1b341a3868107e60dfa340d545084d19de03f850d142d19a61ed8eb08ca337ac1d684fa8c9b30cc01645978b2e43c42cb8fdd208910e63e3802d08724f24082464388ee48440b0463787aa10642e3ce511c4907de2e382f081b303640fb4627808a0bba256c69f095904161b081048427033c296821289a7134c0e7460f8b4612cc951404f809e408a303c26729b24c1a2f6caf7185604ac6c645eb90260f1a2e9c3510d2a06bc29f8901295e18c43de87c10f961dec2f18e608b9b2bf40958d928b7b363c0958afa8afb2dac0958a58841f2d1c5248b07041e2d12277c52b1f7a13ba175cfc305d60b4483d4445aa9611121e4c08900260234011808b02b6227c133857d20be40dc17583c9083241922dac283051206622caca590246270a120c34704821b3c1a28427103a52722c9c1af182d16362c695bb04960bd41768091054e073c75c8e1e8b1b1d7c3b387df0e5e387c0e782a7167915d69a88be0895b0d84a41422d817612b41168b128023004493981708ab3552c7d24529971a270c0ff8a588953033c40e9169162511d69fd86c483f70d7c0fd446b80060dca11dc54908661204538954500fe025203ec6a906be09dc11d824500f9114633e86810f2110ce08781ef0691108e22c8be487f73874233856e823b00bc08e850e87cf120c38584f287cb17bc06a43dd8d9614b425443498b420d221e9c6b508550ed629580cf1f7a09fa0fdc25903f5000697b953929d629c40f5800087130ed46f843498a924d32198c05304cd0c461af9582857f1a2c8c041058aa6041215dc5a91bfd016603d80588483086454a423f9a1e086c0b941df82be034c0ef819a80b3027c09d846100b107de1fd9542833302340cc41ad85da3afc1524155896605520c7c25d202504fe14c8eb0823f0aec78e40fb8b520a747728e37065e096409f40c58d9a0f5428740678006019a05fc44f0bf5019e03380fb017e047c0d6818f0b5207dc11f8241018a080c85e82031906573c0d7820b0622527a062c0fb012e182c0628a891e361a4488582070dca255442d424199d2313454f88bd035e046c75587e91dca15d211fcc8b0c0e2bbc1208dbc83ef03ec95287ff0f7e08fc15f932903ed0afe95287f5241e1fdc34580670b5203ec15f8331117a442c1a7811b0bee0d243f54331a54a1fdc3dd8c41101252bc8358311909615d215fc0c5253a29da11fc0fb047d09060d787e8835b3a1435188010f0e1fd490787f70eea0afc12081ad183229d41888bba835b035c0d642419822181c5d895b514d508fe3038808836b4ca453a418f81f6047c0c781b50b26) (q (ReplayFast.packedGroup 6 0x133411386bd295200bc16f8fbf04b2098439987ad05321764141824b04aa185ca049509074a187c0c3863104ba12cc219422b87aa08aa1dfc6b707aa089c35e85d9077d0dee585946906f644041d346db8a921b6c842859c8b7f0f242df899c8e0321bc0e083f88dff009c01089d102591bd604489d10e951bbe04494e30d0255da1e2c00307891b86318907e821b04342b946a187de220c35089e900d60bac5018a0100ce4a943fb94050eea092c37046a194021bbc1d98a03254a20043c386a1179a4fc4a72906c8ddf280c001940505d51a8631283ee8aaf12cc23a438d8d1e1a843ff87bf0b960cacae1863b0c724ebc2e4403d9cf2133429785a703ca17143d08223007a12cc5194205827604d41c687c70409059e2ab816689a71a3c42040c590c6031225ac54909690c4607b84d285030eec188404980920a0225dc5170975032618f80c88aa3154444641ab8d9606aa25ac02909691bb635a8dfe8dcb349c69c8aad195e080c29e46df9a722abc8cd8d1487df1b7c1b28919123a34bc696868b0d46501483587ff1002092c08d87bf1552010c3be848f024613242d48ca913fe3b9446b84ed1a460cac729830b29e6172c1f7905d25e51b8636694f1054e387c1ed86c68dbf000c5ee46c7876e43da0aecc210d76057460d46bb984230c43fa920f18461c8c961469d8f363dd2253cb0f0c5a306a0aecf85117e30c43fb86d70c5a189458789d70d9a0f54062830d182205740b8449fa33605c222ac68f0d421ff43d287990fee1f442f284790f12480c2fd91131cca125a228c04f19ed04260848b2883d313240f443b380060bae4ec89d3049b0bac4ed824d2702271a126c06713b6060612683b282f706047b5817b1ea506060c084a6838f2bf4571849f1571071689d8fff038e41f202ec4551e1d00ce019805d038a1d5a219c43308321fdc3fa8761241e208c22840eb81d64c72084c10919211a6e00f8a228d0338dc2ac466f8c6a425a31fcd031bc2080c5804207851e0692063c207018e17422ffd3d128f916f656b84791559167e604844f0b5a0c9460d41719b0a044c0b844d792063ad21e5c3e12421044e6c28113198e4e046c341139b02361434686a30fee044c3ba876109ae2d941a893cb049653c415383cb07b60eca2b7c1e3109905c60338d7e8227000c5fd401b803605c4089856e8a47169c02144db8d1a17fa269c5d9285d12fe3f087c30ea911d64e685ba819f145c06741758006013c0ba410d828a0504086856a8597000c0a042c7a67610a2154c00317f909760148ae90db612fa104c69d13f907260be825c836f136c7a540938cf619bc189800727860fdc0db829f055100366f8800d0c7d01ce2a4860e801b01cc67d809303924f2c83987610f0208240068dd8839301cc67d83e1058e387c3ba8781041237643bb927707f20d940e485a50b790b1e1258093054e0b1c5cd836503921af4745809380e633ec1f084050f021d841fc809306ca07242d485bc841301cc67d80d715f507260398cfb07c230bc57d848f102607241fc8e450ebe1d8410187df0f02376470f93f1001b0b2c0068b9a8393046c2de8ee508e90036006807319f60f846f8400d801a134c6c7400d839201cc006831f268900360e48003185e1b2c19e86570a5e001c61a8afb005e36bc1048dc7074e07240018c2f067a001c57d8c35005e36bc1048dc70a9201cc67d898907320e346ef800d147508260d7853f0d01072636581c915f6134c6c785a50a4630bc2cf94a90412371a291cafb0c62148c3af83f9023622443c78dc70a7206bc340cf9710dd148e90786c71be1134e57d8003185e04aca55875f0ece1f7c3d3886f035e371c2d692b51b5d08269e4820883930cf436586570a5e024e0498d6080e72bec0e48dc700e6325c48f8df083933c840e48de313120314739426b876e25ca11fc631127d024e3158de280e701cc6b080930c5e2e6a049c003185e0d4403983d50682024c1dc833b047e37f47588df1054e0f6c1e587770ef649dc40983f9078e16f46d790dd06f1024e0018c2f06a201cc6b08afb1476048c1fc875f0ece1f7c39787bf012606bc6e390dd1b1e210c6d785ad1bb207fc2e884d32a7d024e135809280e7000c0e486a915f630bc79083d50a46371c366831b1b1e16f403945239e4207244c480c48393148c6f64093839207340f98093298a2e6a31fc003185d18d67d6806708ed1806a0080670b0117fe34d8693193d165e00189d6897b14244c244a98d1a18fc96442eb8c5a26ba050c2eb0141127600b84bc8793457c7b8849122c50eae2c585ba85ef00b43e393f884830d1c17b824107e60fc41db83ab07aa030c24e89a687570edc17b824107e60fc436784a9093a14d411086bd0bc10bde17b80030046004c010802502820d1c41f826710f6459c23380430cfa548c439883307910bde12083db076e000c456821f07560d1c011801304ce046443d82f70086056c4398959128a23321d5c21f115a09041f983f10d9e0edc1d58347023217844e48b12875709041f98347043e0edc08c86cf07e2178429a8818848309041d583b70006013c0468021011e02f40b8947d0c4509061db85ff0b2e09022ffc3b702ca087c7be81a28b2f000c01183b70d9e43dc0098267004211ac41981411712418c021815a8afb15f458a453d9162) (ReplayFast.packedGroup 6 0x16b476b954d0281014602b8055263e0504020805700a2015407f86dd248e089c0ca825501d5015602b8051248e010436c8d2b044e065402a80671e5a0fba02ad0d3117639b447b813911a9014602a8051005e0cf4a49405580ae01040178685229a01542b4810f024204f20a0c0410a7504f676b820c824300bc76b8096821f015c98d8441263e15a4020802f0d0a04f404b847b2ac501568a6805700821b64087812100aa04f603481398c562ae465f82031aad01562a3856b0d5e4c6409e8041005e1a1404b804300aa131414d882f03460e3c2c3836282430fbc0338d27155a080c65740eb87de18ac07540ff88764c6a075c3ef00ce342a02bcee700a20104017805703de0794075819f021e4532075c3c52076067202bcee71122493ca1785470ada3bb426f8df715d20144020802f25b608a42e0939d0a26015c5bf861d012e40a414c80ea80af224477385c10a2601043a6939d249e08a47768ae925b650bc2a3856d09be014472b80ff08ce015c025804311f2185a07fc4410c3a025c075819101fe2ab462c8caf1a72573469340ff812e0f2407f816900d103ae43b81c7155a2ae4576851d23bd0146028957701d61b6498c924e81d70104abb83fd017600bc39a8c3509fe493a028c74b0112010409083c51dda03ac1158df709ce01441fe802d0876185c402829900865002090cee70e96010409083831dd904863a582270242043c30b844d0bfa03b470c4121844e1d2c0448ae91bee139c0288e97005a02dc1fe843b02de3d0c350925d1009043e1b880671e3103ae0f08eec81c30d042e38d0e80ab00ac2f882b703b5014ea2a8312809300bc00184c48083035402a8053009a1a7c2a3868501c2012470380df0272111c36c80eb0006567414d8227058a0a0c14a91951eae17f48a38f65209e44fc0208dc481d70a6402a40498d3e0a6402480b081c30354035848d01c21ab41db826b0d8e15bc05840e181aa0154029804d0d3e151c3428e070272567402a804d005e151c2b88f590d6a09ac1db833907f60b1a06ac0530eb6144c3428dff24921abc87a405581c2035402a816500a61a7c01785470d0a3bb42b5813b0d5e23a40c58551048a20ba070c12100a9035615d8055805e014c02a804d0a8e0cf417682f50fde035435780b10ae20edc84280090ee2024a06ac69f0a8e1a1470382450be6006421f8fa50ae2028c35a80ed01d5015602a805301c2381c06a805301c2015434f86850aa1038602a80e10a8e1abc2b540e18d3e151c91f4055890a013498c8055057216a458d405582d60b2a029c055021e0d7c026802f056a014c0b2829d0776537c37a80e104460a4c0fb4053856a0d641b0835f009a05043a180530573010c10642b59dda01561b0805506be1f3433f869f1c620ae402a835f06c20ad4044802d08be493c05142b980aa0d7c1b082b5011200b421d875b08be0d6443a42b586b212341af804d005e40a41ac8361056a19ec34f85470d0a1314022833d08760bc42c4952707260a6c70d825507990ad601785470b521a6c8149227121901561af804d005e0152087c04d06be043c15a8053805e151c04f842100a640a215ac019002600bc02a84371dda1d0c070410f8cf600bc342810f127a0ad415c867b005e043c18d804d099e325433687a10b8d0ad633d802f021e0c6c02683b70e760ad4368866d0c6e43da15cd39f0cf600bc387810f8bb600bc08787c7121a1094ac2410f8d9a1ad41af80250366089a026c00306960d7c1b0810f009a0ae4047802d08861d6c0a042b980060d2c33f835f06c2043c02685470c46023401682b9087651340a042b9869619fc311808d0c3a043c34f86d90572081440b837707760a0ca0e437785720d2c33f8623011a01341af8361005a1a7c08782050db2000c017924f0dde421a15cc00306960d84087804d0281088e14b82b8809b043c0268222821f043c1bb80511dd9076e30f81db0c450dde0878223805e55a2078c7ef01e201fa0b6c2231571043e1a5867f22ce0d2c1af810f06960d7c1b0802d1dce19fc25a869f0a8e1f3421d861d0b1205b49ce434b86961aa470385ef0be2000c34f802f0d0a3bb41bb816b07ca23a401680512ad10f9635484c510290dde35483e51c0d0d2e34f80030d52381c2f885ef06960cf401785470d0a24344178376899b347c3508be11a4e14545564377921a1aa4aa5852513f605021b8c37706e1121600181450ad20d72224c42f0ade0462222c595162910ce2b9804b10b9033e0f280ce877f15cc023810c86031d9c3df8ea285b711a402882f484bf385c7d1422b8dfe2ba20c3c003181503a65d9812b150500f61ea86bd005e1adc35894a9099a00f42228484807b1adc1ea8227005e03a443d803c81d30f5435b80e9044e00bc115818684bb09746d4422b81d21924115425d8ca23702115c6b70d620efc35e94a90c3a19f42164223941a2fcc27e8d4e830f391c12f40fda48e03bc210807e81d30efc074861b05b60adc0c3808f04460a3435b86b107aa39e426682270d7a52a413d830120fe03f4216422387aa089c26683bf0c360b8c11182db054a06ac99183bf0c361adc35883d5099a089c35e94a90356112421642238d7a03bc33b850d0a923e9c22440e98456061c1ea833d05de1adc07486bd0446089a0c3c08f07aa0efc35b86b11cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x24e475d8866810f1fdc00180df0fee1dd4001808701f21dd431280ca810f1fdc3ba800301ee092c3b086a901fe03e40708c35010d03fe047806711be3f5446140f78eea023c06f80f90c4a032c03386cd01ed03e643288c281ef023c070830d008503863ba83d5016718b405940df8f761dd443280de810f023c3fb877510ca05743fa87b30f761cac041808701020214468868b0b2222e442881cb07a20f3c0f981ff069a0f6c17594c507724d5443c842707a622dc314862f066e032c457822d0af2155a06fc083010e22cc75288b8819721944eb40b381060204042886510f253241d88a810e8208e47ff910725d6052a050c003011e21ac28580a081534a849f840a78c5a0fba050c8651151025600186ba811f21c40478907012a25ac75687290fbe02ca04ac97b014202544a08685011e029c4ab86e900060f64053895712f606c4054409590e2000c04a88ca814f1b2c43880830102162c78087c10e6207340e5811b03e6032c4a08ebb014d032e81f84a10f1e139c90d81170a0502f63bd85ea815f020c0408ebb039a0494175408f92f6023c050c6251319023e04780a107aa192c4a080af0ef20f5405086cf010602040428865079e0f4446583db06aa1a1c47281970762397c3a0897908520b9c16c8fd0815f21c405086cf0106021c040872f0f6e3aec75288cb070a255a050c0a7010e020c0508957015e250475287c10e62020475d88708167219405340af814202bc42285b31196255c04180870b221f043bd8864815f000c4b580a112ae232c28a88708143028443840a98c5624ca050c0a1014f000c46540a18142023e047889c8143025486e8940812b020c0408ebb0e521f7c432408f8c5a25ea03ed2a50ffe1efc99280798fea1ecc195880906163eac269942308e21292019d05102fd006e1a380110036090403c852d0a5e14d40198eb11a1e1ea40b940799f161b3432b8193084e4b943c140338022006c120861702f20d1c36686490a5a14bc29a803305360c4403f8017008639d405384270e8e07441b686350142540a019c3470022006c08586490a5a14bc01982a501520e3a019c2410e12187c2f8952d0986109a00dc01b02f2004403c80950d9a3be448980bd02160d1c059807d015e022c0118013004202240478391077a099c01940b387e219e2057c079002205e404a86cd1df2244c027835d017900ce58992a30c921334019869d14b229cc1288af480fb02543668ef9122603fc05e401b82f2004403c80950d9a3be448980bd01fe01e40bc801b00fa013c1c88cfc80fb006c0bc801100f202543668ef9122602f4354869f0a8e02bc03e86070086108405983a30c2902ce0b584ad051e3d0a00dc179002201e404a86cd1df2244c05e834724961b4400d869f0a8e079403e82250f2e181c05980f70086195c2108fa51c7e186421c401b82f2013c1c8801a817b05144dc9096812b1aa41a386cd0d7a1ae408c842f24960f6c0f184a30cae18c404a81450c86425a04ac5a10b8101e60bc834700f2025421792e5042502560bc80110c2e01e41a380bd1df21b34489810b01963e2c2b6842d012a1274083869a819705e42a39375071e159ca4640bd889202f428683be817b03bc972842680f30514337401181be05e403c801101960384087801b01960d1c366889506e9006e0bc804f01f202f400d948c821f03840bc80790022032c06f8179091a03e425040e182f201e400880cb212e05e47b040df82f201e400880cb01be1a1431a8e3c81bf185c7c5817900f2004406580df04325234058817502de3b9c9398553022204b43418587071d037e7c5817900f2004406583470d9a492c368948d04ea0dd432282b2819702c406580df0822038204ac09501bd03861a386cd093a0514308945d0636038419840df868e1b349d68eb1093a0cc4152827b019a0c7436886b3176e130a065c34701be032c9d6842f050e03fe9c2835d009d037e3428144819710440f180b1068e106c36684a3028a195c81c8212812b02c420d401180f20d1c36681790ac625cc2138011093a0cc415282f90129004605881791e8607b4065839d07360e841528011091615fc06f40cb83da05bc0138015131e0af203cc34702f20a6c3f78fb300f2032c0908ecd0232109c1ed92ed0272010c07f8141038a21dc087945b034e16543f84139827205069728e7482731fbc09c8077009613c4181843d260904e63f7839109ea487400b84330cdd0486065828f232a05e43f7829b068e03bc286807f00324924090926109ea1924809917f23b646e402d91e482430a6c0bc87ef1f6603bc03f80170582143492380790c2e0d1c02180ff021e2c545af8b950b2a115c848410f910a0284091943c81ff2bf41558a58819705e403c829b0176143407f81f3019a032c3f78391068e13bc366884d0a5a45a42d7810e81ff0d1c24a842680f30d1c07f80790242145c09c410f8996043a09cc0cb068e04e421382250a5a1c1a09cc3470d9a03341c884bd0cad048614d87ef1f660d1c07f8017058201e41c8828f024204e409ec3f10abd04e621382d5074904861a380ff0096006400a87ef051e0a6c36686491e2245bc2659455084e0e940f98599021f010c0b640ff8722487403f80b7017603bc21394550fb103ae1fc815c80af4c6c2598e1080ab1b6401785a50d0a) (q (ReplayFast.packedGroup 6 0x1ffc90787bf014e132429386251242349469b89d7155613e4688804109da394c87685cb010a1724a79830b040205a2053c45d0103035445283ef014e068c0e2862b0102072c5248aa10a5e04620e5c0d5014e068c0e286a701020fbc31588010006072c2978119160e123c59641cb97a6123c65041198d9640c406a86a70fea483c31887d481030fbc31580d50d4e20043c3811901aa1a9c4008003039602040ae848f194d020606a86a70ffe1efc99480d50d4e1fdc00188eb177a13e405a804109da020465541cba7022a2a0e2c0d5014e2d4c55783ef0d4e1fdc0018be309f234540d18cb112561ffc3df862b1a1a071436580110a5e1a840e3d03f046a41fa0e2d3291a51068e00183ef0d521b340d183d5038a18ac5f186df063634320e2c1a307aa03541f782410d9a1a9c3fb80030d5218ac0e2815d154e341427c831b02e1071606a81a3038a13b472983db122a573a0e2c0d50d16068c35387f5241e01340da8003028a08241db9096836b0ee475883db0d89068e06a83ef014e090435387f7000622045838b531692292427c862b20d62d145a181230d422d3415d808109d9035630b80a716a206d41f78d3903462ab40018be11a3e018c2668d1301aa13b42e9844a8347068c68581c5086232bc69c800317c2029c5a8800d20fe2ab4318848f13a907160018be1014e2d440da8d1f124e0f541a0833b0956192c68985750ec6051c2d3852f04c906d632d872d095603140d88927023a1b94276411d8b5a04720d1c62b07dd067e6c489d6833b057424f8ae682c7442c0b14195915a023a050c8850142155480141919ebe24c20c5cff905b5061e03380430496442c3318c8e827f492c3cb813f1f6505fe9e5815c807745fc8ca82310075050635387ff0f7e1fdc3b093cb02ba06d45e840e39b4a038c50e800d0d4e1fdc3b0800318160fe40918ad281c7003435387f70006302c56984f91ada2e9400686a70ffe1efc0718cd902824ca46d0414182822534365852f0c4a41fc81f82351b5905065b9862d1b49038e6d2800d028235b40018c0b01c62b4a0a0c1870c5a2dcc1ea83391b621a9c3fb87750c5a2dcc8359405023618ac1258d4705da16a415382f515a63ad40d381af0db63662071d19b001902d66678ccb19a21a4c05a817111de000c5e0817f1986394c19581b92b9e49b431d86390fee038c0eb876102824c2c9e583eb1e2a328c6648479060d05fe0bf80031782333c66880b502e24a9440487f70ffe0f6c3b087bf0b960df40f983f90776507408d820682ff333c66880b502e227b495287ff0f7e4b4454740b59996333c0018bc1016a333c66480671992000c5e0824f04a640946518ccb199e1a342f288ef070e1a9c3fb87fd0ec21e943158cb320fe18c45478cd1242212a4302901907da11cc0aac15504e50206040838c82eb020425f4173810209ba0b6c081266d05a6040830482ab020436a414181021eaa007c081001d04e6040936e824b02043f24121876e006a008c125002221f4557401180220484092825304a2106440087870ffe1c7c3fa920f048204e43458043028241fc31886c082832cb4524812303fa556c17e840a824b0044001812517c605e43158bd30dfa2f540d8820911fa2f62008c00301a20f340908251000623b45a78141076e00420a0d07f0c4a18c41e58cac824305040aa800317c64a943fb8121024b18b4092415582f2000c0b48be317aa18ac3128bd313ae14bc0b688fd17b206c4259895d02a905b6001820882d305e40018169254a1fdc10487e682d3345409390ee8273000c125813902421fdc20c4139849604e4316812502833fd420c412580062f8c583864b024904e61258003048205e410484190fee1f9c5f1812594c22ef4209955a82431d849e580d082332cb45a98b4901ae292208bc4610e65044605d92e30ea5043e6f5891f15e9041e22b8422817b02f470f40ff8f6a52ba07ccd7701c22b7207bcb8116fa18a46df40f596c618b46bb40e1825603d206fcae1233635e2065cff50d4502ce3168c12815f34846e780b3170a02bc6e440b38c5a370a057c08101660e1c0018c190d4e1ff43d287f70ec2032c4ad8ae5233640646be80d51b3a370c23c8323015e444c184845b08a608dc1ca40b38166370a065cdcf0006289c60c887d15c902be0bc80cb190602bc6be8dcf0c5a2e140208d9d08aa3722065c3870167019c6e740af8ab6000c6be8ae51832373caaa86a309f21fda050c88505920b348b9408f9e1a249404789f70d9a1aa400182eb108e028410783d50a1e0c6c51289ab00c62862050ca35011e27dc36680a10d0a16a448983f48143000c17583510d4228644d685451355023e7868a410d52023c512800305d610041f089ab035e3cfc7f487f1271a083c1b8847709722882047ca410962000c1758401014211dc7228371011e3c32050cf0d00060bac4d5848f1026100404783712b4e2354510804d13c9023e0d88924810f0f14acb8434810b07e42e540838d1607e486c4081811e02043fb80868103032c00187750102020c0428efd11a102060478081010f4b24435408181421fdc04380030eea020486e80f90eea023c059806681031dd43958081015e219445940af811e019c3ba872b010602140658851015e18b41e783b90cd221e2065c77510c9020604180811186) (ReplayFast.packedGroup 6 0xcaa055c8d700b9019602e85a901960194772811b00ce22f48358c9280cb019c0078053019613440328a83192631dc2e98e5880cb003c00886a50fee1fd43dd87b300ca14fc2bb9291035e2522032ce3b1b550176021824b00ce014c0b180ca80a7032c008805d00a6010c12580670156010c1258067254a1fdc3b08fd5190a318428e92f280a7019c02e80cb00d6014c07b92a505ae1fdc3b0806481ef324c57b8f83146d014e02e80cb00ce0f0c0298e2f0d16037c68781491d61037e0338c8515ce131c0b84053878600dc2d483d50d9a3ac4ab1831b092a014a055d10b1925017636783d50196019c035805d19260d3c348910b2582092c08d85ed025a010a02ec0370196017406f83d5030e065c00785a712ee4f240d780aa81bf019c71d8a8280bb00dc36783d50196019c008864b2ac6065c2d38523001e092c02e868b01be2b0c96b8ab481bf00dc36783d52ac6148c125864b0196019c813910b18d9017657b8d8d00ba357a065c06b00ce032c58883470d9a30ac5d980f70c5e037c5f640f782ba0d1c3668c2b184a4b243fa920f0c79032e035806718564a943fa920f0196057407ac3470d9a18f461540cb802201ac366806718564a943fb86d717660d04065915701bf177c5db40cb806e0f5436686f3001e019c0dd864b17da1fec5fe40bfa8520042057d3cb06a2047a007c00f015e226a007c00f0d9600dc05f80af001e000c60b895906a23704312862b1b96353c354956d005e366c01b800d0d321aa4ab6802f0a5e1794008907f08f218c411a878b207e35c205fc0af0196023a059c459002102be06f86a70fee02fc05780b3152602d427c8ce2817f000c05980df178902be001800f01ee1a9c3fb80af0086092c9da87610fa21f9c1b4811b0cbe02fc25040af801e03d407b86a70fee1d841fc811b27960d443fa95550f1e189429c94bd0bca02cc0578ce5023f20043c387f70eea4b649f894e5282103d6007800301662f1448781f301e903e61ed86f681ef000c6098add0d4e20040598ce3091e02ba070c90f046a047a065c011019602cc07b8ce703fa03840918e45015d03deaaa80cb292e038600180cb01662f1460b95550d4a20043c395cb015d032e0658acd15c62b7c0078add0c5a18ac1918a4f0dc22ac2065c0cb001e2b8caaa80030d4a1fdc3b08a6902f23b9c1b9811b251a29fa065cae3000629a40938951157d003e059800301c22f1454988f519c2339c8cd80b519c6032c31686a7166a1fdc3fa80410ec2334c80c868f0c560fe49e5887d196e046c094824f0bee27c47d294bd00220cf41dd854124d63394243800f0a3e11e4191875d2a4a46d2070c0af01c236ec56d80030b0a0572070c00301c229a460b820301eb2f3405740e181be2b8c1018dc1015e14f4722862b1b36046c0958d4f112a35ea06fd381015d032e059809700ce31f2059c0b301be032c5bd862d1b71037e06592890196038412092d281970484057818101c102ce05981210d4e1ffc3df80af10120cac1ed8631298a3ea40f985190b9d02ce0658121015e038400180b301be2dbc40495cf07b607cc7a640df82421a9c3ff87bf0fee1dd4057862d15ba0d4483594050b96070416783d0816702cc58640cb8196130406f80f70b520484057884b20d5037e06580f7024203e407a862d2336293a065c03701ee038406f8121015e1a2c1ea88630196092c36683412ac6010c7498fb309d6138c27481a90c820edc09e93ac81ef000c0708121182618b458686a70fea483c057868b076e006c0da824c81bf000c06f89d70c4a304a06fc0e101be010407b40df8242037c31280f982420d4407c41278246049c55f412181c2000c44d83d502d20d0419d8121011d05a66dd8003182e2b8c0b4808f024607fc48583f882d3226c0708003182e2b8c1a083d507723ac46878dfd07b607cc0b48d7b02fb0de42dd416982561632096d2150f1d0386096816901c22b8c6408dc11af60d3c00884591ca903860b4812d00ce31f456e8d77069e03820b4c12d02d2019c63e80af22164a940be824b0fee53c43ba856082fb2df4057910b254a1fdc167877503a905a66e093bd0cea0f54366830d062904b60018c1700ce304a092d57f1ace357a04bc38700ce025c021824b0232000c8858bc8812f0e1c0338119012e335c0dc87f511c233e208fc39907b1025e08c838700ce000c5e4834f152e025c348919b023e02d401385470c1e0d6a08fc8fb2336525405a8e3713e504663488003257a09c41c3806718562bdc34887610eea1604380949881d3000c615408184ba2bd201bc03705463be2038c2fb03b100de70980810d0a046401b8eeb1e26118c562843b1c1e132471a87251ff239ac72580e91d6500de0408eeb02321f8c08c801109263cac75b85831cd6192479782ff006e1a14343811f0802513c038817902fa423c725411f823200442498f2b0c923cbc79285011d6e160c73582ff1df20a6475981250dba3a7208cc0110d0a0464231811e8233004408f8f1d0d0a04b400884910d7219943358f2b0a1214bc26c84750b124a8c0f340e985a2072206ac0e918d9029e17f81d881030a7c77c401181aa020405383ef0232019c35387f710020f3431280110a5e34dc55586a109f23444585848f195904660018bde814f0fbc04080d500ce000c35387f70fea))) (q (ReplayFast.packedGroup 6 0x4b7c455406380ce00fc1ea8339121a0edc00186cd275a006c1f983f1076614ac2eb91bd103a034201fc06300ce1b34312803f00060edc1a3801b0c5a02f403483b31bfa20241ed837f0092109a034c06300ce1a9c312803f0c5a02f41a380030d9a1fd490780d90c7a01a206cc6a70fee1d8406c8ab30085036606c80630d9a019c3538625007e18b405e8003076e006c1a387f5241e18f44de40d980c6019c36686250c5a02f41a380cf9bfa0aec1bf40bd80060edc00d86a70fee1d8412089d713824f2c12588d7008500fe316800300c6019c1db801b0c4a1a9c3fe87a50fee1dd43b087f5162e2e844e283f92796092c5ce8a5b00861a342f294ab007e00440858b6d04d21d6c304847916f100fe01f8387232a04cc75a8e1f034e04041ed8173083a17a4a7594bd0a86003a042c68f08c9018e00186a710021e1c05e862d00c62c140818b1680c718b40318a472702296a031c6a70fee1d841fc811b2796093c12980bd00c6033c00885a90ffe1efc3fe87990c5a1fd480c85f70bf208445a0887f0d1656640428ee5297a2cec0438809240615041f6851f02d9018e31686a70fee018c3b080d914b652ac58b40d9817a18b4353862500c620043c380d9160a040e06b8a4281b31a9c3fb87610c5a0d449e584f9023e291a05ec6a7100202f400183d901b2169c08181212359040e312862d0242250c52b848f1741036600180cf8086092c35387f70ec24f2c29b40bd8c5a294459b86a710021e1c3fb87750ec2000c2538103171d020627a936b08f901ce02b8049043e0eec10e821702ca1a7c06c85890a2601cca0e82792a6101ce10f82170baa176c00182472786032a02fce930085012600186a70ffe1efc3fb876103e6012412585cb02fd0126024805f005e010c74981e50451012602b804900be086cac080cf0f2a3ea2024c04900bf000c02f40698c5a1a9c3fb86d70ec20574089839f14a1017e0f9805f25de057424f94cd0339017e02b81650d3e01042a381e526fa017c4a782bb0085018e05a938116d9002e031806919ee05a4005821f115a0202031c16900c6023c0da8af480c7018c2dd80631b5205a40348cf715ea01cc86e87211b1501ce13680631b5237ac355816900d233dc2d181c107aa2e540878c91077202f41ed8073101a43b4318824309664bdc31087152a1101ce6d4810f192201a467b86ab15ea168c0e083d50d9a05a43b094ab07f2090c6c5811b0966152403983470b3a04540b3837e817b0f1c05e880d059e3f8a087c06919ee1aac6f585a303820f540b483eb23ee02f44068243054e1dd442a95ac80c7018c648810f001e2bd46f583eb0d2e05a40cb8891023606a20cbc1691bd6362c09581a880c701a467b80111baa05a4ac080630d562bd40cb8d8b295654fc3b3844f06321efc19285a30b6e090c32283d501aa46f20cbc69f12fa224415d8205074d018e140806919ee0ee44be806306f206cc376821507e610aa031c00f02d2362c0318af481530f540e0406980d205a2040c90f04d901a6040800f080237ac0548af500d2074a054c081001e10046f58af5032e06bc5ca80a905a63cfa0e4d235295d071614c801a810310046f583ad010236a434a8af5000630a40c0c48f2b5102066f58081172a06042d68dd483032bd406b87810efe18bc3ba8629241e35740c08de6810337ac0b48401010239142d6806883831b3406541b9835e003a040c40115ea046c0958d8b0372375402a8891010106ee44a805083732bd40958d8b0236224457a8203001e06bc7f48dea801728d457a81b90376003c09183f9035e527c3af876703fa1ee43978cf700164a446d441bb946a2bd4091836512fa37ac1fc875f0ec223843c08c912b9616b422841b9946a362c0dc88430b5a36a20dcca35001e362c57a812309b906d61a8812306d61d9c3df92d11ba906a61fc86eb0ebd068e0968242832f003c57a825d19ee0f8402a8d8b035e05a40c3c12b0fe106062a794eb034e0e5a054c0a9276105a60018c2882c7169c07b40e383ea1782043c087196a18ac66b408780062f0c66e8cdf20d6335c04385e501c5021e0b1811b1f4a337c66e82bf00062f0c02b86a70fee335c3168b330fea483c3ba808713de23cc0b4824b06ce1fac19e85390f1e108466a862519b607ec01680d3034e3ad41538ecf0c7905a666e800317863fd4353416380062f0c5488cdd233602d2043ca91000621f45e14037806e021a0a5c03704bd052601b83b4826f00dc09b413d806e10e2096c0370a4104a601b840c824f00dcab64121806e3b5a07bc03712ed037e01b921281ab00dc70b40cb806e1afa055c14b0691025e606812315ad01961ff8c0480bb168c007405780ce014e0298057012e311202bc0530006025c5418bb30b0a324a029c067019632343fb876107f2032c033805301ee015c3fa92a480af3c1c47080f680a7017403280d50a92014c2d688910b62007c98c805706f5014e03280d50a9201742d1806700a6037c0558b970c5237a42ab80cd819a08b2055c0df09a2262c0338c85078602aa06fc06700ca03542a4805d0b46014c0658ee5053a046c22f88bd00ae385206ac06b00ce032c06a869127ae0fe471d85ec81ab01ac03380cb18da03544a840ab868e019c649868b10120f6c84c842680cb019c0658065015638bc06f92f3047e) (q (ReplayFast.packedGroup 6 0x67410f8ebf119d031602182c5000600045e480b98022055c041c00100062f2495288010f0e1ffc3df8a6d11821a2c0ae8ddb018e020cacc8fc71f920fa409c40b58086000c0008a6d009a015a054c00101d101360008c2b0d4e20043c3804d1812026c00781b1018a057406b8bc881371a9c3fb87bb295d01360008c2b118a1aa4026802f023a2ff4093800f007e0572042c0011b1a02d45fe8565158501f6000815d1d6a06bc573407985be010a033c12b01d501863fa920f0fee1eec030807880cb0004001851080c34814306882280974a943fa920f0002012496f8a9680934a943ff87bf0fee1dd4000800314da501412594f1054e246c70f40478002455ca028124807f4a943ff87bf0fee1eec36b890880431a9c3fa87b325650006315806700021894010803f008e012c86e8003001e019c35387f70f76008401f8041000201245f394af14c5012e35387ff0f7e010c1258cc1151a32f4a0286a9177e0f5c19f8c3513d64b4465c4047808e0126000804313361a9a023d381000600045fa402180221a9c3fb86d70ec21f4400080030086092c02385fb004219742ae4047a796041a010cf3525e100060258625008e0084024800106ca019c35387f70ec200fc257886d15aa0fe40178041023630041408ee30be604f2025c6250042168c35580490002019c35387f7100200fc025804109f201f46ca404b800218940238021009200fc8cd8d6f21ba021c9c08db4808f189402580470d4e1fdc36b80111f6a0084024803f0c4a2b1c9c090dd1535011e35387f70dae00447da80210b461aac0008761100200fc030807d008e019203ec48f015202d2032c89100410186312804b8d4e1fdc00886d71f6a1a9c3fb876100020fe408d8021009222446ca402180021a9c3fb87610fea003c9e580210bee0212010c0670d4e1fdc01f80210dae00440078263009201940308067007e010400086a70fee1d849e5824b0092200403e848f0c4a012c66d407d8092019c01f80410c4a36d2032c0670d4e1fdc3b0800107f2046c01086d70022003c131804900ca048c03e8a1b1ae60eec0b28073033501f635387f70eea000400781af10de0f6c3b083f9024600fc36b801104c60124400848f016a53b404d4065807e01863128ac700822b52025c3b701b1008635387f70ec20004010804782360fe2014ce230b52011c01483bb0ad60a3c41a40298ab20192010c049007e012c01380150052008423480610fde213c03f90eb01720b0c39c406180ce0184025406581e21fbc35e90ea80c30eec0af828f12a60e949e3947e8043012c01080270b5210ca025c06d001e004400080670d4e1ff43cc87f7007e0184227804b0c4a3cd4032802b08d2010424b800100920044033827706be092c35387f70eea1d843fa83f900fa09242f18671010a2b5409181af143e03e4437407d854e3ad40d78ad508f22be2032c6a70fee000479a824b0c4a1b5c008800f04c601243ba8801007e01946ca8ac7091e06bc26b80b480cb1a9c3fe87990b523e9401684990a3245d2030c6a70fee00043b08ab300ca06f403383870d4e1fdc3b08001002201243f783bb054201f475f9195046e01841b5835301a101861dd919500220e1c8ea911b02020182068d1d500c30184229845b02aa0bec8dc407d80ce1fbc1dd803f0d4e1fdc00880010ec20e1c162828f232a018411b807d235641f48d3910708a6116c17d810102a901f6312813280cb00fc032833d04b5019601f800106ca01247d986a70fee1b5c008800f04c61dd48758fa5016a034417782a720da0192024c6a70fee0004024824b1fc501a643d852f0d96071a024c1030d520044000836500ce00fc19e819900d20eec024852f0d96049c0d8907f020a091c7948235013e0b8c81f81c3097611a40a1404980ce01a401f833d0332040c0008049051e019c0008103007e0cf40cc80690d4e1ff43cc804900da00441dd8387058a46548dc917f05f60f0475485f90eb212640728328809300441dd86a70fee1d84152827907f2046c0d28049192a12240d082550a6609d2034c07d007e0cf40cc81030d5200041b2806701b601a4020801c81b70cf406d407d820600fc19e82a300fa036e2d3852f0d9606c4071810480fb019c01f833d033207ec081860b002200041b286a70ffe1efc3fb876100d2152c02085a9001e036c03e81050a321724075811b0ada045c199410585ea1adc0ac407d8b52089c04f810d10ba139c08d83c901d628c403e94f482071aa401f806707aa058c43183411f660704a788e9309d209f43838dfd1039036619c83d50359034619e803e817b0a8c371406980020d94034838b27020582034c76d0001018e2d1847f0239000600180d100c6000c03386a70ffe1efc01f81fb00d202f425981b1023a1aec000809f26b2261a000c151081253ac0008e89255a19c42ff40bd85ca00fc033800300c601a405e802f1dc61aa4093804d03f6036415381030656202431883db0c061a7c01687c7020a05acade83a882071a9c3fb800f0dae1dd40a080650bf20d5a06cc1c300ce000c0318069007e0cf435480bd009a00bc178812705da027c12580450f8e0504082816b101256f4a2940bd80c6000c00786a70fea1ecc90787f70f76004405e8a75295e303a05ec00f25be2f2c187808680d31a9c3fa920f11a6) (ReplayFast.packedGroup 6 0x26c604401d807e1a9c0118001000a010c00787ff0f7e1fdc3b0801100a2092c001817f264a01246af40138d52001401f8c3500f206443114005807e015c02080050026007400885a900520a6c11d80318a5e0952014c2990009007600080231e32089c14c914c802700fc02b800504b20eec00089d10116218443481b92235001601f85a9006245d402b804109920004002809107ce007400983bb13a245fc117801f854204ba00ec057070e004412a878d051a0a7c19680390ed5004e01f85a9006245d4009802900ae0104001807f01e203bc35885e105460072002c031002600fc35387fd0f3200442d48003000a007c086844f092e11bc01a86130546404a01ac7ef0069007e002803f00ae004c00f85a9006245d43e3802900060eec4e88efb20263e5413b831b05c642b41248e1d1c4652fa002c03f0b5200c48ba802900ae01040368005063600ec174803507760ac44e8403b80220f9c3094035807e16a4018802900ae010400880230002038c78c822704760f22018c013007e007c02b86a70ffa1e641c3804100220b1400085190e2e005c22784e7093200ec0188ff7051a0a7c01a8ffb200e08c47b483c0806314bc16284c9007e004402b8013003e010438b8017089e146435387fd0f32000402c84990fa61bec39f803109b2391c00787ff0f7e1fdc3ba802300063c6411391350ba2095c119807c807700fc02b804100020164009801f0e2e005c03b81bf09ce132416280230006404c01d85b501e6036c00e4059802600fc00f805700821c5c00b84e7089e146435387fd0f32004426482c502f20eec0c78498802f00fc00f801100ae16a4001948b119215cc08686730a9a0eec17b8189071d004e01f801f0052015c02080110b52008c0018001002e004c00a805908c2027c24083bf09ea13cc2b983e705ba141409b803d071e04c4146829f1e32189c2988e0d0a360eba029d48b129645d41578974805300fc01484610d6e017c83086ad00ae01042d4823b00a601fc1dd89d104ee0354323807480a700fc2d48057008208ec00880530776035412a4053807e16a402b804104760044011800101aa30d478c82270791013e1dd8023054a09dc0ef802c80531adc8308057005207ec01f88c91dc61cca014c03f0b521ab435b8057008208ec0088003263215cc014814a8097152400740498d4e004400080611a89008e027800f007e1524011804b00ae1a9c3fb8775076e000c36683470036014c25780491ee653ac23081a71d1207ac1bf87ed05760f6c43782ea8093015c024805300060edc00d83470d9a012c01f8001019e11b2029c00300ae0edc00d83470046012c024803f00862d74a8b848b0da64c246fe889112ce02aa027c00300ae0edc00d83470d9a162c02586a70fea483c01f804f1bfa05f2027c001145218f451b402380ae0edc02480030002008c04680130112099c44783470141012e02b8241007e1694367800300962c2c201804d00a60e9c2e280c1009d014e02b803f00962c2c026800310f6013a026c46b007d012e2978057076e09041c38049080200fc02185ab28d646bc14d8283052a3e548ca94752372037415681328093015c1ea83390d4e0edc3fb877500920134125804b00a60bb40d682a71d7e0cd419040538d52013412583d5007e1b9c021404b809200fc02080030002012a026c0490d4e1fdc3b0803f0082000c00093cb009730240748e5307b653b2024c03f0082000c00080490496012c462940512fd012e01f80410006013a024c33900060664027403f809200fc000804b1426466c4d2404b807e49ec0258003010a1a9a025c04900060004026804b1425013600080030092020a025c01b076e015a024c053009600fc8cd8001000601344568f770802012427b404b8096182c029803f00020194353806701522a5a033d19b007d012e0578053000600040cf804b00cb00040328af6809700fc000804b00ce466c8928157152d019e35387f70ec200fc001800100ce2b9a025c04d007e466c02540af8002014c026803f000622b47bb92a50fee1d84a55804b0339014e0008d8d00a6544c40440538002014c1dd804d06720f544568171015e01cc9d440af800200446c695990d4e1ffc3df89371ad6394c2e581752371013602686a70006021402b8001009a2d9c6c6803f076e50141698347237102a63fb8761015d01360268001007e04ac00185ed254a02a408d801100ae1fd43d983bb0002294c05a829b05424daca3640b5877600040d08aa3029a2b444a4857a8153000400180839f5a01364a8803f80060004054868b14da0aa40268b11007e0bac7d68fc11d8a003c95291ad0c5e1fdc5f686d7112e167ca6a403f81520004154804d00062c44536801100a61a9c3ff91ad0c5e2fb4041815d007e20243d7800f07b630242a781dd0c1d020e0008003162218bc5f691ad0d52049c12083d8809b1a9c05a80010006020c5e48a6d0ffe1efc02b86cd00060004135804d048207cc5f680bf02b9020e05a82c500060004536840102322ecc0268bed00221a9c3fb86d70006000415480a90ff6020c9b0800f0b5a302205ac2c50006000405480b5179202e48ab40b58152000c00089d7016a48443198c24816b0f5405a83db05324eb205ac0a9000202d495287f5241e000c06294f10d9a014c07a826b076e)))) (q (q (ReplayFast.packedGroup 6 0x13ac0c5843b09ca3ecc14b81b6802b01ac04d808f0022002c22c807302e2017c00e928d0ece1efc96840098d9a0f542eb885f10c61e0c7d48093097a03240654007a1ba001c02085bb000e437403583d506821b342d28c3502420cec004933b0fde0edc0584007a1ba01ac1ea886306821b3400a85a5186a0484456800925ca1e0c00340098012512c8b4855928b1005603283d50d9a005417080191f52024c065831b092a1772019c62b0091006600a86cd05c2085410d8863103a008a00ac06500d600441ea886306821b34047801b082a01b418b80671f661fbc00a8657004604b4186864125ca396c1ef80a32aee0064019401580ca01ac047801b00ce3ecc3f7841507aa1b3432480ed0126032c18d895f26ee028c00a816f2485019e03581c5011d0196a628eb100ca0f0c368806680db0a64a7840679d6253141e1813e80cb0794a6240618c560212015c02b0d01015631280128047004c312800a80270294040807900ca003c011801300e20f84002806d09f6018402a804101a10196011801300e201b403c800313ae123c40980650a5e1b2c448903f02361dba032c00500da004c038802300ca569c033804100c103460328066814b18ac005406580ca004c03895cd004501b6009807100da019403c802302a6035a036c5970046004c038807901a2003c03680a5091e1ec42d692b500c1034e40686c481a301e40368023002601c41f081af030e165a000c0010345002e000800a812f000404b40cf80021112047c001011d031e0008592818b000408440c180020dc205fc0010af902ee00085bc8173000431f40b58002103a006c001001902be00083888157000407d40a9800214a2053c0010b29029600085cc814300040a3409f800209b204dc00108ed02660009504812b00040ad408d80025122045c001113102260008c0c810b00045f9408380023522040c0011ac901fe0008cbe80fb000455c407b8002296203cc00115f901de0008bce80eb00045dc40738002300a038c00119fd01b60008d9280cf000464d406580023772030c0011b65017e0008c7080b700045b5405980022e3202bc001167d014e0008ba2809f000444f404d8002340a024c0011ad1011e0008db6808700046f0403f8002365a01dc001186d00e60008b28806b000454e403180022c02016c00116ed00a60008b14804700046f94021800229ca00fc00115ad00760008ac88027000400e800f000a01ac4eb8afd003e000400e800f00423774002806b13ae37cc48f80130b9a326c1dc80411d6236cc1ed84fa80430004002806b13ae00740078afd003e048c0ca401f835e527c48b87f0803b0004355800507aa1b3406585a30419005e000862d0015004e0008515011d00161218001807e004c02180570b5200140118003003a0eec00f80b100020a9432983d90195000601f801300860084230845f003e005c02b801d07761a9c3fe8799002216a400082770576014c417864c804300fc009804300ae00742d4948b004209dc4e84021807e00740098043053a007c02b83bb002216a400282a50caa08ec040401f803a00149b58017007e004c0218057077607a4000890f00422744117917f003e404a010c01d002e0084011800110d223ec1018960802f00fc009804300ae00741dd85a9004601cc00b845f08c200a4923818d045615b433982f710f65612014c03f0026010c2d4801d00e6001400b846120460f9c02b83bb002200a4152865504a900a601f80130086015c00e85a900e6001400b84612046117c35387fd0f32004400082770512014c4178417022e00b402780d30b3638fa00bc03f0026010c2d480170476015c1dd838f0021005e0098043007e16a4002936b00f60f9c00b4021807e004c0218057077600442d48005226237fc11d9149004202042fe86490caa4dac147914f227e3f9402d91948043004c898801103d20014010881b26d60a3c15080288043004c89881e9000a192432a80a5229e44fc0538fe4803b008c000801d1e32089c010914c80533f9489f80712329008601f80130086000c2ac85a9004239bc0108023003a089c0008f1900220a8c09840218046007411380011e32004c0218011004213643f182a30791008601f80130086008c00e822700023c6400885a9000a000c15186f107b2035413f80bb0b7d00760098043007e00140118003003a06ac01087711ae9008601f80130086000c2ac8023003a06ac28b800525ce35d200ec03f0026010c02b804d0a5e00442d48005003a141c2418080803b007401f80130086118429786cb000a008c001936b00fe04441ec80de803b00fc009804300ae01340018559090e00c400840138026015c001803f091a0014245848705360a640088255071e14bc344401380ae092c14180110d4e1fdc3b080010006004c9e58a6c80271a9c3fb88010f0e004c3b08001000a00fc00e8369024619841a6803500520d146e88a29057600846cf4035800a00045c889bf00424d5c5b8402982461a9c3ff87bf004600fc000862f265232ec67989f305760084043401d804600040018ddb012a209c61240138ec21cac0118001000a000c1b78a6d17922c446ed8095013240f2002c03f000a13fc0118001000a010c01f86a70fee1d84028826104b2092c001800f008e0ef400e85a500260e0408d836f14da) (q (ReplayFast.packedGroup 5 0x49c43a400180060002024c0c1228900060248067000200dc14e84d907c616a412380d48093019c2d48001001600dc024829d1dca1364004853305221894009832f0c3a193c40e81f101cd00a601480548093023c033800100160024297862d0032029c02c807b06020fe2014c8e9056e0cbc17984e10c45000601b80010c020fdc8f940018002019c001800b006e0f0c8be8007012a189471b80130be21b347a7803b26d2472a000c0670b52000c024805f0042001c005862d0032000405380a90052107c82c403b818a002c02e825107d600ea02fc01b009300dc1e291e2808318ac03e4037800600dc2d48041013d00de0058ee5008200dc1ae8e6902ca1d6c09d843b077602b49a2862d009e1fb201bc03706b900a608d802900f602a4a4f8005013e0334030871b00be012201bc00b1dca1a7c0208e69026a05943ad813b077210ec316804f05ed007600e92cf0cb2034a015c009013d0086004809f00360edc001802b001206ac318800d09b600dc010803b00ea06bc1f593c127da1b2201bc00b09b601ac1fc875f241e18b436080528057006c1db80030056169c01b890e80db000c00c406b80d6000c04d88ad002e02fa035c009013e046c77386cf11ae01ac047809700de006c20f830d00d901be46b808f02363e94773848700360edc86182a3001a018c0bd401b8036023a036c0130006002431480ce80cf027c003805080bb02d4029402780c2017425b800f004e4312008c49100210196037801080c711e4008400f8b3a003a030c4b3001d017e2dc800e80571aac0074025804a00aa00dc003003501262e192e10b810066030804900be00ec011802100c606c400c406380ee00840ae82030076008c00c853d00c6022200cc00f018e0064030c0090093005c014401980ee0064011807707c20124153800d0d26018431886c3101a1dd4a39866100390186145862080930f841e7877b10260124362405f80c2002a024c659003b163c00cc7c10f6e1dec4088396802b18ac03f40098d9a0d044318009002a058c5db8019268202743c14019801200540b1800700d65314758821f0136051405e40158012001c0508463002a531475885d501ee0a8c381401580120d043668015003202dc110817706821b3432b831f064d00661a086cd002a195c003846301420024035800b10c618940098193103a030c0f688ad0546023c04d81451e2e3d1200ac00907aa218c1a0852d0a6a389418b87a91a760d041ea80090a6a38942968015000e01ac45682a3011e051492140159d621ea4687400980d60024047801b076e001c00883d506821b3404d81451c9a032c00a909f08c6) (ReplayFast.packedGroup 4 0x32003c009000e0014015801d11ae008200ec02b0012001c2d480cd00020eac2d480010096018423a401b8c7204e2008c1af00390026005800300320d44004803f0166395401840098012006c0064009800600641a880110012002c04683e101660264920401b8d26000c00c80110012002c312862d0d8a203440987610eea1e1c9e583f91c3e026420292d9049e202a008c00b0c5a016c05980110006006405f924080230d440364001802200240248011005e000400d805103760d0c14e845f026a1314022401b8002004412c8339005e24344e880668023000c000800b006e151c033829d047a1894009862d004e006c01c400180ce000c008800b000218940098247112a046c354800b006e049c055862d004a00e2000c0010022002c028802f11d206ec14e80291c6d0096316801900ae014c934807a80230004001800b006e151c0048011012a031403388950c4a004c197862d004e006e029891f00f5004600083c322fd000602480210006012400480010a32002c01b85470036019c8de80550546004431680a8802316a400480370de204a4012905100b200ec7b18011226501667b3801122a101563668009083e105418d80fd00aa00ec3334055863603f437c401b803601260018037078a18041fb8ef1048e0154113804880ab))) (q (q (ReplayFast.packedGroup 3 0x3400485a9003a000c2ac8017067a06ac1ee94590036052200bc0090002005c61a801b807a243a00bc4d51de5003629786cb000e179a002c003001618b4004800d0b52001c02789d1000a0384090400d800a00940048001002e00b400b800700ae023c03d80cf03fa022c00485a9003a002c34a800d0bca14bc013871d0f021f5c0c28183080e102c3028065029e0fa400d40278e561eec0e7809109e2126c9028060804b002c316805280430024000848f07c2204c31583c70105007600e8021000600640038009000200349fd806301760604043402180120004057401d801200040578009000e00041f0808700c6) (ReplayFast.packedGroup 2 0x21c01a804d0a7e1a5407f8576801f001c00680090002003c043803509f60132007c00300320014006800f0022001c05c81af0415003e001801900120004006800b003e00c429f869506a2569c96a880d0bea17dc79a400d8012012c2d4800b0c4a004c0308285001d0016004800d000a01a4011400d800a)) (q (ReplayFast.packedGroup 1 0x160058007002a00060078011000200141f080308003002400083e1008d00160038011001e001400683e1008602e40e4401180120004006801d000e) (ReplayFast.packedGroup 0 0x3003200040058033000a000400580210081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40406 : (runProg 6 (evenMask 217) (s40406,get4 s40406 0) p40406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40406 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R Z6978 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z773,(R (R Z4847 u100 100) u124 124),(R (R Z7845 u44 44) u108 108),Z773⟩,⟨Z1606,Z5378,Z1606,Z1606⟩,⟨Z2632,Z5980,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4205 u100 100),Z7110,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z4959 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,(R Z5486 u124 124),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z6268,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4456,Z7325,(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5056 u78 78) u124 124) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5649 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z6576,Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z4695 u115 115),Z7532,Z557⟩,⟨Z1338,Z5288,Z1338,Z1338⟩,⟨(R u111 Z2232 111),(R Z5769 u115 115),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3615,(R (R Z6814 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u78 78),Z7037,(R u65 Z28 65)⟩,⟨Z804,(R Z4874 u124 124),Z804,Z804⟩,⟨Z1649,(R Z5401 u124 124),Z1649,Z1649⟩,⟨(R Z2769 u118 118),Z6052,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4252 u127 127),Z7151,(R Z294 u78 78)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4991 u78 78) u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1885,(R Z5587 u100 100),Z1885,Z1885⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6348,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z447,(R Z4497 u100 100),Z7370,Z447⟩,⟨Z1177,Z5214,Z1177,Z1177⟩,⟨Z2052,(R (R Z5686 u100 100) u127 127),Z2052,Z2052⟩,⟨Z3443,Z6652,Z3443,Z3443⟩⟩,⟨⟨(R Z596 u108 108),(R Z4742 u78 78),(R (R Z7619 u44 44) u108 108),(R Z596 u108 108)⟩,⟨Z1386,(R Z5309 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z5797 u115 115),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3668,(R (R Z6859 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u115 115),Z7060,(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z4903 u124 124) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5435,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2854 120),Z6138,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4289 u114 114),(R (R Z7223 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R Z1074 u93 93),(R Z5014 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1920,(R Z5607 u127 127),Z1920,Z1920⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6424,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4583 u124 124),Z7437,(R Z487 u78 78)⟩,⟨(R u120 Z1223 120),(R Z5246 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2097 57),(R Z5716 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3495,Z6733,Z3495,Z3495⟩⟩,⟨⟨Z653,Z4780,Z7712,Z653⟩,⟨(R u84 Z1434 84),Z5342,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u111 Z2451 111) u127 127),(R (R Z5826 u114 114) u124 124),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3741,Z6895,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4084 u78 78),Z7084,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4940 u78 78) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R Z5458 u114 114),Z1756,Z1756⟩,⟨(R u57 Z2947 57),Z6204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4348 u114 114),Z7293,(R u7 Z342 7)⟩,⟨Z1108,(R Z5032 u78 78),Z1108,Z1108⟩,⟨Z1957,Z5625,Z1957,Z1957⟩,⟨Z3326,Z6498,Z3326,Z3326⟩⟩,⟨⟨Z523,(R Z4652 u114 114),(R (R Z7475 u44 44) u108 108),Z523⟩,⟨(R u121 Z1277 121),(R Z5267 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5745 u115 115) u124 124),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3564,(R (R Z6775 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z736 71),(R Z4807 u114 114),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z736 71)⟩,⟨(R u29 Z1557 29),(R (R Z5361 u100 100) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2506 u108 108),(R (R Z5852 u124 124) u127 127),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3823,Z6932,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z6992 u28 28),(R u1 Z13 1)⟩,⟨Z779,(R Z4853 u114 114),Z779,Z779⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5384 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z5996,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4224,Z7122,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4965 u78 78) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5492 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4464 u124 124),Z7334,(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z5197,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5659 u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3388,(R (R Z6588 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z574,(R (R Z4704 u115 115) u124 124),(R (R Z7574 u44 44) u108 108),Z574⟩,⟨Z1355,(R Z5293 u115 115),Z1355,Z1355⟩,⟨(R Z2239 u108 108),(R Z5775 u114 114),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3620,Z6832,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3988,(R Z7043 u28 28),(R u65 Z32 65)⟩,⟨(R Z808 u78 78),(R Z4883 u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1654,(R (R Z5406 u114 114) u124 124),Z1654,Z1654⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6068,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4263,(R (R Z7163 u44 44) u108 108),(R Z298 u78 78)⟩,⟨(R u29 Z1025 29),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1897,(R (R Z5592 u100 100) u114 114),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z457,(R (R Z4510 u100 100) u127 127),(R (R Z7379 u44 44) u108 108),Z457⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5220 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,(R (R Z5692 u100 100) u127 127),Z2058,Z2058⟩,⟨Z3451,Z6672,Z3451,Z3451⟩⟩,⟨⟨(R u29 Z602 29),(R Z4747 u78 78),(R (R Z7639 u44 44) u108 108),(R u29 Z602 29)⟩,⟨Z1390,Z5316,Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R (R Z5805 u114 114) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,(R (R Z6880 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4046 u127 127),Z7068,(R u65 Z64 65)⟩,⟨Z859,(R (R Z4925 u78 78) u100 100),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5439,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6152,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4306 u124 124),(R (R Z7244 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5019 u78 78) u124 124),Z1079,Z1079⟩,⟨Z1924,(R Z5611 u114 114),Z1924,Z1924⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6436 u44 44) u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4599 u114 114),(R Z7446 u28 28),(R Z491 u78 78)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5251 u100 100),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2115 121),(R Z5723 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3503,Z6743,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4787 u100 100),(R Z7733 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u29 Z1461 29),(R Z5346 u114 114),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R Z5831 u115 115) u127 127),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3762,Z6910,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4100 u78 78) u114 114),(R (R Z7091 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4944 u78 78),Z917,Z917⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5463 u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2951 121),Z6216,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4368 u127 127),(R Z7297 u28 28),(R u71 Z362 71)⟩,⟨Z1116,(R (R Z5037 u78 78) u115 115),Z1116,Z1116⟩,⟨Z1965,(R Z5631 u127 127),Z1965,Z1965⟩,⟨Z3339,Z6516,Z3339,Z3339⟩⟩,⟨⟨Z532,(R Z4666 u124 124),Z7494,Z532⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5273,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2180,(R (R Z5752 u124 124) u127 127),Z2180,Z2180⟩,⟨Z3570,Z6785,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R Z4826 u100 100),Z7771,(R u71 Z745 71)⟩,⟨Z1562,Z5365,Z1562,Z1562⟩,⟨(R u57 Z2515 57),(R (R Z5859 u114 114) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3833,Z6938,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z6996 u28 28),(R u65 Z19 65)⟩,⟨Z783,Z4860,Z783,Z783⟩,⟨Z1635,Z5390,Z1635,Z1635⟩,⟨(R u54 Z2725 54),Z6012,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z247,(R Z4235 u115 115),(R Z7129 u28 28),Z247⟩,⟨(R u84 Z1007 84),(R Z4982 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,(R (R Z5497 u114 114) u124 124),Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z6308,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u100 100),(R (R Z7349 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5202 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5668 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3422,Z6612,Z3422,Z3422⟩⟩,⟨⟨Z580,(R Z4720 u127 127),(R Z7590 u28 28),Z580⟩,⟨(R Z1365 u28 28),(R (R Z5298 u114 114) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5782 u115 115) u127 127),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3649,(R Z6841 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,Z7047,(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z4888 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R (R Z5411 u115 115) u127 127),Z1658,Z1658⟩,⟨Z2825,Z6080,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4274,Z7181,(R u7 Z317 7)⟩,⟨Z1046,(R Z5004 u78 78),Z1046,Z1046⟩,⟨Z1903,(R (R Z5597 u100 100) u127 127),Z1903,Z1903⟩,⟨(R u126 Z3199 126),Z6380,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z463,(R Z4535 u115 115),(R Z7401 u28 28),Z463⟩,⟨(R u120 Z1212 120),Z5237,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2071,(R (R (R Z5700 u100 100) u115 115) u124 124),Z2071,Z2071⟩,⟨Z3458,(R (R Z6700 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u29 Z615 29),Z4769,(R (R Z7656 u44 44) u108 108),(R u29 Z615 29)⟩,⟨Z1421,Z5320,Z1421,Z1421⟩,⟨(R u111 Z2431 111),(R (R Z5810 u115 115) u127 127),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3715,Z6887,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u78 78),Z7073,(R u65 Z68 65)⟩,⟨Z882,(R Z4930 u78 78),Z882,Z882⟩,⟨Z1714,(R Z5444 u100 100),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6172,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z334,(R Z4311 u127 127),Z7265,Z334⟩,⟨Z1088,(R (R Z5023 u78 78) u114 114),Z1088,Z1088⟩,⟨(R u54 Z1934 54),(R Z5616 u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4616 u124 124),Z7454,Z503⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5256 u100 100) u124 124),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2123 121),(R Z5731 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3519,Z6756,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4792,(R Z7742 u28 28),Z705⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5351 u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5838 u114 114) u115 115),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4115 u78 78) u124 124),Z7098,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4948 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1767,(R Z5471 u124 124),Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z6236,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4432,Z7302,(R u71 Z366 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5042 u78 78) u114 114) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),(R Z5637 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3353,(R Z6536 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z541,(R (R Z4674 u114 114) u115 115),(R (R Z7508 u44 44) u108 108),Z541⟩,⟨Z1317,(R Z5279 u114 114),Z1317,Z1317⟩,⟨Z2187,(R Z5759 u124 124),Z2187,Z2187⟩,⟨Z3579,(R (R Z6789 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4830,(R (R Z7783 u44 44) u108 108),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1584,Z5369,Z1584,Z1584⟩,⟨(R u121 Z2551 121),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3840,(R (R Z6942 u44 44) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,Z7009,(R u65 Z23 65)⟩,⟨Z794,(R Z4866 u124 124),Z794,Z794⟩,⟨Z1640,(R Z5396 u127 127),Z1640,Z1640⟩,⟨Z2757,Z6036,Z2757,Z2757⟩⟩,⟨⟨Z270,(R Z4245 u124 124),Z7138,Z270⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4986 u78 78) u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5502 u115 115) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3032 57),Z6328,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R (R Z4489 u100 100) u114 114),(R Z7357 u28 28),Z436⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R (R Z5675 u100 100) u115 115),Z2030,Z2030⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩,⟨⟨Z589,(R Z4735 u78 78),(R (R Z7608 u44 44) u108 108),Z589⟩,⟨Z1375,(R Z5303 u115 115),Z1375,Z1375⟩,⟨(R u111 Z2334 111),(R Z5791 u115 115),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3656,Z6848,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,Z7056,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4894 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5431 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2842,Z6120,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4283,(R (R Z7198 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1062,(R (R Z5010 u78 78) u124 124),Z1062,Z1062⟩,⟨Z1911,Z5601,Z1911,Z1911⟩,⟨(R u126 Z3205 126),Z6408,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z480,(R Z4567 u114 114),(R (R Z7419 u44 44) u108 108),Z480⟩,⟨(R u84 Z1219 84),(R Z5241 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R (R (R Z5707 u100 100) u124 124) u127 127),Z2083,Z2083⟩,⟨Z3472,(R Z6721 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u78 78),Z4774,(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1426,(R Z5325 u124 124),Z1426,Z1426⟩,⟨(R u111 Z2440 111),(R Z5817 u114 114),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R Z4069 u78 78),Z7077,Z87⟩,⟨(R u84 Z891 84),(R (R Z4935 u78 78) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R (R Z5452 u100 100) u124 124),Z1726,Z1726⟩,⟨(R u57 Z2940 57),Z6188,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4322 u100 100),(R (R Z7274 u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5028 u78 78) u127 127),Z1103,Z1103⟩,⟨Z1951,(R Z5620 u115 115),Z1951,Z1951⟩,⟨Z3322,Z6476,Z3322,Z3322⟩⟩,⟨⟨Z517,(R Z4644 u124 124),(R (R Z7464 u44 44) u108 108),Z517⟩,⟨(R u121 Z1265 121),Z5261,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,(R Z5737 u127 127),Z2131,Z2131⟩,⟨Z3547,Z6764,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4797 u124 124),(R Z7749 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5355 u100 100),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u111 Z2489 111),(R (R Z5845 u115 115) u124 124),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3787,Z6925,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4191,Z7106,(R u84 Z179 84)⟩,⟨(R u84 Z948 84),(R (R Z4954 u78 78) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨(R u121 Z2959 121),Z6252,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4447 u114 114),(R Z7310 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R Z5047 u78 78) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R (R Z5642 u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,(R (R (R Z6554 u28 28) u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z546,(R (R Z4686 u114 114) u124 124),(R (R Z7518 u44 44) u108 108),Z546⟩,⟨Z1328,(R Z5284 u127 127),Z1328,Z1328⟩,⟨(R (R Z2212 u44 44) u47 47),Z5764,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3595,Z6800,Z3595,Z3595⟩⟩,⟨⟨Z762,(R Z4837 u127 127),(R (R Z7808 u44 44) u108 108),Z762⟩,⟨(R (R Z1602 u93 93) u127 127),Z5374,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u54 Z2579 54),Z5964,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3860,Z6964,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z6982 u28 28),(R u1 Z6 1)⟩,⟨Z774,(R (R Z4848 u100 100) u127 127),Z774,Z774⟩,⟨Z1614,(R Z5380 u124 124),Z1614,Z1614⟩,⟨Z2633,Z5984,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4206 u100 100),(R (R Z7114 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4960 u78 78) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1813 u100 100),(R Z5487 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2964 121),Z6272,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4461 u124 124),(R (R Z7328 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5193,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z5652 u124 124) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,Z6580,Z3384,Z3384⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4696 u115 115),(R (R Z7535 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨Z1339,(R Z5290 u124 124),Z1339,Z1339⟩,⟨(R u111 Z2233 111),Z5770,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3616,Z6818,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3982,Z7038,(R u65 Z29 65)⟩,⟨(R Z805 u78 78),Z4879,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1651,(R Z5402 u127 127),Z1651,Z1651⟩,⟨(R Z2770 u118 118),Z6056,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R Z295 u78 78),Z4254,(R (R Z7154 u44 44) u108 108),(R Z295 u78 78)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4992 u78 78) u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1893,(R Z5588 u100 100),Z1893,Z1893⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6352,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R Z4498 u100 100),(R (R Z7373 u44 44) u108 108),Z452⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨(R Z2053 u56 56),(R (R Z5687 u100 100) u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3445,Z6656,Z3445,Z3445⟩⟩,⟨⟨(R Z597 u108 108),(R Z4743 u78 78),(R (R Z7623 u44 44) u108 108),(R Z597 u108 108)⟩,⟨Z1387,(R (R Z5312 u124 124) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R Z5800 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3689,(R (R Z6865 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4042 u124 124),Z7061,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z4921 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2855 120),Z6144,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4291 u114 114),(R Z7228 u28 28),(R u71 Z327 71)⟩,⟨(R Z1075 u93 93),(R (R Z5015 u78 78) u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1921,Z5608,Z1921,Z1921⟩,⟨(R (R Z3233 u61 61) u64 64),Z6428,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4584 u124 124),(R (R Z7440 u44 44) u108 108),(R Z488 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5247 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),Z5717,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4782 u124 124),(R (R Z7714 u44 44) u108 108),Z654⟩,⟨(R u84 Z1437 84),Z5343,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u111 Z2452 111) u127 127),(R (R Z5827 u114 114) u127 127),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3756,(R (R Z6897 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4092 u78 78),(R Z7085 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z4941 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5459 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6206,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4362 u124 124),Z7294,(R u7 Z343 7)⟩,⟨Z1110,(R (R Z5034 u78 78) u124 124),Z1110,Z1110⟩,⟨Z1959,(R Z5626 u114 114),Z1959,Z1959⟩,⟨Z3328,Z6500,Z3328,Z3328⟩⟩,⟨⟨Z525,(R Z4654 u115 115),(R (R Z7479 u44 44) u108 108),Z525⟩,⟨(R Z1282 u93 93),Z5269,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5746 u115 115) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3566,Z6779,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z739 71),Z4809,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z739 71)⟩,⟨Z1558,(R (R Z5362 u100 100) u127 127),Z1558,Z1558⟩,⟨Z2507,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2507,Z2507⟩,⟨Z3824,Z6934,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z6993 u28 28),(R u1 Z15 1)⟩,⟨Z780,Z4855,Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5385 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z6000,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4229 u114 114),(R (R Z7124 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4979 u78 78) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u115 115),(R Z5493 u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3019 57),Z6296,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4466 u127 127),Z7336,(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5198,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R Z5661 u100 100) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3390,Z6600,Z3390,Z3390⟩⟩,⟨⟨Z575,(R (R Z4707 u115 115) u127 127),Z7581,Z575⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2295,(R (R Z5777 u114 114) u124 124),Z2295,Z2295⟩,⟨Z3642,Z6833,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3990,Z7044,(R u65 Z33 65)⟩,⟨Z809,(R Z4884 u115 115),Z809,Z809⟩,⟨Z1655,(R (R Z5407 u114 114) u127 127),Z1655,Z1655⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6072,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4264,(R (R Z7169 u44 44) u108 108),(R u7 Z304 7)⟩,⟨(R u29 Z1032 29),(R (R Z4998 u78 78) u100 100),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1898,(R (R Z5593 u100 100) u115 115),Z1898,Z1898⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6368,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4512 u100 100) u127 127),(R (R Z7384 u44 44) u108 108),Z459⟩,⟨(R Z1206 u56 56),(R Z5221 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2059 120),(R (R Z5694 u100 100) u114 114),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3452,(R (R Z6674 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z4749 u78 78) u124 124),(R Z7644 u28 28),(R u29 Z605 29)⟩,⟨Z1391,Z5317,Z1391,Z1391⟩,⟨(R Z2396 u78 78),(R (R Z5806 u114 114) u127 127),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3708,Z6884,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4054 u78 78),Z7070,(R u65 Z65 65)⟩,⟨Z864,(R Z4926 u78 78),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5441 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6154 u44 44) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4307 u124 124),(R Z7252 u28 28),(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),(R (R Z5020 u78 78) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1925,(R Z5612 u115 115),Z1925,Z1925⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6448,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4600 u114 114),(R Z7448 u28 28),(R Z492 u78 78)⟩,⟨(R u120 Z1228 120),(R (R Z5252 u100 100) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2117 121),(R Z5724 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3505,(R (R Z6744 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4788,(R Z7736 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5347 u115 115),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z5833 u124 124),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3763,(R (R Z6913 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4103 u78 78) u115 115),Z7095,(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z4945 u78 78),Z928,Z928⟩,⟨(R Z1763 u114 114),Z5466,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2952 121),(R (R Z6218 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4421 u100 100),Z7298,(R u71 Z363 71)⟩,⟨Z1119,(R Z5038 u78 78),Z1119,Z1119⟩,⟨Z1968,(R Z5632 u114 114),Z1968,Z1968⟩,⟨Z3341,(R (R Z6518 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z535,(R Z4667 u124 124),(R Z7502 u28 28),Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5275 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),(R Z5755 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3572,Z6786,Z3572,Z3572⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4827,(R (R Z7772 u44 44) u108 108),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u29 Z1566 29),Z5366,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u57 Z2518 57),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,Z6939,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R (R (R Z6997 u28 28) u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z784,(R Z4862 u114 114),Z784,Z784⟩,⟨Z1637,(R Z5391 u114 114),Z1637,Z1637⟩,⟨(R u54 Z2726 54),(R (R Z6014 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z267,(R Z4236 u115 115),(R Z7130 u28 28),Z267⟩,⟨(R u84 Z1008 84),(R Z4983 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R (R Z5498 u114 114) u127 127),Z1831,Z1831⟩,⟨(R u57 Z3029 57),(R Z6312 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4478 u100 100),(R Z7353 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5204,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5670 u100 100) u124 124),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3424,(R (R Z6614 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z583,(R (R Z4730 u124 124) u127 127),(R Z7592 u28 28),Z583⟩,⟨Z1370,(R Z5299 u114 114),Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5784 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z6843 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R (R Z7049 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z4890 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5413 u124 124),Z1659,Z1659⟩,⟨Z2836,Z6084,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),Z4275,(R (R Z7184 u44 44) u108 108),(R u71 Z318 71)⟩,⟨Z1050,(R Z5005 u78 78),Z1050,Z1050⟩,⟨Z1905,Z5598,Z1905,Z1905⟩,⟨(R u126 Z3200 126),(R (R Z6386 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z469,(R Z4547 u124 124),Z7404,Z469⟩,⟨(R u84 Z1213 84),Z5238,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u120 Z2072 120),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3469,Z6713,Z3469,Z3469⟩⟩,⟨⟨Z621,Z4771,(R Z7689 u28 28),Z621⟩,⟨(R u84 Z1422 84),(R Z5321 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 Z2432 111),(R Z5812 u124 124),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3716,Z6888,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u78 78),Z7074,(R u65 Z69 65)⟩,⟨Z884,(R (R Z4931 u78 78) u114 114),Z884,Z884⟩,⟨Z1715,(R Z5447 u100 100),Z1715,Z1715⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6176,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4312 u127 127),Z7267,(R u7 Z335 7)⟩,⟨(R u54 Z1089 54),(R (R Z5024 u78 78) u115 115),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1937,Z5617,Z1937,Z1937⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4631 u115 115),(R (R Z7457 u44 44) u108 108),Z512⟩,⟨(R u57 Z1245 57),(R (R Z5257 u100 100) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R Z5732 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3521,Z6757,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u114 114),(R Z7743 u28 28),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5352 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2482 111),(R Z5839 u114 114),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3780,(R Z6922 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4116 u78 78) u124 124),Z7099,Z163⟩,⟨(R Z942 u20 20),(R (R Z4950 u78 78) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,(R Z5472 u127 127),Z1768,Z1768⟩,⟨(R u121 Z2956 121),Z6240,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4436,(R (R Z7303 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R Z1127 u118 118),(R (R Z5043 u78 78) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5638 u114 114) u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3355,(R Z6544 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z543,(R (R Z4675 u114 114) u115 115),(R Z7512 u28 28),Z543⟩,⟨Z1322,(R Z5280 u115 115),Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R Z5760 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3589,Z6793,Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4832 u114 114),(R (R Z7787 u44 44) u108 108),Z758⟩,⟨Z1585,(R Z5371 u124 124),Z1585,Z1585⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z5871 u124 124) u127 127),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3854,(R Z6949 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R (R Z7018 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z801,(R Z4867 u127 127),Z801,Z801⟩,⟨Z1642,(R Z5397 u114 114),Z1642,Z1642⟩,⟨Z2761,Z6040,Z2761,Z2761⟩⟩,⟨⟨Z285,(R Z4246 u124 124),(R (R Z7141 u44 44) u108 108),Z285⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4987 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,(R Z5504 u124 124),Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z6332,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R (R Z4490 u100 100) u114 114),(R (R (R Z7358 u28 28) u44 44) u108 108),Z440⟩,⟨(R u71 Z1172 71),(R Z5210 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R (R Z5678 u100 100) u124 124),Z2035,Z2035⟩,⟨Z3430,Z6636,Z3430,Z3430⟩⟩,⟨⟨Z593,(R Z4738 u78 78),Z7612,Z593⟩,⟨Z1379,(R (R Z5305 u115 115) u124 124),Z1379,Z1379⟩,⟨(R u111 Z2336 111),(R Z5794 u124 124),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3658,Z6849,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,Z7057,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z4896 u115 115) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5432,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2843,Z6122,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),Z4284,Z7204,(R u71 Z322 71)⟩,⟨(R Z1070 u93 93),(R (R Z5011 u78 78) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1914,(R Z5602 u114 114),Z1914,Z1914⟩,⟨(R u126 Z3206 126),(R Z6412 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z481,(R Z4570 u115 115),(R Z7424 u28 28),Z481⟩,⟨(R u84 Z1220 84),(R Z5242 u115 115),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),(R Z5711 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3473,Z6725,Z3473,Z3473⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4776,(R (R Z7701 u44 44) u108 108),(R (R Z649 u78 78) u93 93)⟩,⟨(R u84 Z1428 84),(R Z5326 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z5821 u124 124),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4072 u78 78),(R (R Z7078 u44 44) u108 108),Z88⟩,⟨(R u84 Z892 84),(R (R Z4936 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1728,(R (R Z5453 u100 100) u127 127),Z1728,Z1728⟩,⟨(R u57 Z2941 57),Z6192,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4330,(R (R Z7279 u44 44) u108 108),(R u7 Z339 7)⟩,⟨Z1104,(R Z5029 u78 78),Z1104,Z1104⟩,⟨Z1952,Z5621,Z1952,Z1952⟩,⟨Z3323,(R (R Z6480 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4645 u127 127),Z7468,Z518⟩,⟨(R u121 Z1270 121),(R Z5262 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z5739 u114 114),Z2136,Z2136⟩,⟨Z3548,Z6768,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R Z4798 u127 127),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u7 Z719 7)⟩,⟨Z1553,(R Z5356 u100 100),Z1553,Z1553⟩,⟨(R u111 Z2490 111),(R (R Z5846 u115 115) u127 127),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3789,Z6926,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4192,Z7107,(R u84 Z181 84)⟩,⟨(R Z969 u115 115),(R Z4955 u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1787,(R Z5480 u127 127),Z1787,Z1787⟩,⟨(R u121 Z2960 121),(R Z6256 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z386,(R Z4448 u114 114),Z7313,Z386⟩,⟨(R u7 Z1135 7),(R (R (R Z5049 u78 78) u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R (R Z5645 u115 115) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,(R (R (R Z6556 u28 28) u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R Z4687 u114 114) u124 124),(R Z7524 u28 28),Z547⟩,⟨Z1331,Z5285,Z1331,Z1331⟩,⟨(R Z2213 u44 44),(R Z5766 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3596,(R (R Z6802 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z768,(R Z4838 u100 100),(R (R Z7814 u44 44) u108 108),Z768⟩,⟨(R (R Z1603 u93 93) u127 127),Z5375,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5968,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3861,(R (R Z6967 u44 44) u108 108),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z6985,(R u1 Z7 1)⟩,⟨Z777,Z4849,Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5381 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z5988,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4212,Z7119,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4962 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5488 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6276,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4462 u124 124),Z7332,(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),Z5195,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5656 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3385,Z6582,Z3385,Z3385⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4702 u115 115) u124 124),(R (R Z7548 u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨Z1340,(R Z5291 u127 127),Z1340,Z1340⟩,⟨(R u111 Z2234 111),(R Z5772 u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3618,(R Z6819 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3984,Z7040,(R u65 Z30 65)⟩,⟨(R Z806 u78 78),(R Z4881 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,(R (R Z5403 u114 114) u115 115),Z1652,Z1652⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6060,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z296,Z4256,(R (R Z7159 u44 44) u108 108),Z296⟩,⟨(R u84 Z1017 84),(R (R Z4994 u78 78) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,(R Z5589 u100 100),Z1894,Z1894⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6356,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4506 u100 100) u124 124),Z7377,Z453⟩,⟨(R Z1203 u20 20),(R Z5216 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u56 56),(R Z5689 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3446,(R (R Z6658 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4745 u78 78) u114 114),(R (R Z7629 u44 44) u108 108),(R Z598 u108 108)⟩,⟨Z1388,Z5314,Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R (R Z5802 u114 114) u115 115),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3690,(R (R Z6870 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4043 u124 124),Z7063,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4922 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5437 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6146,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4292 u114 114),(R Z7238 u28 28),(R u71 Z328 71)⟩,⟨Z1076,(R (R Z5016 u78 78) u115 115),Z1076,Z1076⟩,⟨Z1922,Z5609,Z1922,Z1922⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6432,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u78 78),Z4594,(R Z7444 u28 28),(R Z489 u78 78)⟩,⟨(R u84 Z1225 84),(R Z5248 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2102 57),(R Z5719 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3500,Z6740,Z3500,Z3500⟩⟩,⟨⟨Z657,(R Z4783 u127 127),(R (R Z7719 u44 44) u108 108),Z657⟩,⟨(R Z1443 u124 124),Z5344,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R u111 Z2453 111) u127 127),(R Z5828 u115 115),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3759,Z6900,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4098 u78 78) u114 114),Z7086,(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4942 u78 78),Z907,Z907⟩,⟨(R Z1760 u100 100),Z5460,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2949 121),Z6208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4363 u124 124),Z7295,(R u7 Z344 7)⟩,⟨Z1113,(R (R Z5035 u78 78) u127 127),Z1113,Z1113⟩,⟨Z1961,(R Z5627 u115 115),Z1961,Z1961⟩,⟨Z3333,Z6508,Z3333,Z3333⟩⟩,⟨⟨Z529,(R Z4655 u115 115),(R (R Z7485 u44 44) u108 108),Z529⟩,⟨Z1288,Z5270,Z1288,Z1288⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5748 u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3568,(R Z6783 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4811 u124 124),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1559,Z5363,Z1559,Z1559⟩,⟨(R u57 Z2509 57),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3825,(R Z6936 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R Z6994 u28 28),(R u1 Z17 1)⟩,⟨Z781,(R Z4857 u124 124),Z781,Z781⟩,⟨Z1633,(R Z5388 u124 124),Z1633,Z1633⟩,⟨(R u54 Z2722 54),Z6004,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4231 u114 114),Z7127,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4980 u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,(R (R Z5494 u114 114) u115 115),Z1819,Z1819⟩,⟨(R u57 Z3020 57),Z6300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u127 127),(R (R Z7339 u44 44) u108 108),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R (R Z5662 u100 100) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3413,Z6602,Z3413,Z3413⟩⟩,⟨⟨Z577,(R Z4715 u124 124),(R (R Z7584 u44 44) u108 108),Z577⟩,⟨(R Z1363 u28 28),(R Z5296 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5778 u114 114) u127 127),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3644,(R (R Z6835 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,Z7045,(R u65 Z34 65)⟩,⟨(R Z810 u78 78),Z4885,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1656,(R Z5408 u115 115),Z1656,Z1656⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6074,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4266 u100 100),Z7176,(R u7 Z314 7)⟩,⟨(R u29 Z1038 29),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1900,(R Z5594 u100 100),Z1900,Z1900⟩,⟨(R u126 Z3195 126),Z6372,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z461,(R Z4529 u114 114),(R (R Z7388 u44 44) u108 108),Z461⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5235 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2064 120),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3454,Z6688,Z3454,Z3454⟩⟩,⟨⟨Z606,(R (R Z4750 u78 78) u127 127),(R Z7646 u28 28),Z606⟩,⟨Z1392,Z5318,Z1392,Z1392⟩,⟨(R u111 Z2428 111),(R Z5807 u115 115),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3710,Z6885,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u78 78),Z7071,(R u65 Z66 65)⟩,⟨Z869,(R Z4927 u78 78),Z869,Z869⟩,⟨Z1706,(R Z5442 u127 127),Z1706,Z1706⟩,⟨(R u120 Z2912 120),(R (R Z6156 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4308 u124 124),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1082,(R Z5021 u78 78),Z1082,Z1082⟩,⟨Z1928,Z5613,Z1928,Z1928⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6452,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z493,(R Z4604 u115 115),(R (R (R Z7449 u28 28) u44 44) u108 108),Z493⟩,⟨Z1235,(R (R Z5253 u100 100) u115 115),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5726 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3506,Z6748,Z3506,Z3506⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4789,(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5348,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5834 u127 127),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3764,Z6917,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u78 78),Z7096,Z141⟩,⟨Z935,(R (R Z4946 u78 78) u114 114),Z935,Z935⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5467 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2953 121),(R (R Z6220 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4422 u100 100),Z7299,(R u71 Z364 71)⟩,⟨(R Z1124 u118 118),(R (R Z5040 u78 78) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1971 u118 118),Z5634,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3351,(R (R Z6520 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z538,(R Z4668 u124 124),Z7503,Z538⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5276 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u108 108),(R Z5756 u115 115),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3574,Z6787,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),Z4828,Z7777,(R u71 Z748 71)⟩,⟨(R u29 Z1568 29),(R Z5367 u114 114),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u57 Z2522 57),(R (R Z5864 u115 115) u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3837,Z6940,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,Z7002,(R u65 Z21 65)⟩,⟨Z790,(R Z4863 u115 115),Z790,Z790⟩,⟨Z1638,(R Z5392 u115 115),Z1638,Z1638⟩,⟨(R u54 Z2729 54),(R (R Z6016 u44 44) u108 108),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z268,Z4238,(R Z7132 u28 28),Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4984 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5499 u115 115),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3030 57),Z6316,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4482 u100 100),(R Z7355 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5206 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R (R Z5671 u100 100) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3425,(R (R Z6616 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z584,(R (R Z4732 u124 124) u127 127),(R (R (R Z7593 u28 28) u44 44) u108 108),Z584⟩,⟨Z1372,(R (R Z5301 u114 114) u124 124),Z1372,Z1372⟩,⟨(R u111 Z2323 111),(R Z5785 u127 127),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3653,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,Z7052,(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z4892 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5414 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,(R (R Z6086 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),Z4276,(R Z7192 u28 28),(R u71 Z319 71)⟩,⟨Z1053,(R (R Z5006 u78 78) u114 114),Z1053,Z1053⟩,⟨Z1908,Z5599,Z1908,Z1908⟩,⟨(R u126 Z3202 126),Z6400,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z470,Z4562,(R (R Z7407 u44 44) u108 108),Z470⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5239,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2076 120),(R (R Z5703 u100 100) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3470,Z6715,Z3470,Z3470⟩⟩,⟨⟨Z638,(R Z4772 u100 100),(R Z7690 u28 28),Z638⟩,⟨Z1423,(R Z5322 u115 115),Z1423,Z1423⟩,⟨(R u111 Z2434 111),(R Z5813 u127 127),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3719,Z6889,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u78 78),Z7075,(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R (R Z4932 u78 78) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1723,(R (R Z5448 u100 100) u114 114),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6180,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R (R Z7268 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u54 Z1092 54),(R Z5025 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u54 Z1940 54),Z5618,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3319,Z6468,Z3319,Z3319⟩⟩,⟨⟨Z514,Z4636,Z7461,Z514⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5258,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2126 121),Z5734,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3545,Z6759,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z4794 u115 115),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R Z5353 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2484 111),(R (R Z5841 u114 114) u124 124),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3784,Z6923,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4118 u78 78) u127 127),Z7101,(R Z164 u20 20)⟩,⟨Z943,(R (R Z4951 u78 78) u127 127),Z943,Z943⟩,⟨Z1770,Z5474,Z1770,Z1770⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4437,Z7308,(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5045 u78 78) u114 114) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5639 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3357,(R Z6548 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z544,(R (R Z4676 u114 114) u115 115),Z7513,Z544⟩,⟨Z1325,Z5281,Z1325,Z1325⟩,⟨Z2189,Z5761,Z2189,Z2189⟩,⟨Z3591,(R Z6796 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z759,Z4834,(R (R Z7793 u44 44) u108 108),Z759⟩,⟨(R Z1600 u93 93),(R Z5372 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2566 54),Z5956,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3858,Z6950,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u124 124),(R (R Z7023 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z802,(R Z4871 u115 115),Z802,Z802⟩,⟨Z1643,(R Z5398 u115 115),Z1643,Z1643⟩,⟨(R Z2766 u118 118),Z6044,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z289,(R Z4247 u124 124),Z7146,Z289⟩,⟨(R u84 Z1013 84),(R (R Z4989 u78 78) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1876,(R Z5505 u127 127),Z1876,Z1876⟩,⟨(R u57 Z3034 57),(R (R Z6334 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z441,(R (R Z4491 u100 100) u114 114),(R Z7361 u28 28),Z441⟩,⟨(R u71 Z1174 71),Z5211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R (R Z5679 u100 100) u127 127),Z2041,Z2041⟩,⟨Z3433,(R (R Z6638 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4739 u78 78) u100 100),(R (R Z7614 u44 44) u108 108),(R Z594 u108 108)⟩,⟨Z1384,(R (R Z5306 u115 115) u127 127),Z1384,Z1384⟩,⟨Z2346,(R Z5795 u127 127),Z2346,Z2346⟩,⟨Z3661,Z6851,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u114 114),(R Z7058 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4899 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5433,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2848 u56 56),(R Z6130 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4286,Z7208,(R u71 Z324 71)⟩,⟨Z1072,(R Z5012 u78 78),Z1072,Z1072⟩,⟨Z1918,Z5604,Z1918,Z1918⟩,⟨(R u126 Z3209 126),Z6416,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z482,(R Z4571 u115 115),(R (R Z7430 u44 44) u108 108),Z482⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5243,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2089 57),Z5713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3489,(R (R Z6727 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4777,Z7705,(R (R Z650 u78 78) u93 93)⟩,⟨(R u84 Z1431 84),(R Z5340 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 Z2449 111),(R Z5822 u127 127),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3737,Z6893,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4074 u78 78) u100 100),Z7081,(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z4937 u78 78),Z895,Z895⟩,⟨Z1729,Z5454,Z1729,Z1729⟩,⟨(R u57 Z2945 57),(R Z6196 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4340,(R (R Z7283 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1105,(R (R Z5030 u78 78) u114 114),Z1105,Z1105⟩,⟨Z1954,(R Z5623 u124 124),Z1954,Z1954⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨Z519,(R Z4648 u127 127),Z7469,Z519⟩,⟨(R u121 Z1271 121),Z5264,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5741 u114 114) u124 124),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3550,(R Z6769 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z4800,(R Z7753 u28 28),(R u7 Z722 7)⟩,⟨(R u29 Z1554 29),(R (R Z5357 u100 100) u114 114),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2495,(R Z5848 u124 124),Z2495,Z2495⟩,⟨Z3818,Z6927,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4196,(R Z7108 u28 28),(R u84 Z184 84)⟩,⟨(R u84 Z997 84),(R Z4957 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z5482 u114 114),Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z6260,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4451 u115 115),(R (R Z7316 u44 44) u108 108),Z387⟩,⟨(R u7 Z1137 7),(R (R Z5052 u78 78) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R (R Z5646 u115 115) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,(R Z6568 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R Z4688 u114 114) u124 124),(R Z7526 u28 28),Z548⟩,⟨Z1336,(R Z5286 u114 114),Z1336,Z1336⟩,⟨(R u111 Z2226 111),(R Z5767 u127 127),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3613,Z6805,Z3613,Z3613⟩⟩,⟨⟨Z770,(R Z4839 u100 100),(R (R Z7823 u44 44) u108 108),Z770⟩,⟨(R Z1604 u127 127),(R Z5376 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2625,Z5972,Z2625,Z2625⟩,⟨Z3862,Z6971,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R (R Z6988 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z778,Z4852,Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5383,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z5992 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4216,Z7120,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4964 u78 78) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5490,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6280 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4463 u124 124),(R Z7333 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5196 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R (R Z5657 u100 100) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3386,Z6584,Z3386,Z3386⟩⟩,⟨⟨Z573,(R (R Z4703 u115 115) u124 124),(R (R Z7557 u44 44) u108 108),Z573⟩,⟨Z1341,(R Z5292 u114 114),Z1341,Z1341⟩,⟨Z2235,(R Z5773 u127 127),Z2235,Z2235⟩,⟨Z3619,(R (R Z6825 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3986,Z7041,(R u65 Z31 65)⟩,⟨(R Z807 u78 78),(R Z4882 u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1653,(R Z5404 u114 114),Z1653,Z1653⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6064 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4262,Z7162,(R Z297 u78 78)⟩,⟨Z1023,(R (R Z4995 u78 78) u100 100),Z1023,Z1023⟩,⟨Z1895,(R Z5591 u100 100),Z1895,Z1895⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6360,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4508 u100 100) u124 124),Z7378,Z456⟩,⟨(R (R Z1204 u20 20) u56 56),Z5218,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R (R Z5691 u100 100) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3447,(R (R Z6660 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z4746 u78 78) u115 115),(R Z7633 u28 28),Z599⟩,⟨Z1389,(R Z5315 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R Z5803 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3696,(R (R Z6874 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u124 124),(R (R Z7064 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4924 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5438 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6148,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4295 u115 115),Z7241,(R u71 Z329 71)⟩,⟨Z1077,(R Z5017 u78 78),Z1077,Z1077⟩,⟨Z1923,Z5610,Z1923,Z1923⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6434 u44 44) u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z490,(R Z4597 u114 114),(R Z7445 u28 28),Z490⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5249 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2112 121),(R Z5720 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3501,Z6741,Z3501,Z3501⟩⟩,⟨⟨Z663,Z4786,(R (R Z7723 u44 44) u108 108),Z663⟩,⟨(R u29 Z1458 29),Z5345,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2454,(R (R Z5830 u115 115) u124 124),Z2454,Z2454⟩,⟨Z3760,Z6901,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4099 u78 78) u114 114),Z7088,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u114 114),(R Z4943 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5462 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2950 121),Z6212,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u124 124),Z7296,(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5036 u78 78) u114 114),Z1114,Z1114⟩,⟨Z1963,(R Z5630 u124 124),Z1963,Z1963⟩,⟨Z3337,Z6512,Z3337,Z3337⟩⟩,⟨⟨Z531,Z4658,Z7490,Z531⟩,⟨Z1296,(R Z5271 u114 114),Z1296,Z1296⟩,⟨Z2171,(R Z5749 u127 127),Z2171,Z2171⟩,⟨Z3569,Z6784,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z4812 u127 127),Z7769,(R u71 Z742 71)⟩,⟨Z1560,Z5364,Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R (R Z5858 u114 114) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,Z6937,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z6995 u28 28),(R u1 Z18 1)⟩,⟨Z782,(R Z4858 u127 127),Z782,Z782⟩,⟨Z1634,(R Z5389 u127 127),Z1634,Z1634⟩,⟨(R u54 Z2723 54),Z6008,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4232 u114 114),(R Z7128 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4981 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,(R Z5495 u114 114),Z1822,Z1822⟩,⟨(R u57 Z3021 57),Z6304,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4470 u100 100),Z7346,(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z5201,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5666 u100 100) u114 114),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3415,Z6604,Z3415,Z3415⟩⟩,⟨⟨Z578,(R Z4718 u127 127),(R Z7589 u28 28),Z578⟩,⟨(R Z1364 u28 28),(R Z5297 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5781 u115 115) u124 124),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3645,(R Z6840 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u100 100),Z7046,Z35⟩,⟨Z811,(R Z4887 u124 124),Z811,Z811⟩,⟨Z1657,(R (R Z5410 u115 115) u124 124),Z1657,Z1657⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6076,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4271,(R Z7178 u28 28),(R u7 Z315 7)⟩,⟨(R u29 Z1041 29),(R (R (R Z5001 u78 78) u100 100) u127 127),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1902,(R (R Z5596 u100 100) u124 124),Z1902,Z1902⟩,⟨(R u126 Z3198 126),Z6376,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z462,(R Z4532 u114 114),(R (R Z7394 u44 44) u108 108),Z462⟩,⟨(R u84 Z1209 84),Z5236,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2070 120),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3456,(R (R Z6698 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u29 Z609 29),Z4768,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u29 Z609 29)⟩,⟨Z1393,Z5319,Z1393,Z1393⟩,⟨(R u111 Z2429 111),(R (R Z5809 u115 115) u124 124),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3713,Z6886,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u78 78),(R Z7072 u28 28),(R u65 Z67 65)⟩,⟨Z873,(R Z4929 u78 78),Z873,Z873⟩,⟨Z1712,(R Z5443 u100 100),Z1712,Z1712⟩,⟨(R u120 Z2914 120),Z6168,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4310 u127 127),(R (R Z7261 u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u54 Z1083 54),(R Z5022 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1931,(R Z5615 u124 124),Z1931,Z1931⟩,⟨(R u126 Z3306 126),(R Z6456 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z500,(R Z4614 u124 124),(R Z7452 u28 28),Z500⟩,⟨(R u57 Z1239 57),(R Z5254 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5730 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3517,(R Z6754 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4791,(R Z7741 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5350 u124 124),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R Z5837 u124 124) u127 127),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3775,Z6918,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4114 u78 78) u124 124),(R Z7097 u28 28),Z159⟩,⟨(R Z938 u20 20),(R (R Z4947 u78 78) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨(R u121 Z2954 121),Z6232,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4429,Z7300,(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),(R (R Z5041 u78 78) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),(R Z5636 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨Z540,(R Z4670 u127 127),Z7505,Z540⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5277,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z5757,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3575,Z6788,Z3575,Z3575⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4829,(R (R Z7778 u44 44) u108 108),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u29 Z1569 29),(R Z5368 u115 115),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u121 Z2550 121),(R (R Z5865 u115 115) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3839,Z6941,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R (R Z7005 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z791,Z4864,Z791,Z791⟩,⟨Z1639,(R Z5395 u124 124),Z1639,Z1639⟩,⟨Z2735,Z6028,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4240,(R (R (R Z7133 u28 28) u44 44) u108 108),Z269⟩,⟨(R u84 Z1010 84),(R (R Z4985 u78 78) u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5501 u115 115) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3031 57),Z6324,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4486 u100 100),(R Z7356 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5207 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5674 u100 100) u114 114),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3427,Z6628,Z3427,Z3427⟩⟩,⟨⟨Z586,(R Z4734 u78 78),(R (R Z7601 u44 44) u108 108),Z586⟩,⟨Z1373,(R (R Z5302 u114 114) u127 127),Z1373,Z1373⟩,⟨(R u111 Z2325 111),(R (R Z5788 u124 124) u127 127),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3654,(R Z6847 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,Z7054,(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R (R Z4893 u114 114) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R (R Z5417 u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2839,Z6100,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),Z4279,Z7195,(R u71 Z320 71)⟩,⟨Z1056,(R Z5008 u78 78),Z1056,Z1056⟩,⟨Z1909,Z5600,Z1909,Z1909⟩,⟨(R u126 Z3203 126),Z6404,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z476,(R Z4565 u114 114),Z7416,Z476⟩,⟨(R u120 Z1217 120),Z5240,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2078 u100 100),(R (R Z5704 u100 100) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3471,Z6716,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4773,(R Z7692 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨(R u84 Z1425 84),Z5323,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u111 Z2438 111),(R (R Z5816 u124 124) u127 127),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3722,Z6890,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u78 78),Z7076,(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R Z4933 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z5450 u100 100),Z1724,Z1724⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6184,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4320,Z7273,(R u7 Z337 7)⟩,⟨(R u54 Z1095 54),(R (R Z5027 u78 78) u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1943 54),(R Z5619 u114 114),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨Z515,(R Z4643 u124 124),Z7463,Z515⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5260,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u121 Z2128 121),(R Z5736 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3546,(R (R Z6760 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z4795,(R Z7747 u28 28),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R Z5354 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2488 111),(R (R Z5842 u114 114) u127 127),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3786,Z6924,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4120 u78 78) u127 127),(R (R Z7103 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),(R Z4953 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z5475 u114 114),Z1771,Z1771⟩,⟨(R u121 Z2958 121),Z6248,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4440,Z7309,(R u71 Z369 71)⟩,⟨Z1129,(R (R (R Z5046 u78 78) u114 114) u127 127),Z1129,Z1129⟩,⟨Z1977,(R (R Z5641 u114 114) u124 124),Z1977,Z1977⟩,⟨Z3372,(R Z6552 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z545,(R Z4680 u114 114),Z7515,Z545⟩,⟨Z1326,(R Z5283 u124 124),Z1326,Z1326⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5762 u114 114),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3593,Z6799,Z3593,Z3593⟩⟩,⟨⟨Z761,(R Z4836 u124 124),(R (R Z7799 u44 44) u108 108),Z761⟩,⟨(R (R Z1601 u93 93) u127 127),Z5373,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u54 Z2567 54),Z5960,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3859,(R (R Z6955 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u78 78),(R (R Z7027 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z803,Z4872,Z803,Z803⟩,⟨Z1644,Z5399,Z1644,Z1644⟩,⟨(R Z2767 u118 118),Z6048,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z292,(R Z4248 u124 124),(R (R Z7148 u44 44) u108 108),Z292⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4990 u78 78) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1879,(R (R Z5508 u124 124) u127 127),Z1879,Z1879⟩,⟨(R u121 Z3060 121),(R (R Z6336 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z446,(R (R Z4494 u100 100) u115 115),(R (R Z7366 u44 44) u108 108),Z446⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,(R (R Z5685 u100 100) u124 124),Z2048,Z2048⟩,⟨Z3437,(R (R Z6640 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z595 u108 108),(R Z4740 u78 78),Z7617,(R Z595 u108 108)⟩,⟨Z1385,(R Z5308 u124 124),Z1385,Z1385⟩,⟨(R u126 Z2377 126),(R Z5796 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3663,(R (R Z6852 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u114 114),Z7059,(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z4900 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u56 56),Z6136,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4288,(R (R Z7211 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R Z1073 u93 93),(R Z5013 u78 78),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1919,(R Z5606 u124 124),Z1919,Z1919⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6420,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z486,(R Z4582 u124 124),(R Z7434 u28 28),Z486⟩,⟨Z1222,(R Z5245 u124 124),Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z5715 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3491,Z6732,Z3491,Z3491⟩⟩,⟨⟨(R Z651 u93 93),(R Z4778 u114 114),(R (R Z7708 u44 44) u108 108),(R Z651 u93 93)⟩,⟨Z1432,Z5341,Z1432,Z1432⟩,⟨(R (R u111 Z2450 111) u127 127),(R Z5824 u114 114),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3739,Z6894,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u78 78),Z7083,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z4939 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z5457,Z1743,Z1743⟩,⟨(R u57 Z2946 57),Z6200,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4347 u114 114),(R (R Z7289 u44 44) u108 108),(R u7 Z341 7)⟩,⟨Z1107,(R (R Z5031 u78 78) u115 115),Z1107,Z1107⟩,⟨Z1955,(R Z5624 u127 127),Z1955,Z1955⟩,⟨Z3325,(R Z6496 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z4650 u114 114),(R (R Z7470 u44 44) u108 108),Z522⟩,⟨(R u121 Z1276 121),(R Z5266 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5742 u114 114) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3563,Z6772,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z733 71),Z4802,(R Z7754 u28 28),(R u71 Z733 71)⟩,⟨(R u29 Z1556 29),(R Z5359 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2500,(R Z5849 u127 127),Z2500,Z2500⟩,⟨Z3821,(R (R Z6928 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4201,Z7109,(R Z189 u100 100)⟩,⟨(R u84 Z998 84),(R Z4958 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,Z5484,Z1790,Z1790⟩,⟨(R u121 Z2962 121),Z6264,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4455,Z7320,(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5053 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5648 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z6572,Z3378,Z3378⟩⟩,⟨⟨Z551,(R (R Z4692 u114 114) u127 127),(R (R (R Z7527 u28 28) u44 44) u108 108),Z551⟩,⟨Z1337,(R Z5287 u115 115),Z1337,Z1337⟩,⟨(R u111 Z2228 111),(R Z5768 u114 114),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3614,Z6807,Z3614,Z3614⟩⟩,⟨⟨Z771,(R (R Z4843 u100 100) u114 114),(R (R Z7829 u44 44) u108 108),Z771⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5377 u115 115),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2630,Z5976,Z2630,Z2630⟩,⟨Z3863,(R Z6972 u28 28),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40406 ok40406)
