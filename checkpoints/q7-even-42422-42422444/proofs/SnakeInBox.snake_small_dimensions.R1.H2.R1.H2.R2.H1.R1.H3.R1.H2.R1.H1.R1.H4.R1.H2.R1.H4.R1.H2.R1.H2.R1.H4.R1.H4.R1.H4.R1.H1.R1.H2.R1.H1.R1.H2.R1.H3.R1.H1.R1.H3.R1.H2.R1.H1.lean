import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28787 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950456062064) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1116991672091082804) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 1130511267736879112) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 1400971) (lf 9150548916650155622428) (lf 1400971) (lf 1400971)) (node (lf 97318390276241) (lf 8412670166292385923136) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287332425) (lf 134700509429786) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260743) (lf 8191210143922015158310) (lf 3260743) (lf 3260743))) (node (node (lf 12147990677) (lf 117659019165736) (lf 12147990677) (lf 12147990677)) (node (lf 8523341883) (lf 123153758814280) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1103489672254357546) (lf 1892455) (lf 1892455)) (lf 10470088732)) (node (node (lf 14966579351) (lf 9150611975841031946284) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 136353804124246) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177905) (lf 8781280757807751200776) (lf 16175177905) (lf 16175177905)) (lf 105562445267008))) (node (node (node (lf 1335435) (lf 8855211860285916020764) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 8486421110491804434490) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898670284) (lf 134699569905676) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277079) (lf 936831191234117654) (lf 3277079) (lf 3277079))) (node (node (lf 385035) (lf 7822194198753371848744) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 136352327729216) (lf 3959857203) (lf 3959857203)) (node (lf 794701) (lf 137999849668640) (lf 794701) (lf 794701)) (node (lf 3424599) (lf 7231979457584931782704) (lf 3424599) (lf 3424599))) (node (node (lf 14563844233) (lf 8412526040109193527340) (lf 14563844233) (lf 14563844233)) (node (lf 12953567408) (lf 123158993305676) (lf 12953567408) (lf 12953567408)) (node (lf 16175128745) (lf 1130522265537675312) (lf 16175128745) (lf 16175128745)) (lf 92368037298216)) (node (node (lf 12013887651) (lf 864790092957876276) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094859710474) (lf 131956831289446) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2056403) (lf 747672307484590088) (lf 2056403) (lf 2056403)) (lf 13691347020))) (node (node (node (lf 10000343173) (lf 864776895194464284) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 12483280954) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704818709) (lf 1130525561656688652) (lf 5704818709) (lf 5704818709)) (node (lf 3309863) (lf 7674728322658879438870) (lf 3309863) (lf 3309863))) (node (node (lf 2214731785) (lf 837761894499958824) (lf 2214731785) (lf 2214731785)) (node (lf 516135) (lf 1116998269160849472) (lf 516135) (lf 516135)) (node (lf 123160269275294) (lf 1130494776941264932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391851) (lf 8781541999571487998020) (lf 3391851) (lf 3391851))) (node (node (lf 711654513434574986) (lf 954857684640268332) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 9150548947436481200212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 1130522266879852612) (lf 15906676941) (lf 15906676941)) (lf 864790093830291508)) (node (node (lf 99517145063557) (lf 8486421107193269551156) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713566560397) (lf 1035951068054077536) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 7453250292487068925960) (lf 8523800663) (lf 8523800663)) (lf 1008923973335646294))) (node (node (node (lf 1630343) (lf 1026906483658915868) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 963875879145504832) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 134700240994326) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227961) (lf 6494001601647080685604) (lf 3227961) (lf 3227961))) (node (node (lf 3422773267) (lf 11274879016) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058732654632) (lf 1026938369496236104) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 1302559) (lf 8486457131592242069548) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 8855464092651374805076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110621361578709332299202606) (lf 1130534361910591562) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 12483354682)) (node (node (lf 6912598055) (lf 963869284760207412) (lf 6912598055) (lf 6912598055)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 7453376393276635529224) (lf 69826438225983) (lf 69826438225983)) (lf 16644137080)))) (node (node (node (node (lf 548883) (lf 7084306414808068325404) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 8265006138411358617658) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192777) (lf 1130514566271811592) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149))) (node (node (lf 80999653353768227677749252) (lf 10469851164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 9150539929242110165056) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 1130496975293464602) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490121) (lf 7969876236634862157862) (lf 3490121) (lf 3490121))) (node (node (lf 99516339626117) (lf 125355600674856) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405471) (lf 126450951569480) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400238163494748198) (lf 1130514568553513002) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1035913685262712860)) (node (node (lf 10625612834976808796176) (lf 7896044232040197341236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453641) (lf 1035945570495938646) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091)) (lf 105562445430848))) (node (node (node (lf 1597603) (lf 7527082315773431414812) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 8265096210403906191418) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898653840) (lf 1130494775330652172) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3277083) (lf 7674593214670058078230) (lf 3277083) (lf 3277083))) (node (node (lf 1302673) (lf 810740296735686696) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1008911876761583680) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 134703328296992) (lf 630813) (lf 630813)) (node (lf 3514795) (lf 8781532989073698357310) (lf 3514795) (lf 3514795))) (node (node (lf 118757323341960) (lf 837764093523214380) (lf 118757323341960) (lf 118757323341960)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 16711983273) (lf 1103490773108179006) (lf 16711983273) (lf 16711983273)) (lf 94567060275244)) (node (node (lf 55528357437477) (lf 12080185396) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263389532298) (lf 16643981418) (lf 113263389532298) (lf 113263389532298)) (node (lf 1728691) (lf 6125057697579801018376) (lf 1728691) (lf 1728691)) (lf 963886877550231636))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1026922978078392378) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109380) (lf 137998641659924) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3391789) (lf 7969885235038023893014) (lf 3391789) (lf 3391789))) (node (node (lf 5436088337) (lf 7822284270745919422504) (lf 5436088337) (lf 5436088337)) (node (lf 4228276263) (lf 1117004865827602504) (lf 4228276263) (lf 4228276263)) (node (lf 6510338129) (lf 1130507971080994852) (lf 6510338129) (lf 6510338129)) (node (lf 3309935) (lf 8191291226307494019142) (lf 3309935) (lf 3309935))) (node (node (lf 1286173) (lf 1116987273641525292) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 126458065109076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 1130514570432561222) (lf 1957999) (lf 1957999)) (lf 98965375221812)) (node (node (lf 125905692565637) (lf 8265096207105371308084) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 9150666047623862812768) (lf 130305886822541) (lf 130305886822541)) (node (lf 974935) (lf 8781442887394336833544) (lf 974935) (lf 974935)) (lf 117656804900950))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548503068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446959) (lf 1035933474257174592) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191327264458147414166) (lf 1130494776001740822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440955) (lf 7231979450987862016036) (lf 3440955) (lf 3440955))) (node (node (lf 14161191059) (lf 1080956277062434856) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 1117010363385823304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130511269750145062) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 8855473099850629562452) (lf 1630279) (lf 1630279)) (node (lf 131957436235982) (lf 1130534362313244752) (lf 131957436235982) (lf 131957436235982)) (lf 102263642112058)) (node (node (lf 126455112851590) (lf 12080463924) (lf 126455112851590) (lf 126455112851590)) (node (lf 14027448523) (lf 1130488177992351752) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 8781541966586139164680) (lf 3162371) (lf 3162371)) (lf 1035951068658057312)))) (node (node (node (node (lf 1138821) (lf 92369446043676) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 9150449853951027707962) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298487312) (lf 1130522262853320712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 7010456383720266088468) (lf 3162383) (lf 3162383))) (node (node (lf 112711552868493) (lf 8855446047466539712540) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 8412679173491640680512) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272279) (lf 1130512368456482842) (lf 15101272279) (lf 15101272279)) (node (lf 3178833) (lf 8191246172719034187814) (lf 3178833) (lf 3178833))) (node (node (lf 7822230220957683957892) (lf 136350717116456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466718) (lf 8456585288) (lf 12886466718) (lf 12886466718)) (node (lf 16040911015) (lf 1130522265135022122) (lf 16040911015) (lf 16040911015)) (lf 85771236130844)) (node (node (lf 10625756967207516209168) (lf 7527136372163099492404) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166948361) (lf 131956428636256) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 7231799291609604079624) (lf 2056437) (lf 2056437)) (lf 125353386082376))) (node (node (node (lf 1409359877) (lf 8412526031313100505116) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 954865384040333370) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1103489670241091596) (lf 14430150867) (lf 14430150867)) (node (lf 3244321) (lf 7010555464011580047382) (lf 3244321) (lf 3244321))) (node (node (lf 1302663) (lf 98967321215016) (lf 1302663) (lf 1302663)) (node (lf 3557072917) (lf 9150611986836148224064) (lf 3557072917) (lf 3557072917)) (node (lf 12913153249393488019486) (lf 138002265882656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457381) (lf 7969903271426765963326) (lf 3457381) (lf 3457381))) (node (node (lf 32437673631771) (lf 837764095804915756) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 136354878750888) (lf 1103500668712976446) (lf 136354878750888) (lf 136354878750888)) (lf 11543863340)) (node (node (lf 88253503491431971867082756) (lf 98963160629300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 16644030584) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 8191093033839028895752) (lf 2007253) (lf 2007253)) (lf 1026937272333533268))) (node (node (node (lf 13221798021) (lf 864776897476165660) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1035930177333149754) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1130496974890811412) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 8191327228716233981974) (lf 3244337) (lf 3244337))) (node (node (lf 14026940557) (lf 8412580081105698816040) (lf 14026940557) (lf 14026940557)) (node (lf 434217) (lf 1026937269984591944) (lf 434217) (lf 434217)) (node (lf 53332287299617) (lf 1130514568150859812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457393) (lf 8191291228506517274698) (lf 3457393) (lf 3457393))) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 14228111444) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 1130522267014070342) (lf 62129856929839) (lf 62129856929839)) (lf 1008905281637974068)) (node (node (lf 8412490009117514285188) (lf 9150539922645040398388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062963875027648652) (lf 1117018059967381604) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929)) (lf 15436144742))) (node (node (node (lf 756683911430455428) (lf 8265060165114212745244) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672337) (lf 7822338327135587500096) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277119) (lf 7969759143044550311974) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 112161460944936) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 16107044936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 195719848542244) (lf 1103496269055787046) (lf 195719848542244) (lf 195719848542244)) (lf 3408255)) (node (node (lf 4228112407) (lf 11543593004) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 116556689129556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723713616) (lf 1130534362850115672) (lf 202317723713616) (lf 202317723713616)) (lf 963875882433953856)) (node (node (lf 2751782949) (lf 8855446060660679245876) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 1103473177297993736) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 8781587002582412951560) (lf 3227907) (lf 3227907)) (lf 1035953267681312868)))) (node (node (node (node (lf 1204359) (lf 7084324429206577840156) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1008908577555415098) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1130484879725854732) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 7527046280383705464964) (lf 1080949679992946716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 125357211287616) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 1130534358689366042) (lf 16711885013) (lf 16711885013)) (node (lf 3391829) (lf 8191327237512327004198) (lf 3391829) (lf 3391829))) (node (node (lf 963857191810515078) (lf 92367433318440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592289) (lf 116561923440716) (lf 4362592289) (lf 4362592289)) (node (lf 16175128805) (lf 1130511270421233712) (lf 16175128805) (lf 16175128805)) (lf 963862688294420520)) (node (node (lf 2886000675) (lf 8265006135112823734324) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 131956697071716) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 8191029983444245594120) (lf 2056439) (lf 2056439)) (lf 136348502523976))) (node (node (node (lf 2483134469) (lf 837755297430192156) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933445) (lf 1130514566540247052) (lf 5704933445) (lf 5704933445)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407))) (node (node (lf 1187857) (lf 8855247895680004816936) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 9150620994035402981440) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025162911) (lf 134705073340448) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408231) (lf 8781623061066245931070) (lf 3408231) (lf 3408231))) (node (node (lf 10404224882845128286218) (lf 105564659515436) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 13624729795) (lf 8412679184486756958292) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 1103490773510832196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116987274916986924)) (node (node (lf 125905692565667) (lf 7822338320538517733428) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495)) (lf 116557293273172))) (node (node (node (lf 581639) (lf 918820090991411228) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1080966173606936634) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130512368053829652) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424565) (lf 7969849208440028119066) (lf 3424565) (lf 3424565))) (node (node (lf 1204243) (lf 864783495888109608) (lf 1204243) (lf 1204243)) (node (lf 991273) (lf 1117009263874179144) (lf 991273) (lf 991273)) (node (lf 15101313232) (lf 1103503965503078436) (lf 15101313232) (lf 15101313232)) (lf 3424627)) (node (node (lf 10537353364) (lf 9150503889449974857772) (lf 10537353364) (lf 10537353364)) (node (lf 117111747289221) (lf 8855446078252865290324) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 1130517869235929162) (lf 69826438324327) (lf 69826438324327)) (lf 1116991672695062580)) (node (node (lf 1368103) (lf 8412679166894570913844) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1117019159881777254) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 7674728314962298044424) (lf 2056379) (lf 2056379)) (lf 1106026))) (node (node (node (lf 352267) (lf 116558702215196) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 918839885556187200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 1103496267982045206) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293509) (lf 8781442903887011250214) (lf 3293509) (lf 3293509))) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592315) (lf 1035951066443415624) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 1130525563401519142) (lf 15906676933) (lf 15906676933)) (lf 756690508365234204)) (node (node (lf 10671579287) (lf 8412724198492798189612) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 123159664394326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194321) (lf 7231754255613330292744) (lf 16175194321) (lf 16175194321)) (lf 1008911878707740736)) (node (node (lf 2751782921) (lf 8855473082258443518004) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 1130500272620437512) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935)) (lf 1080990363466727526))))) (node (node (node (node (node (lf 286725) (lf 136348502573176) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 864793387868880954) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750395977) (lf 1103490769484300296) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 7010456379322219577356) (lf 3227913) (lf 3227913))) (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 132503030833321) (lf 8486457142587358347328) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769429) (lf 137999044313114) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293511) (lf 8781505954281794551846) (lf 3293511) (lf 3293511))) (node (node (lf 14295474325) (lf 8265105207707556298792) (lf 14295474325) (lf 14295474325)) (node (lf 69823216705583) (lf 1080989262411497544) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029808136231) (lf 1130511270018580522) (lf 61029808136231) (lf 61029808136231)) (lf 1008892087498440732)) (node (node (lf 14966841503) (lf 8855473077860397006892) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 14362329174) (lf 48933166964805) (lf 48933166964805)) (node (lf 16174948529) (lf 7305577260705321746440) (lf 16174948529) (lf 16174948529)) (lf 1080969472745799744))) (node (node (node (lf 1597579) (lf 774704906270769180) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 918836585679126586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322190992) (lf 137998104789004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162395) (lf 7305649325995941199894) (lf 3162395) (lf 3162395))) (node (node (lf 81605370723245044590002182) (lf 94569274638376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483379) (lf 12885934144) (lf 483379) (lf 483379)) (node (lf 794653) (lf 138000118136864) (lf 794653) (lf 794653)) (node (lf 3473751) (lf 7305793463174249873470) (lf 3473751) (lf 3473751))) (node (node (lf 10067542152) (lf 9150395803058917769260) (lf 10067542152) (lf 10067542152)) (node (lf 1581246) (lf 125358016593996) (lf 1581246) (lf 1581246)) (node (lf 16711999657) (lf 1130525564072607792) (lf 16711999657) (lf 16711999657)) (lf 1080956278606266408)) (node (node (lf 15235113123) (lf 918833285130944564) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 136354877866086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056371) (lf 882780298318970888) (lf 2056371) (lf 2056371)) (lf 1035940073541779532))) (node (node (node (lf 11074084997) (lf 7527136358968959959068) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 8412724206189379584058) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1130534357749841932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195179) (lf 8191237156723686408214) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 102265856147496) (lf 3288473609) (lf 3288473609)) (node (lf 516119) (lf 954875276826345544) (lf 516119) (lf 516119)) (node (lf 1008928926440472734) (lf 1130496975964553252) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3441003) (lf 7969930296323065118788) (lf 3441003) (lf 3441003))) (node (node (lf 837756402579759242) (lf 963864884029227052) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1613893) (lf 963886876946251860) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 1130525565414785092) (lf 15906676909) (lf 15906676909)) (lf 98960878764039)) (node (node (lf 125906229469349) (lf 9150503893848021368884) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323589) (lf 1080987063388291168) (lf 130306155323589) (lf 130306155323589)) (node (lf 1040503) (lf 8781415865796572561416) (lf 1040503) (lf 1040503)) (lf 1026938371845161046))) (node (node (node (lf 1122313) (lf 1035913683047874588) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 12885491776) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 137998775877654) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277113) (lf 7305658340891777351716) (lf 3277113) (lf 3277113))) (node (node (lf 5570256915) (lf 1008898681950765096) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 1035945568885194824) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 2214846491) (lf 8855392013067104190508) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 9150611997831264501844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235982) (lf 1103500669920936016) (lf 131957436235982) (lf 131957436235982)) (lf 12483387450)) (node (node (lf 88859811084653856798556166) (lf 123157382692916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 7674737322161552801800) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1106046)))) (node (node (node (node (lf 548899) (lf 756690504137375772) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 8412580091001303466042) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192721) (lf 1103496267042521096) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244301) (lf 7231862344203410636812) (lf 3244301) (lf 3244301))) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751733905) (lf 954868682575216704) (lf 106114751733905) (lf 106114751733905)) (node (lf 136903762043093) (lf 1130500273828397082) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162443) (lf 8191237165519779430438) (lf 3162443) (lf 3162443))) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935583390) (lf 1080990361923141704) (lf 105565935583390) (lf 105565935583390)) (node (lf 13208400242012120989734) (lf 1103496269324222506) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 85771235967004)) (node (node (lf 10625756950164884652048) (lf 102266661453876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 125359358771296) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 6124994647185017716744) (lf 811059) (lf 811059)) (lf 116557292929096))) (node (node (node (lf 7158066364012550996100) (lf 7822230220953321111580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266125508746) (lf 8412670162993851039802) (lf 102266125508746) (lf 102266125508746)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 3522847) (lf 8191102048734865047574) (lf 3522847) (lf 3522847))) (node (node (lf 1695889) (lf 7527082322370501181480) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 9150593972437638709312) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 138001863180320) (lf 1826911) (lf 1826911)) (node (lf 3375461) (lf 7674737351848366751806) (lf 3375461) (lf 3375461))) (node (node (lf 14496743560) (lf 7896044227642150830124) (lf 14496743560) (lf 14496743560)) (node (lf 4765294659) (lf 13691240524) (lf 4765294659) (lf 4765294659)) (node (lf 16712081577) (lf 1130512370872401982) (lf 16712081577) (lf 16712081577)) (lf 954857688062918700)) (node (node (lf 55528894308389) (lf 1008905279020531764) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163810721930) (lf 1032298) (lf 112163810721930) (lf 112163810721930)) (node (lf 9224480056518695862450) (lf 6493992579054663139336) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228185172))) (node (node (node (lf 13221601413) (lf 8265006121918684200988) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1035930175990972474) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 1103472078591655956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522861) (lf 8191246163922941165590) (lf 3522861) (lf 3522861))) (node (node (lf 5436219409) (lf 7896071247040891846696) (lf 5436219409) (lf 5436219409)) (node (lf 4228177943) (lf 963886874261880904) (lf 4228177943) (lf 4228177943)) (node (lf 6510338081) (lf 1103489671851704356) (lf 6510338081) (lf 6510338081)) (node (lf 3375473) (lf 8191327255104513048646) (lf 3375473) (lf 3375473))) (node (node (lf 18143888236565) (lf 94566456295468) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 14227947604) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 1103496271203270726) (lf 62129856929895) (lf 62129856929895)) (lf 918833289358835764)) (node (node (lf 125906229436549) (lf 8486457135990288580660) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062963875027697860) (lf 1080987064327864416) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 7231979435594699227144) (lf 16712130791) (lf 16712130791)) (lf 117657073336406))) (node (node (node (lf 9740205138888510980100) (lf 85770363273244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 1080969471201968192) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 1130496975025029142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473723) (lf 7305793448880598712356) (lf 3473723) (lf 3473723))) (node (node (lf 10403111059) (lf 1116985074618269736) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 117656200593480) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 1103490771497566246) (lf 15504007331) (lf 15504007331)) (lf 3416479)) (node (node (lf 2080595991) (lf 8486466138791496826924) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1035944470984310868) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902862) (lf 1103503968992739416) (lf 16040902862) (lf 16040902862)) (lf 102263910547514)) (node (node (lf 126455045701766) (lf 131953475846196) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448519) (lf 137997836353544) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 7674755336560062316552) (lf 3187075) (lf 3187075)) (lf 1080987064931844192)))) (node (node (node (node (lf 1204357) (lf 8412471988117571960860) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 864793391492759610) (lf 11342749833) (lf 11342749833)) (node (lf 101553901350691461298454544) (lf 1130525561388253192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211535) (lf 855765297221861396) (lf 3211535) (lf 3211535))) (node (node (lf 112711552966797) (lf 9150593952646429409308) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446778294416) (lf 963875880487796800) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711885015) (lf 1130514567479771162) (lf 16711885015) (lf 16711885015)) (node (lf 3244369) (lf 8781541983078813581350) (lf 3244369) (lf 3244369))) (node (node (lf 1237015) (lf 11275321384) (lf 1237015) (lf 1237015)) (node (lf 12819316894) (lf 1117024657037197384) (lf 12819316894) (lf 12819316894)) (node (lf 15503777959) (lf 1130525563669954602) (lf 15503777959) (lf 15503777959)) (lf 92363808899079)) (node (node (lf 1335331) (lf 7822284277342989189172) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 136354475212896) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267)) (lf 126452897726536))) (node (node (node (lf 2483101701) (lf 8486313007608072929308) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 117660227125306) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130511268005314572) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 7305703369191469744150) (lf 3277089) (lf 3277089))) (node (node (lf 1695879) (lf 8264952085320225423400) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 1026926276613275712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357932668928030) (lf 134704133701664) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506533) (lf 7969930293024530235454) (lf 3506533) (lf 3506533))) (node (node (lf 32437539397651) (lf 837764097147093036) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 1035940072937799756) (lf 13624713411) (lf 13624713411)) (node (lf 136355549839528) (lf 1130522266477199422) (lf 136355549839528) (lf 136355549839528)) (lf 1035922481355735084)) (node (node (lf 88255274414891845003001860) (lf 1080962874132201524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436448843) (lf 8486529217773582450784) (lf 5436448843) (lf 5436448843)) (node (lf 2007221) (lf 6494001586253917896712) (lf 2007221) (lf 2007221)) (lf 1035944471588290644))) (node (node (node (lf 73735) (lf 8855301932278463594524) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1080966172667363386) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1130507970007253012) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309873) (lf 8781623039076013375510) (lf 3309873) (lf 3309873))) (node (node (lf 11879456905) (lf 864783494545932328) (lf 11879456905) (lf 11879456905)) (node (lf 991285) (lf 1035944469373550664) (lf 991285) (lf 991285)) (node (lf 123710025179345) (lf 1103496268921569316) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 8191327260602071187536) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 8265060173910305767468) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 8412724220483030745172) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 1130525565549002822) (lf 69826572574823) (lf 69826572574823)) (lf 1035926879402246196)) (node (node (lf 8412526037914533249156) (lf 954862085505450036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695823) (lf 1117018060370149476) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 8781505937789120135176) (lf 206716307161176) (lf 206716307161176)) (lf 15435874315))) (node (node (node (lf 1138699) (lf 8412634117704157593628) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 112163071557696) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 1103490770423824406) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7010555472807673069606) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 8265060171711282511912) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 16643981384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1603336999258325028) (lf 1130517866820010022) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023)) (node (node (lf 6375596055) (lf 131952938975276) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 9150666041026793046100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 1130534363252768862) (lf 202317723713584) (lf 202317723713584)) (lf 963875882702389312)) (node (node (lf 22542605918217) (lf 9150593965840568942644) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 1130494775062216712) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619)) (lf 1080989263955099748)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 1035930175722291258) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085556881) (lf 1130485979237498892) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223))) (node (node (lf 7527046286980976582794) (lf 85770363551772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564830864) (lf 126456722931776) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711950553) (lf 134701180551200) (lf 16711950553) (lf 16711950553)) (node (lf 3473749) (lf 7231979454286396899370) (lf 3473749) (lf 3473749))) (node (node (lf 10134659209) (lf 1080956278002286632) (lf 10134659209) (lf 10134659209)) (node (lf 35738356162593) (lf 8265096220299510841420) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 1130512369932877872) (lf 16711999717) (lf 16711999717)) (lf 1008898684568207400)) (node (node (lf 11208532131) (lf 8412580087702768582708) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 136354743648356) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 8781325793804024987656) (lf 2023635) (lf 2023635)) (lf 9060728904))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 12483117114) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973385285) (lf 1103496267310956556) (lf 5973385285) (lf 5973385285)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559))) (node (node (lf 1140957193) (lf 9150395800859894513704) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 1080969471202246720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269340878) (lf 138003608223776) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424615) (lf 8781650082664010203198) (lf 3424615) (lf 3424615))) (node (node (lf 10404224882845061103626) (lf 8265006130714777223212) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 8486466160781729382484) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 1130512371275055172) (lf 16175177957) (lf 16175177957)) (lf 94567060717612)) (node (node (lf 125906229436579) (lf 7896125296833490157620) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 1026943868799320160) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479)) (lf 116557561708628))) (node (node (node (lf 1122439) (lf 954848888547246108) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1116994970625966138) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1130517865612050452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3473717) (lf 891803990382395424) (lf 3473717) (lf 3473717))) (node (node (lf 1543675923) (lf 918826688061177896) (lf 1543675923) (lf 1543675923)) (node (lf 4362510377) (lf 116556688949320) (lf 4362510377) (lf 4362510377)) (node (lf 15101264080) (lf 1130525563267301412) (lf 15101264080) (lf 15101264080)) (lf 3252619)) (node (node (lf 10537353356) (lf 116559775957036) (lf 10537353356) (lf 10537353356)) (node (lf 125907840311429) (lf 9150593983432754987092) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 1103500669518282826) (lf 61030076833871) (lf 61030076833871)) (lf 1116991672963498036)) (node (node (lf 2751782947) (lf 8486466143189543338036) (lf 2751782947) (lf 2751782947)) (node (lf 7449747535) (lf 1117024657037197418) (lf 7449747535) (lf 7449747535)) (node (lf 2056429) (lf 7969876220142187741192) (lf 2056429) (lf 2056429)) (lf 1138794))) (node (node (node (lf 614411) (lf 8265096193911231774748) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 7896161332227578953792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 1130517865746268182) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162439) (lf 7231979452087373643814) (lf 3162439) (lf 3162439))) (node (node (lf 117108525670547) (lf 8265096200508301541416) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 123152416637000) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901)) (lf 774704907143184412)) (node (node (lf 12819095707) (lf 8486511174787770613804) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575395639430) (lf 125358687682646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194289) (lf 7305541231908302716936) (lf 16175194289) (lf 16175194289)) (lf 1026926277217255488)) (node (node (lf 3288670245) (lf 9150620987438333214772) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 1103486371437723656) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 675616912067182604) (lf 3482023) (lf 3482023)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 548869) (lf 6346436651858344083484) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 7822284280641524072506) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843418185) (lf 1130512367248523272) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 747674506507845644) (lf 3260681) (lf 3260681))) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 954868681233039424) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 1130493676758532122) (lf 66526426865737) (lf 66526426865737)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 12147925125) (lf 9150548923247225389096) (lf 12147925125) (lf 12147925125)) (node (lf 8523341855) (lf 1117018059967332424) (lf 8523341855) (lf 8523341855)) (node (lf 13208400242012121219142) (lf 1103490771766001706) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1008892087766876188)) (node (node (lf 999903581552459926) (lf 1035922480751755308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 1008923971389489238) (lf 40136939708425) (lf 40136939708425)) (node (lf 1085498367919390896) (lf 5682272789415183171592) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1116998269764829248))) (node (node (node (lf 1335443) (lf 7084360458003596869660) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 918836587021303866) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080978823360118928) (lf 1103472078054785036) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195163) (lf 7674584207470803320854) (lf 3195163) (lf 3195163))) (node (node (lf 1187979) (lf 9150359772062875484200) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 8412724209487914467392) (lf 12550840499) (lf 12550840499)) (node (lf 696397) (lf 138000520839200) (lf 696397) (lf 696397)) (node (lf 3277151) (lf 7674728344649111994430) (lf 3277151) (lf 3277151))) (node (node (lf 118757323341960) (lf 810742499382820908) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953567408) (lf 13691076684) (lf 12953567408) (lf 12953567408)) (node (lf 16712081637) (lf 1130534360165761072) (lf 16712081637) (lf 16712081637)) (lf 1116985075625295912)) (node (node (lf 1351717) (lf 954862082686779444) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 15436071014) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 891787497707929608) (lf 1859795) (lf 1859795)) (lf 112159246598220))) (node (node (node (lf 13221568645) (lf 7822284264148849655836) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 8855446063959214129210) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1130485979774369812) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244331) (lf 8781532967083465801750) (lf 3244331) (lf 3244331))) (node (node (lf 5435957257) (lf 864783492264230952) (lf 5435957257) (lf 5435957257)) (node (lf 319511) (lf 963882476215304264) (lf 319511) (lf 319511)) (node (lf 122609909481630) (lf 1103478676735262756) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457387) (lf 8781623064364780814404) (lf 3457387) (lf 3457387))) (node (node (lf 837755303000948874) (lf 1035922479140896812) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 1103512763743715396) (lf 15906480301) (lf 15906480301)) (lf 98965106786356)) (node (node (lf 125905424130181) (lf 7896161325630509187124) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724033677) (lf 1117015860944126048) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679)) (lf 1080981567373705302))) (node (node (node (lf 40134925950981) (lf 85769021095964) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449600047) (lf 1008911876090298432) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 1103472078725873686) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359035) (lf 7674593222366639472676) (lf 3359035) (lf 3359035))) (node (node (lf 10134659219) (lf 1026913080728682536) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 117654858416200) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 1026937271729553492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108085478) (lf 1130522267685158992) (lf 16108085478) (lf 16108085478)) (lf 102263910383674)) (node (node (lf 92370185240710) (lf 125356405981236) (lf 92370185240710) (lf 92370185240710)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 7969885227341442498568) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1138814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527028272577902870556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 864793390150582330) (lf 11342766217) (lf 11342766217)) (node (lf 101553310987325458780586000) (lf 1130517864806744072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293453) (lf 7231979437793722482700) (lf 3293453) (lf 3293453))) (node (node (lf 81000834017446539126980612) (lf 10470015004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564384981) (lf 1130507970409906202) (lf 14564384981) (lf 14564384981)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211))) (node (node (lf 117110136348821) (lf 11275157544) (lf 117110136348821) (lf 117110136348821)) (node (lf 12886466746) (lf 126452293746760) (lf 12886466746) (lf 12886466746)) (node (lf 16577847527) (lf 1130517867088445482) (lf 16577847527) (lf 16577847527)) (lf 1116978478555529244)) (node (node (lf 10625756967207516225564) (lf 837768493851426868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852101) (lf 126458870415456) (lf 48933703852101) (lf 48933703852101)) (node (lf 1666396739890462770) (lf 6493929528659879837704) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117656804573256))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 8486457139288823463994) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 3178785) (lf 8781397859094644441110) (lf 3178785) (lf 3178785))) (node (node (lf 1302667) (lf 7822230227550390878248) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 8486529200181396406336) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 134703462531104) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391845) (lf 7969885257028256448574) (lf 3391845) (lf 3391845))) (node (node (lf 14496727176) (lf 102266124582956) (lf 14496727176) (lf 14496727176)) (node (lf 5033730115) (lf 8412724216084984234060) (lf 5033730115) (lf 5033730115)) (node (lf 136355549855972) (lf 1130514569895690302) (lf 136355549855972) (lf 136355549855972)) (lf 954857688331354156)) (node (node (lf 55528894341157) (lf 1026919677798449204) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 136355548954736) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040053) (lf 7305649318299359805448) (lf 2040053) (lf 2040053)) (lf 14228217940))) (node (node (node (lf 11074183301) (lf 8412580074508629049372) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 8855473085556978401338) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098995421161226388) (lf 1130493676355878932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178801) (lf 8191291199919214952470) (lf 3178801) (lf 3178801))) (node (node (lf 9731940489) (lf 105564391079976) (lf 9731940489) (lf 9731940489)) (node (lf 7986470951) (lf 14227767368) (lf 7986470951) (lf 7986470951)) (node (lf 53332690018385) (lf 1103490771363348516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408241) (lf 8781623065464292442182) (lf 3408241) (lf 3408241))) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574827) (lf 1130517868967493702) (lf 69826572574827) (lf 69826572574827)) (lf 954862086109429812)) (node (node (lf 6641602578041397330052) (lf 954862084163272756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027697804) (lf 1117015861346893920) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130775) (lf 7305766411889671651336) (lf 16712130775) (lf 16712130775)) (lf 15033524320))) (node (node (node (lf 79791760605864921497911300) (lf 7822338307344378200092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 1116998268757803072) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 1130500273559961622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522875) (lf 8781623046772594769956) (lf 3522875) (lf 3522875))) (node (node (lf 12013723795) (lf 92367433039912) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 15033172040) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 4228112411) (lf 123156845821996) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1080980466318524500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 1130525566756962392) (lf 1974385) (lf 1974385)) (lf 105562444988480)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 7969930263337716285448) (lf 3195139) (lf 3195139)) (lf 1117015861950873696)))) (node (node (node (node (lf 1335429) (lf 9150341751067296202780) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 954865381221662778) (lf 11879653513) (lf 11879653513)) (node (lf 123709085573325) (lf 1103512759717183496) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 6346382602072256233604) (lf 1026906485403975708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564863656) (lf 9150548936441364922432) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136904298930389) (lf 1130517866014703642) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342673) (lf 7969930279830390702118) (lf 3342673) (lf 3342673))) (node (node (lf 10256777031044682629126) (lf 9150593959243499175976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 131949851967560) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191)) (lf 92368037019688)) (node (node (lf 2617548835) (lf 7896071253637961613364) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 15033417824) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007251) (lf 7453160220494521352200) (lf 2007251) (lf 2007251)) (lf 9060565064))) (node (node (node (lf 4630585349) (lf 810733703289798684) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 963872583295090746) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1103490769752735756) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 7969786155846221561878) (lf 3178789) (lf 3178789))) (node (node (lf 1695903) (lf 8412526037910170271784) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 1035933474525855808) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357382309134366) (lf 138002668584992) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3539301) (lf 8781587032269226901566) (lf 3539301) (lf 3539301))) (node (node (lf 85231410240267290920763402) (lf 864785691287486508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 117661971955796) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1130525565012131902) (lf 61030076604459) (lf 61030076604459)) (lf 1035922481624170540)) (node (node (lf 99517145063587) (lf 1116991671688036404) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921869) (lf 1026943867457142880) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543)) (lf 1080980467862077524))) (node (node (node (lf 188423) (lf 9150449837458353291292) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1116994970223198266) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1130511268542185492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375413) (lf 8781650060673777647638) (lf 3375413) (lf 3375413))) (node (node (lf 14026940553) (lf 8855301938875533361192) (lf 14026940553) (lf 14026940553)) (node (lf 532521) (lf 116555346772040) (lf 532521) (lf 532521)) (node (lf 123709958062288) (lf 1130517866685792292) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359091) (lf 8781650092559614853200) (lf 3359091) (lf 3359091))) (node (node (lf 86322065875085) (lf 8412634126500250615852) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 8486511196778003169364) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 1103512763877933126) (lf 62129856897071) (lf 62129856897071)) (lf 1035926879670681652)) (node (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 1117019159479009382) (lf 5436465227) (lf 5436465227)) (node (lf 16712130777) (lf 7305793433487435923464) (lf 16712130777) (lf 16712130777)) (lf 15436177510))) (node (node (node (lf 106507) (lf 918820093004709916) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 8412634137495366893632) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122309) (lf 8412634124301227360296) (lf 46732801122309) (lf 46732801122309)) (node (lf 1126002723126591642) (lf 1032264) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1603336999258325028) (lf 1103500667102363686) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473791)) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 1080980467258097748) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723467824) (lf 5534653800828964536328) (lf 202317723467824) (lf 202317723467824)) (lf 12886007872)) (node (node (lf 3288670247) (lf 8855464075059188760628) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 1103475376321282056) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 8781623031379431981064) (lf 3285391) (lf 3285391)) (lf 1117018061242564708)))) (node (node (node (node (lf 1597575) (lf 8412490002516081475612) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 1080966172667084858) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178579089) (lf 1103466580496564236) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162391) (lf 7305604289999667413014) (lf 3162391) (lf 3162391))) (node (node (lf 7527046286980775231620) (lf 1080949680932519964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570708) (lf 137999715434528) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3359063) (lf 7969849217236121141290) (lf 3359063) (lf 3359063))) (node (node (lf 14563860629) (lf 7822230229749414133804) (lf 14563860629) (lf 14563860629)) (node (lf 4362477601) (lf 9150539935839179931724) (lf 4362477601) (lf 4362477601)) (node (lf 15504023721) (lf 1130514568956166192) (lf 15504023721) (lf 15504023721)) (lf 1026913083077722152)) (node (node (lf 11476967587) (lf 8486367063997741006900) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 15301853284) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 693629111553441800) (lf 2023603) (lf 2023603)) (lf 963882479503720524))) (node (node (node (lf 4630814725) (lf 8855274910680699322396) (lf 4630814725) (lf 4630814725)) (node (lf 1351104630041640972) (lf 131953878499386) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973385237) (lf 1130517865075179532) (lf 5973385237) (lf 5973385237)) (node (lf 3227943) (lf 8781505945485701529622) (lf 3227943) (lf 3227943))) (node (node (lf 2214731789) (lf 810740300359565352) (lf 2214731789) (lf 2214731789)) (node (lf 134152566636692) (lf 105561572851776) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008928926440472734) (lf 138004682096672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457383) (lf 7674737355146901635140) (lf 3457383) (lf 3457383))) (node (node (lf 102815008792731) (lf 864785693569187884) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 963886875604074580) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 1103496271069052996) (lf 16175177933) (lf 16175177933)) (lf 94567329153068)) (node (node (lf 99517413531813) (lf 112162266251316) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 1035951066711900256) (lf 114912724082885) (lf 114912724082885)) (node (lf 991351) (lf 7969741112153366380552) (lf 991351) (lf 991351)) (lf 14362402902))) (node (node (node (lf 1237127) (lf 10469572636) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 918839882200711232) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 1130534358286712852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522869) (lf 936839987327189024) (lf 3522869) (lf 3522869))) (node (node (lf 1812111379) (lf 954855485617012776) (lf 1812111379) (lf 1812111379)) (node (lf 8120705077) (lf 14362001480) (lf 8120705077) (lf 8120705077)) (node (lf 6913040483) (lf 1103512761596231716) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 86321998758028) (lf 8265096202707324796972) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 1008922873220038740) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 1130522267282505802) (lf 69826438324303) (lf 69826438324303)) (lf 98965107228724)) (node (node (lf 3154452519) (lf 8855401024664405458996) (lf 3154452519) (lf 3154452519)) (node (lf 5302214727) (lf 136347898544234) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 8191237149027105013768) (lf 2007277) (lf 2007277)) (lf 16107266160))) (node (node (node (lf 1155211) (lf 8855392004271011168284) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 116561118134336) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 1130525562327777302) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211591) (lf 7305766428382346068006) (lf 3211591) (lf 3211591))) (node (node (lf 117110136283283) (lf 8412670153098246389800) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 1080987063388209224) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 1130500274902138922) (lf 15369543845) (lf 15369543845)) (lf 810733704162213916)) (node (node (lf 14966579355) (lf 8855446056262632734764) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865442438) (lf 126458199326806) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507191877809) (lf 7453115184498247565320) (lf 132507191877809) (lf 132507191877809)) (lf 1026926277485690944)) (node (node (lf 26940786647049) (lf 1035926878798266420) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 1130507969201946632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707)) (lf 126452897923174))))) (node (node (node (node (node (lf 286739) (lf 6641584557038233780252) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 105565599039546) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 1103492968507588616) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 855760899175350284) (lf 3178765) (lf 3178765))) (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 8855392024062220468288) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 1130494776270176282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457353) (lf 7674728331454972461094) (lf 3457353) (lf 3457353))) (node (node (lf 14295670933) (lf 123156577386536) (lf 14295670933) (lf 14295670933)) (node (lf 96114251527134608856825886) (lf 125352782102600) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012121219110) (lf 1130512369530224682) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1026906486007955484)) (node (node (lf 53330676293661) (lf 94566456573996) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 9150593984532266614870) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 675614713043927048) (lf 974947) (lf 974947)) (lf 105561572507659))) (node (node (node (lf 1597587) (lf 810733699665920028) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 116560715481146) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 1130493675819008012) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244315) (lf 7010510428015306260502) (lf 3244315) (lf 3244315))) (node (node (lf 1187975) (lf 7084360464600666636328) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 8486511185782886891584) (lf 12148170915) (lf 12148170915)) (node (lf 696349) (lf 138001460477984) (lf 696349) (lf 696349)) (node (lf 3318163) (lf 7969876249829001691198) (lf 3318163) (lf 3318163))) (node (node (lf 14496743572) (lf 7084387488397454164012) (lf 14496743572) (lf 14496743572)) (node (lf 1581232) (lf 131955086458956) (lf 1581232) (lf 1581232)) (node (lf 16175112361) (lf 1130511271360757822) (lf 16175112361) (lf 16175112361)) (lf 92368037462056)) (node (node (lf 29140078370853) (lf 963869282075738164) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 16107044970) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 936823494652723208) (lf 1859763) (lf 1859763)) (lf 1080976069815566412))) (node (node (node (lf 10000375941) (lf 7896071240443822080028) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1008908579568877626) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867))) (node (node (lf 3288604689) (lf 7527136365566029725736) (lf 3288604689) (lf 3288604689)) (node (lf 974871) (lf 13690830920) (lf 974871) (lf 974871)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7969930297422576746566) (lf 3285391) (lf 3285391))) (node (node (lf 837756402512576650) (lf 1080958476085690412) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 125358553464916) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080994217999302828) (lf 1130534361507938372) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 98960878764043)) (node (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 123153758896224) (lf 130306155323533) (lf 130306155323533)) (node (lf 974951) (lf 7305703361494888349704) (lf 974951) (lf 974951)) (lf 1117010364392734806))) (node (node (node (lf 40134926016521) (lf 1080949679992668188) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 1026926274868215872) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1130493676490096662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391803) (lf 7231916400593078714404) (lf 3391803) (lf 3391803))) (node (node (lf 10403094675) (lf 1035920280117641256) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 1080981565829988424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 1103489671985922086) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 4228128799) (lf 954857687458938924) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 1035944469642133588) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16108085454) (lf 1130525566220091472) (lf 16108085454) (lf 16108085454)) (lf 1116994971229945914)) (node (node (lf 1035920284480454790) (lf 126455917625396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 8191246156226359771144) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1026943869403299936)))) (node (node (node (node (lf 1106053) (lf 7822176177757792567324) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 8855301948771138011194) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901283135817486237712) (lf 1103500665089097736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 7969849200743446724620) (lf 3326221) (lf 3326221))) (node (node (lf 112710479126669) (lf 8412724189696705167388) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030800529) (lf 8265105220901695832128) (lf 132503030800529) (lf 132503030800529)) (node (lf 136904298930391) (lf 1130511268944838682) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260747) (lf 7969885243834116915238) (lf 3260747) (lf 3260747))) (node (node (lf 117110136283269) (lf 131952670539816) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935583390) (lf 131948912394312) (lf 105565935583390) (lf 105565935583390)) (node (lf 16040911047) (lf 1103500667370799146) (lf 16040911047) (lf 16040911047)) (lf 1116978478823964700)) (node (node (lf 10625756967207516225552) (lf 864790089333997620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 15033253984) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 7010438362724686807048) (lf 2023669) (lf 2023669)) (lf 123154362794056))) (node (node (node (lf 872488965) (lf 8264952078723155656732) (lf 872488965) (lf 872488965)) (node (lf 102266058326154) (lf 8855392020763685584954) (lf 102266058326154) (lf 102266058326154)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 3211553) (lf 7010528442413815775254) (lf 3211553) (lf 3211553))) (node (node (lf 1695883) (lf 7896017203845363302440) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 1026926275271098432) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 138001997414432) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424613) (lf 8781541996272953114686) (lf 3424613) (lf 3424613))) (node (node (lf 1269787) (lf 8486340038001930223660) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 131956832239784) (lf 1130517868430622782) (lf 131956832239784) (lf 131956832239784)) (lf 11543085063)) (node (node (lf 55528894275589) (lf 1035926877187407924) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 16107159664) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 7674584199774221926408) (lf 2007269) (lf 2007269)) (lf 1008922873824018516))) (node (node (node (lf 13221666949) (lf 8486367050803601473564) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9150620990736868098106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070629994644) (lf 1130494775867523092) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211569) (lf 8781587010278994346006) (lf 3211569) (lf 3211569))) (node (node (lf 11879456909) (lf 8265006128515753967656) (lf 11879456909) (lf 11879456909)) (node (lf 532533) (lf 1008922871206674504) (lf 532533) (lf 532533)) (node (lf 53332689952801) (lf 1130512369127571492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3441009) (lf 8781650087062056714310) (lf 3441009) (lf 3441009))) (node (node (lf 2214830107) (lf 7896125292435443646508) (lf 2214830107) (lf 2214830107)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929871) (lf 1103500669249847366) (lf 62129856929871) (lf 62129856929871)) (lf 963869285364187188)) (node (node (lf 8412526040113757855906) (lf 8855392017465150701620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1062962225558880396) (lf 9150621013826612281444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 7674701293364533772296) (lf 16577781975) (lf 16577781975)) (lf 15301927012))) (node (node (node (lf 9740205152083120300038) (lf 112160655638556) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 62126769446957) (lf 105561572573248) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061472918) (lf 1130507970141470742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244351) (lf 7010528451209908797478) (lf 3244351) (lf 3244351))) (node (node (lf 12013756563) (lf 7822338313941447966760) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 868424) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 195719848542276) (lf 1130514568285077542) (lf 195719848542276) (lf 195719848542276)) (lf 3383707)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1117009263874359380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 1103512765085892696) (lf 62129856716849) (lf 62129856716849)) (lf 954868683179196480)) (node (node (lf 26940786663461) (lf 12080627764) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 3219847) (lf 8191291192222633558024) (lf 3219847) (lf 3219847)) (lf 123154363039840)))) (node (node (node (node (lf 1597573) (lf 6641602571436743295004) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 12482838586) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 1130534357481406472) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260687) (lf 8781505944386189901844) (lf 3260687) (lf 3260687))) (node (node (lf 7526974222789667537028) (lf 1035913683316555804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961228892078224) (lf 123158187999296) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272277) (lf 1130525562596212762) (lf 15101272277) (lf 15101272277)) (node (lf 3375445) (lf 8191291208715307974694) (lf 3375445) (lf 3375445))) (node (node (lf 14429708439) (lf 9150611973642008690728) (lf 14429708439) (lf 14429708439)) (node (lf 4362592305) (lf 136347898544200) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954855489039663144)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 126459138850916) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007219) (lf 7674521149379438624776) (lf 2007219) (lf 2007219)) (lf 131950455947336))) (node (node (node (lf 1409392645) (lf 7084387479601361141788) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1130512367516958732) (lf 14430134467) (lf 14430134467)) (node (lf 3195173) (lf 7231979443291280621590) (lf 3195173) (lf 3195173))) (node (node (lf 927828394321723526) (lf 810740299017388072) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 134152566751396) (lf 8855473088855513284672) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025162959) (lf 134704670638112) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359079) (lf 8191327250706466537534) (lf 3359079) (lf 3359079))) (node (node (lf 10404098780955983101962) (lf 7822284272944942678060) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 8265105231896812109908) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 1130534361105285182) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567328989228)) (node (node (lf 125905424130211) (lf 98964502806580) (lf 125905424130211) (lf 125905424130211)) (node (lf 5167996997) (lf 8855464099248444571744) (lf 5167996997) (lf 5167996997)) (node (lf 8523817079) (lf 7231871349203642138632) (lf 8523817079) (lf 8523817079)) (lf 1117009264881107028))) (node (node (node (lf 319495) (lf 864776898818342940) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 102263037968442) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1103490770289606676) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391797) (lf 855768595756744730) (lf 3391797) (lf 3391797))) (node (node (lf 14027202705) (lf 9150449844055423057960) (lf 14027202705) (lf 14027202705)) (node (lf 991297) (lf 1080980466318344264) (lf 991297) (lf 991297)) (node (lf 15101313240) (lf 1103500666968145956) (lf 15101313240) (lf 15101313240)) (node (lf 3391859) (lf 8781650096957661364312) (lf 3391859) (lf 3391859))) (node (node (lf 86321998758028) (lf 918828889097732140) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 1008922871877861460) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574799) (lf 1130534361642156102) (lf 69826572574799) (lf 69826572574799)) (lf 1080962875944468532)) (node (node (lf 8412526040113757855876) (lf 8265105214304626065460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437720) (lf 7453367386077380771848) (lf 136905708437720) (lf 136905708437720)) (lf 868359))) (node (node (node (lf 221195) (lf 9150503880653881835548) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 9150503900445091135552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 1130514567211335702) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178821) (lf 8191147093527231856678) (lf 3178821) (lf 3178821))) (node (node (lf 12147925139) (lf 7896161319033439420456) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 1026943867054456904) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 1130522264866586662) (lf 195719848296484) (lf 195719848296484)) (lf 3539327)) (node (node (lf 86441664369572614550798358) (lf 11543756844) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963883583311200390) (lf 1117009264277127252) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194349) (lf 6124949611188743929864) (lf 16175194349) (lf 16175194349)) (lf 12886040640)) (node (node (lf 26940786663433) (lf 9150611980239078457396) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 1130496974085505032) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 8781650052977196253192) (lf 3318163) (lf 3318163)) (lf 125353386295396)))) (node (node (node (node (lf 1204363) (lf 774704904928591900) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 102263037689914) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 1130488178260787212) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 891795194289324054) (lf 3227927) (lf 3227927))) (node (node (lf 253969) (lf 774711499716657192) (lf 253969) (lf 253969)) (node (lf 434227) (lf 131954281152576) (lf 434227) (lf 434227)) (node (lf 794709) (lf 134701314785312) (lf 794709) (lf 794709)) (node (lf 3408215) (lf 8781505956480817807402) (lf 3408215) (lf 3408215))) (node (node (lf 14563860617) (lf 98967589650476) (lf 14563860617) (lf 14563860617)) (node (lf 12953567408) (lf 117661435084876) (lf 12953567408) (lf 12953567408)) (node (lf 16712081639) (lf 1130517867491098672) (lf 16712081639) (lf 16712081639)) (lf 1035920282332479528)) (node (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 15435907174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 8781343808202534502408) (lf 2056419) (lf 2056419)) (lf 13691314252))) (node (node (node (lf 9463472261) (lf 837755301054070812) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 136351925076026) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1103500665357533196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260711) (lf 7305793441184017317910) (lf 3260711) (lf 3260711))) (node (node (lf 5435957261) (lf 7084387486198430908456) (lf 5435957261) (lf 5435957261)) (node (lf 417831) (lf 1080969472141819968) (lf 417831) (lf 417831)) (node (lf 123160269340830) (lf 1103473179177041956) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359083) (lf 7969885260326791331908) (lf 3359083) (lf 3359083))) (node (node (lf 6862900449933387776138) (lf 864785694911365164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8855401042256591503444) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 1103500669115629636) (lf 16175177901) (lf 16175177901)) (lf 864790093561856052)) (node (node (lf 125905692598437) (lf 8265060178308352278580) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082829) (lf 8855473106447699329120) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 8191102041038283653128) (lf 8523800679) (lf 8523800679)) (lf 14362435670))) (node (node (node (lf 1368199) (lf 1008892084880998428) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 954868679756546112) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 1130488178931875862) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211577) (lf 936853181466918944) (lf 3211577) (lf 3211577))) (node (node (lf 1812127763) (lf 963862685005971496) (lf 1812127763) (lf 1812127763)) (node (lf 8120606761) (lf 1008923970718318664) (lf 8120606761) (lf 8120606761)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 10537304204) (lf 8412670155297269645356) (lf 10537304204) (lf 10537304204)) (node (lf 1026937276964839618) (lf 1026937270387376212) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324271) (lf 1130525565817438282) (lf 69826438324271) (lf 69826438324271)) (lf 864793387331960843)) (node (node (lf 6912548903) (lf 9150548929844295155764) (lf 6912548903) (lf 6912548903)) (node (lf 6375989323) (lf 1117024657439916144) (lf 6375989323) (lf 6375989323)) (node (lf 16779215084) (lf 8781532959386884407304) (lf 16779215084) (lf 16779215084)) (lf 16644104312))) (node (node (node (lf 1269899) (lf 9150539909450900865052) (lf 1269899) (lf 1269899)) (node (lf 106114751766697) (lf 8265096213702441074752) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227975) (lf 7969849215037097885734) (lf 3227975) (lf 3227975))) (node (node (lf 10537312389) (lf 9150539916047970631720) (lf 10537312389) (lf 10537312389)) (node (lf 8523358271) (lf 1117015860944044104) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 1130507971483648042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954848891969896476)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 14362165334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177937) (lf 7674476113383164837896) (lf 16175177937) (lf 16175177937)) (lf 1035933476472012864)) (node (node (lf 2751766537) (lf 1080962875072053300) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7305586270103599759372) (lf 3178761) (lf 3178761)) (lf 126452293746699))))))
set_option maxRecDepth 524288 in
private def p28787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ef603e803f01293eee2ec8a510a9a292a7dcc03f008205722fbc387023e34422f5c02f0bee01b40f185ff001617ac33d836e9ed30fa47b44fb787c20f946a44f8d8d0a17e605185f90c3517de31c86410bd617dc2ff86831f193ed6686856f174117ce05186110c2a17ac2f985ff0cfe3e367c6806c9f67028c1b786150db619fa7d8c24304553ebe02b805919d93eb60cc81e29f5703046524f6980fa3da27d4c32f1f4f11641b94fa58a060dba7d1cf311f4300941174f9f88ca13127cec3e107ca3e6e68e8f071a353e6629a832f07453d5e03f8f569f2f3c1c6a94f9581b2037c3978c889f2732447838c929def010c77b427b84f6028a327c6e90c9d2ade55f8abb0ab22ada46ac0c7063a3d52469c8d311b2153446a4f9180be01c27c7c61f0db6185213dc61904f6194e2fb86529f1b00141b74f8b80ee01e46444c4d80fa05240a58095008e31327b8c0551ee13d6e02a803301823d3e03480a30bfb3d3c2ff42c78bb20b1a2f7c5d901523cea163c32706190a162ec82c683af176c2ec81d70bde01f47ad8f85050a092c163c19f045d0a160eb85d905ee099c142830d062609fc143817f18fe243c48982c70bca1bb42fe86cb0ae53e2628083729f0f0c540c442859eb63e1402f8cdf0bde0a140f681ff1eee305a7c2ccfb0bb20c4c0bf82c518fd3d7e13f80709eb717bc0eb82310bb2090c1228d151a4a01e41298f5b02c2060c0bf8d7318fe32f47a38055018e3d7c67d81f51eaa3e0e18a830c9ebf3d6c0b085ef03ae090c68a8079048a349412981831ae63d1c0bf8c7f00aa32f406380a30c2217ac32680b10462066c7af82771f0307b40f24f5f997a17bc0eb82451ebd17d62fa86389efb00c40344f7b8dce18e27adc5ef03ae0914398c5d91e7517be2f780ad1ec517be62181d71efa32f405e80750bb617bc68a824f1ef63d8c058818302fe05ec6b98c7f1932053402a8f471eb61cc4051825b19f63dfe10181e49ef7176c0eb85ef049e34546218cbd017a3d6c03a8285003600940cd872f19f6326402b825b029a3dec62181d7197a00943978c99029a17bc68a85db049e066c67d825b00ae02f47ad8075030605fc6b98c7f1e8e3dc22f7cc4303ae3df465e80bd1eb601d411885d9047e08bc66f802500721cbc64c814d0112181c2f586230bde0c3c0bf8c7f01be04da2f7c72f19be075c1188315188600e465e80bd1eb601d464c814d011218242f7862f03113df62ed85d9049a0944347c081033a08ba142c1d70bb202a41878285064d18a6373867a843b1ba430941d783ae3db468a8079197a3d6c7b180a9015a060c0bf817b1ae631fc64c8f471e96037c10e80bd018203246218c171ad200fc04c83af077e0f146b08d47065a04dc1ce86290d8e1a3a10ec05500f2176439880a30436087451d473181be1cc27bdc5d9061e02dc18a83d30312028c7bccf4f0c593dde01f80709eeb17647b9c07f02853d2e7a5814d00fa310a7b8c0df01461cc630985ef0c4a04da397c17b1e6117d637385fe83af3d8c398872f03ae3db468a85a10b3202a40c1817f02f635cc63f8c9901be17d46b08f071aae11c422c89689edf1bbc36a4f6d8bb23dae040822a9ed30efc1d44f678de21b0637586c09ecb03240c44f638bb20c4a7b0c641014617dc30c4f5f863a34927abc5d91ead3d762ec822a83af3d6c65e41cf839e00540eb4f5b82c217640b18165193231fc7acc07f1eaf03ac0a34f5584ee3d4e0518f518c9a3d3e37386109e9b084419345f5993232f47a58f4700ee17644b8892d0442206c09b815b02b218943148047013217bc2fa83af0c261a3c1ce80a3065a03246a383c51ad13d2e0a4814b029a31746218f49808e02527a3c3e307be3d166ab8f071ac13d0e2ec80b106253ce679c80709e83176405483129e7f017c368c19b03c910a621485e48bf717ec3684f3d8bb201c405480d31e770c9c1874f398bb6167c2c88043008a13fa79bc5b70bca3b9e77385d29e6b01147784f33819a01c2798c5d91e5f01fc0a34f2d8bb215ac05a830e9e57126478b4f298b62177a2dcc5b90ba53c9e2db85e68caf1bac32b4f258b8a0dac22d4f2383060c3a2ebc5cd0b5a124c2eb4f218092074278fc1010b5a0a9415c4f1d8206056278dc5b108621234081844a92430b4c4904f198b620a9408382b89e2f16b42eb46d98db2163278ac2b9009a074234ec69705e71bbc34e42f18bb20bc417982ab0451196637186589e270a4405b4f118aee177a787c59f0b26177a786c5e3085315c437686ef0d95108621080ab08513c2e17a8f09810206741144f0781060fc419c83ac9e0b16cc15b4f038c721b9c32642f58bb20bd2780c2a5056d3bfe05780b300553bf603083f106ed3bee0418c1307e60eb277cc3fb016d295e2ec8a56841f016c069820f00e13bde02d821300e13bd633d846f8dce1a42234c46f0b3611a2779c3ed084e02a426043a781060ccc1d344bf87d601841988378897712fc05a84ba9de3016c06a8070874f0ef41f483a683970fac1bb41bb839606ec0154eef8b4216542ef4eed8dbe1ab637586ac9dd716842ca8ee98a8a177a773c6dd1dcb1bbc3764ee3886610d40154ee18a9e15440514edf85460be41724ed988f6100c76c4edd9dba11f423f8a649dbb29842438a8e9db70b5c16c88cb08fa233a76cc36b0729) (q (ReplayFast.packedGroup 6 0x2a405685d900d207b40ed839b028a05240c48089062a08c4149439b9eae318c05a80ad004e036407383ad001a311463b839b02a6022a15bcf5702fa31f4828817b18de098463180c102c2014c82a80a30c221b9c31685ff20123114018806903da07cc63382b71fa1415603c807518d6414e8248c1aa0a30f7c1f18c771e0e31d2050c17b015a014c2ec82cb2016329c06080690bfe180437386e90c22187430480db0142095412d8d1719fe3d74824822f046230bc01280890292051206dc17b194e03040be8d3502c2014c8288c5301b6045422c8d2b1e0e34b403d83df014541460bd8ca7018205f469a8161016a02b402985d92012039c617814500ea052405183df07b20f8c7fb8d2c9f0f345c1658c6c856f05247ab816118ce318c7c382b6843b0034051821d0bd9191e3538646a09f15ec2b24cc78bb2331c3478cfca09b413464c423f833a08fa826c2e31a291a163398684a09715ec14d504980fa1764120822aa08f15ec2b350459f82028a121c049048606740e6446f8146104c2378610a0870304650504199fa0b8c68b503f81020a1281ec0cf052508fe2ec8081047e08b281dcff3031140e61718134a06f014c05d808900d640d67f8860a861f1764187503380f2088a0a1c07f0bb20a4c05480cf028640c679880e702bd40be37886678dd6199a187c17b061d40b633f836e8c1f1a54339860ea057033c12282929fa301f406782451fa117e62fc8694a04f16442d182b8a01f3d5c05a817d0ace3f3e63e85e118fd17f605185fd00d53cee009803f02be051210dc21b201e24f452bc2f706451e062be8566856f02a481382928437295c2ec821b061a32343c085910b46176479d8fcf0571086e15b821b064607b47a18f6302f605fc62f82c50da2321a813c24502bd0ade2c885a3056e3cea7e7c0f70202051279dc21b170b0b444f44a5785aa086a370c6e30dc1263630c80a2930f32347ab8c6e8d331bac34c421b921a176410d8971131a3cec52b8f57130e345c6378055194e05945c280b502fa34d47e78cff045e0a140148ce5075a0954696807b07be23527e7c0c700f2094c8138d370ace15ac2b685011ea63f3c1f18ce50a2a34aa813c3e7204d2e167ab898718de329c0b280551a2e3cec2ec8147004a009c8128cff170a34dc81383d307c240a61d68d2ca04f094c03c88d4970b329c63785990b423ffc1f783fb07f234bc69a84d91a5611c42678459170940962ec822ea02708bc67f4987930e403e18a900f2051261e190893d8bb2404a498c5d91262261c17d893ca027403c5064a5792e226341908a569e77176c040807d049a1cda52bc9711916263464685d9204a26348078c8c931b25c479d9005191525c610d898d0bb20c3413f8970931b263452b8c8d202609fc807501394ae32344c68301130d403e17c83011579295e7ab8323131a403c55e830114ad403e4c682f914af31bc162820b19c926362c885a30bb2295c498827f141a403c8098f5705fe31bc16282cf19ca263410182b6a02740a4646500f8bb20c3210dc21b2032086c80785d90416404c80dc17f0625404e62f82c5190d086e10d9027191a17643b28231205228341158c8920260b04642901b190d40a617f8a56a04f295c2c885a30bb23d5c1918a0d05fe31bc16782c5131a339410382b6a01f086c1638a570bb20c8450682ff201e345a812c31714193cee2ec817b1e75406e119820b1915179e2e084ad0bcd403e18e8ca68437403c10d901b2032408e7ab9021858a31ba80fcd2d07c234da7aec07f1eb9406e80c8ce5203640761038cc8a0373d5c80c807f046217641158cff046608dc68b8c2f0412402409150198bb2405e0bd83128437403c11885d9191a3db41898c891f1605fc10d8c5f058a32342ec83131906060c64b817f18be058405a830d190e0c9c14682030412159c6428be903ae0f9c7ad5015832608b2809c2f70642080c808c2c1190d403e17b830105f20c8c55e500d846632127abc1791ead402603f85d92011402e03f85d9005e00c46178c532013039c0aa81449e4f0fbc2bc85668ddb1bbc3768f26a00f322429a8c92a00b099c163500387f24006287856a9fff15ac29085669ffb0fbc05b4feb87f613027dec3e307be3faa7a4c0cd1f793126073872e988f02a40568f48983331246238c190296307a623c153029a311a624cc49190605446114ffb8aca15ac2b683d304f53f8e11280a3043a190a11cc2391fc630aa7fccd091e0e341a7fbc3a9156e0ebc7fac02f011508e611c823519853fce3188ff18db6180a7d1cc091e0e30127bec05703ee3df2039c5d900e601dc03c8c8719c205ec7d14fe79fce01542ec811508a20c3418a818f098e12ec67c8459095a33b45d58f071fdf14d46774fed87c20f947f5ccef1e0e33b27f3c0d901be3f9a332c6ef0cc93fa619983d09fcf1cbc6434fe5816a0c4a55bc0831e0e0ea461b83bf1a992ad655a8ab70aa62af27f1c233184d3f8667785031a913f7e37486089ea73d4c13c4fdd990e324c2818f0719213f6e77286aa9fb335347e38d669faf13c47b7c58d1ede1aaa7eac5530a962eaa7e9c0d11fa3012404a4fcf80f2015c0cc8fad044a18ec7e6c6e90c853f2e1f580b69f93015c7d64fc787ee3e7a7e2c54d17493f0e0b1814d0146022c7e0c6110dce181a7dfc04b0131) (ReplayFast.packedGroup 6 0x314636857d18f519be0fb906b18d919160398c6904b6156c63e90510142317c03b816100a6191463b853518c6030405186130dd21894346814f874600240a781368c8b18e405a80ad00a63c1c1d68c7506520ccc2818c71070a0dbc34186a70c8218360fc81e28ab701cc0c08c690ab6077c039818118d2156c0fb8c6d20d6028462f818318de07cc633823f18d60b8c31c807704c2318c060816100a61764337860d0c8a2942337cc7f0b3e16642ec82271496190c28b86e91e0e184c63b83e1014519160c0807318d2156c0fb8c6d20d631fc0508c5f030631bc0f98c67047e31ac171807704c2318c0608161016a02b402985d90c1a14d42a6855d149a31dc05185831e0e0eb430a8c7b18ea0ca436d8389205918362cf859918fe145c29a8f0718ed156e0398181030631bc631831900e6060463486390142317c03b818318de098463180c102c202d4029860d03c614042ad856b18da31fc2818c751e0e31dc1f080a30c22184c37386e90c0e190c83b8c6b05c614d4113455b8c72028462f807718c60304637816100a6099c192893d1e0631fc2ad90708c7302b42ec8193033208bc635460d80a601cc0c0818318de028462f8c6918c6030403b826102c202d432086390d4e1b9c30c864d0c1a3e1c192827d127a15b4770856718fd18360c0807318c603040508c5f00ee31a40c18c6f04c2058402986410d4e1864051863d0db619bc322860d016a41dc635819905c60c1c113855d208e31fa83bc0a10302317c03b8c63018202b42ec822b209208c47ae8c1aa0eb0f841f28292a0e714d467f507184c6014c06180a30c22185437386db0c9a18f413e81e3156b15b42a5850115693c0e12a80b50ad6159c280856d03c63c0c13e506f845e328a836c183194d01ce16280728daf1bac36b858ca0d3066417190438462088a7f3c583053501ce0398ca09ee3176417c82ff1481313e2ec8aa30602281a039c0a102c2014c2ec80c12086060c1628c8700e633e47de9069061a41ac67d8c4f04fe3dc46709049047e30a40ad8cc1029a07fc4084f7180e6097c05186110c2a1b9c36d862d0c3e3f9a627cfbd02c202b42ec822b19c2097c7b88149029605346278c47185141ae05a9046a0d30b1c821506780a607cc832c03300d1410e1629042a0c7037c03b86270269404e05685d9032606648094ff5822602840c290631a5e3fd46938385072234ac699845f09a612ea831c38907264194695845f1a653fd60508c8d01be01dc08981850182058405a80a900a6418c08a861d0dce181c31690670316131c21183af078a3fd46175067815202b40a5814d18a630bc02383c5012d418e05a80b108a212ec2698d3308ae418c6955065816a02c41c4838f1a56349c831c33106ed189e31386250db61ba430f862f022a062c82fc451098e12ea821c2c319c9403e01981ff00d13d760178f5ca01314042b54f5d829a0222304cd15047e337a0bec25d04a6345a050d00f02fa05ec05082c31a69145605a83dd07c2354c6b982fd8a2a15aa06dc5351abd0286050817b02c202d405680530bb2036c8218ce519423ef4804905f19c23d741178231004a00a40ce8145075a33040a48cef00f60bf43748609011230a48248ce30636095c0fe8f5485fb184c31780a305fa062282fc0a11f7a403c0bd8ce5208604bc10d8161016a014c03c825d0146185436d867f20be33bc29a8cfb0ad614047d4850f19d94026017803118524024627505f81423ef480780b5015a014c78383ad19da0ca4199845906da0e1467440db81b63e261f38f791e8d036e81f900f02f63e2433d867f0d021b9c36d86c70c0e1854310905f19fe036c12f8f791a6d41861328d14a0bf0b0c807505b863609f282bc2c31a593e26807817b00a6415c16180b5016202b46968f07075a34ac014832908b23e240f55057a07e403c097821b02f6415c29a9059858633fa82bd00f02f6014c82b905920b614047d4905d0a2a0b0c695505d858634da82dc0b5016207ac2b5819b19bd416603d903f201e05ec0b080b520b615ac03d903f00a614047d485151a5632bc82c8d06a0b734dc65e8d1520b309747ad50578162014c0f681e90a023ea47bc85131aad403e050812f043605f40bd8f5702c2014c6348c6318de31f481f80c120a231ac03c825d0146185436d867f20ae31dc29a900ea0af02d405880ad00a63c1c1d68c7500520ca419981eb18e2140482ac38506dd40ae28081e6a01f3de463f4fa7899e104a7bcc0b5188b14442b5475f87ce3d1a1cdc57b19790a4e6588f07195d0776651823f1939076e2c18296814304bc10d817d02f6058405a80ad00a6076c16580a1194e34d40f681f703e607740ef80c11a2e332411f8cff00f20a4c18a839b0ace34dc1f38535014634b430a8f07075a1b6c69583290cfe3e9a1cdc57b0b0634dc69783e7099e0ade0518f79031d0a4e11f8cff016a02a405685db053640ac2bd85831a6e14d469683a91fd20eb20edc12f043605ec7ab80530bb2318c63780c104c2076c1928f8703ee0c6c149875f06021e1a149cf5718c605ec637831b02fa31f482881610bb2028c7aa861104621b9c7ae864d18d609f410f856d201e284a0edcf57056e306c017817d18fa41440bd8c6f04c2318c060816100a6415405186130dd217b430886e70c5a17fc303812f0436))) (q (q (ReplayFast.packedGroup 6 0x322467f8c6b029a0c6c83186038602215a13cc053006607f403486030db6194413c905b046633fa78ac065207e02840b080a900a616440c08f1518ce33246428c27189a330c17190629e2b01940588f038336081c0f245918162336c10385908f0f1844051463986360b8c493407380ca3e242b680a100ca40fc7c5816100a60b1c149820100e516462c885a30336079c28c8f15039d156e7bc8064852705f412b8cfe80e7028c30886e70c9a0c7413e40658142058405a80ad00a617642ad863902fe01942b3856d0f0e01cc6438ca119ca33e47de807701820a4c1928ce3063609ec118822b0af2338426c8cf307370b8c2678a08852741ac032407380ca156c05680530bb201cc1498cbb01823d448358d2306363c0c0c9819907353d4614980650ab607dc8358d22873708bc68942938f0e02d4032856b0a0202840b080ad00a617641cd8293190603047a88f61045e00a40c983ad0cde01ec6494f619f1632240cc866e9ea30f7c1f18f9285270e6c3c380b500ca15ac280856702c2014c03b8f511ec240b433783df07c60a4a816c0c3018a32942be8cb49ec302b42ec8193033241ba7a8c0c100ee0e6c0398787016a01942b3856d02c2014c835902d1ec2028c18d8f5104f940b605a856b015a17641ef83e320260c6c7818193033208bc7fc50138a1e346a1cdc0b500ca159c2a481f7073641ac06085791ec20f6468f4f61814201947cb80770a9202d42b3839b0f0e058402985f91ec13e5e8358c8a87370e6c6524f61816a01942b3856d0ad641ac28785791a36347c267838908253d1e1718a3680e71e1c05a80650ad6140431c817f0ab601cc0b08053130e329c8098d3500ee03047b0866f03ee3d1a7b0c3df07c634b47838d2a8f0f019431c817f0f0e098412a8f47a0d6345a3c3c0650c7205fc672825720d6338a032c63902fe01940eec1dd04c6099467241dd99f6098469b4065a05a18e40bf855b0142058405680530bb2019467d8c99197a34dc6b98f4700ee028c30886e70bfe077468a822f033a419c66f41dd8142326403b816100a63d1c05186130dd2190c31280a905c6066411182311e9604e2032d02d0c7205fc2ad80a100ca33e469a8c9703ba344c171878707c20f947aecf971abd1e1e0ee8d130332028464b807702c202d405680530146184c30a86e90db6190c33f82270a6a357c78383ad1aa60ca4199850320aa350a0eec0a1192e01dc0b080b5016202b402985d9045e00a40c9819d075a336c6af81f307c219bc280850306f2354a032d02d0c7205fc0ee832500ca1e1c7ae8ca119ca338c2f08f609ebb414c7ae81f703e6331a829c17f064a02b42ec8193032a404c1178cc70bc23e966518f6186362a8a7aec3e702c2014c03b80a30c2e1b1c35286110dce19340bf83250cde140c7ae850107ce058405a80b1015a17646958cff1a2e08bc115802904620dfc13c84510aa612d27aec5e11ee22a8a3c3c63902fe0c941f380a102c202b42ec8c87191a320c6458c890bc207dc18d822f0f0e064c83840658c7205fc0ee832507ce02840b0807900ca321c6468c83191606640fb831b20e107761f3902d0142058405a80ad00a6077410d8c871eba3e2c6449007014614d478383ad0c2a3f74648832906661b6c647867f20a93d760508161016a02c405680530bb208bc824823f0052064c60f8c8500ea07cc33785010a060de464841dd87ce40b40b0805300ee028c30886e70bfe01947ae8ca120ce07727aec3e7205a058402980770146019430b86c70d4a184437385ff0c0e18e40bf80a11ec23d742f08fa49ebb01dc05685d919fe08ac82482311eba30ba7d2d02d02c202d405484b3098e133c7d28d0d1fef160c2134fa58142412411f815b111a05348338c269ec3339467085e12092056c614814d1119132e2f084cb096533a667f814f8bc22e92032c3e7205a058402980770146185436d863d0cfe184c374868d0c4a184437386070c7205fc05a80ad0b3e16640a78f0707520eb428b83af06523d8419983ff1ed23e946748065186e05347fb4ce980ee33a46148035029a022a032c07700a6140c7d6836f00ca0e147e18c329f4b014c6508caf1956140c82a4f61815a02d431c817f07ce058402980770146184c37486250d1a053c1d683291e0e185436d867f1ec2328465a8caf07123e927b0c55b0c72136405680b502fe0f9c0b0805300ee028c30986e90c4a1a3430b86c70ce2053c1d483af1e0e184437386910c0e17647b085e105c60c1c5288a47030e133c7fb850319e53d866978d2b099e0e24206414f80ee0f9c0b08f6120a234b429a814ea0a317642f082e314813d862ec8f61194d40b631c817f0142176406080c3017603146418ca7197a32946118cb520923da46518f61996231c617186458a6a28ea31cc55b00e602840b080ad00a6176462f8c6918fa01dc31c90510c8a31ac1178029033a319c0f98c7118fe098c7b0866f018602ec8298c6c9ec302d405885010a060de463a4c7180e6028462f855b18fa02b405a85d90c8a31ac1178c69033a319c0f9822b20a218e403b816100a615ac2b3850118e219bc12a8c6d0afa0a0c6318c7b09b2133c483466f9ec2078a322c0730ab631f48288c690c72028462f807702c202d4029825b0c8a31fc2b585670a0219bc0f186410d4e18640518c718186) (ReplayFast.packedGroup 6 0x58405a80a90c22184c37386e90c5a189409b80df18de318c0c18c7d0316131c2678ff718f53e0e0c18f7f99fe097c69b4f799f0606227b0c1350d2a156c0508065207e3e2c0b0805302fe33fc69b825f0146184c374868d1ea23d6e7cc8d2c9ea30284032903f1f161a540b08053026a156c69b8cff04be028c05a80b1015a22fe1d688bf0666349a2abc13304f309e40c1855b04f2075c0bf836900ca40fc2cc85a108e2155c6b2c25f18d6344c22c8b7f0abe2e0a2abc27902fe01cc0328149026a1a54050903f1f16058402980a30c22185437386db0bfe187c2ab814d18a2313422c8c411fa2336c62ac1ff1eb531460298c1b1fa2403c633455782c2014c2ab8c63184f116408a4279829204d434a855b00e60284032903f1f1605840298cff1a6e329c12f814b029a028c6298c2f0c263f4462386e9199208c42f6864304f104d634a855b0142019481f8f8b02c2014c49880a3026a132a469cf8b0bb2234c520813b01be3f3a469d04d05c631ac68985e108b212d2265c6950ab6019405080b5016202b465583ad117e0ccc647413589960284032903f1f161a540b080530ab624c405186170d8e1a9430886e70c5a234c09a8d151a1a328c49e8d130bc2133c259413591a6132c0508065207e3e2c34a816100a6156c49880a30c261ba4321862505c604d4004800701be088c1188c2707160e246b28c7b023a037462d4c33875e0ea2469c0a100ca40fc7c5869502c2014c2ad89310146184c37486430c4a02a405880ad0292234c60c8a0f05c63b8409d800701ba088c62a823100960252507cca302963142469c14909960284032903f1f161a540b080530ab624c405186130dd2190c3128073015202b47a882e311a604ec6198009000e283c1118231012a309c1c48c3c9ea3052426580a100ca40fc7c5869502c2014c2ad89310146184437385ff00e634346518389029a30ac7e88cc31e2b00cc0354c9d832e410a626c053022930ce0a68ca3193a065c11b8222941f019481f855b12621a540508f8b02c202c402780471dc230ca469c0650162066c7bf44cb8142019481f8f8b0d2a0584029855b1262028c30b86c70d4a1844373862d11a632ac6268d151a12328c50784cb065e184c374868d0d2a0284032903f1f1602a40568149029631440238097075e0e72626c55b11a632ac0508065207e3e2c34a816100a624c405186130dd2190c1718f15044608c46264f1580ca01cc05881931e07082c0f24c4d80ca01cc054820b03b5309e0508065207e3e2c34a816100a6156c49880a30c2a1b6c33f86130dd2189430886e70bfe01cc05480b106de14040f481ed040601b4000802f006604d464e8c4d184d3b8602980a30c2a1b6c33f86110dce17fc01a838506560dbc681c06d0a0207b40f4483980a6005401688389957019481f80a118db086c8038c98957f30e46218a138a6a0e8a265c93d0996344a49ec0a100ca40fc644816100a624f2507c065207e328c0508c8902c2014c615815b029a2234689893d830231ac83182f9031122362f0888c9263097483048d38d2a156c0508065207e3e2c0b080b5016202b402983a9075a0ef47b483af11a634546818265117e028a469c6950142019481f8f8b02c202c4029825d014622fc6478c33005e3f0c65548bf8c2a1b6c33f86110dce17fc194802900a600d41c2806d06de07b4815483980da07b40f346958ab60da4032903f0142058402983e507c60f5c2c88c991a2a075c6b98d691ed234dc0c08c4305c632f463f814d20c51a4e228867381be0452328c6930d2a1b6c339867f0c360dbc0518329065e09741d68d0888df133c2374557a0da32ea039c0730aae0b1c68b455780ca01cc2ab8f9d1ef2349231cc14d107117ce17180090275155e0508065207e3e2c0398cfd04ba058402980a30c2e1b1c33880a100e6322c03281611ef2349465285571a4606041618c6c8aaf40fc67e825d05c6178418c830680e701947bc80728a9f014c2f9407380e60b1c653855700ca40fc163829300e602847c5816100a6176465e9075014618546418ca3064a1b6c1718a13141a19fc29a854e8aaf01cc1638317194d153e83a80b5015a014c2ac8cb11e0e0eb4657832906660dbc1c28caa84f73c1c6af427980ca40fc67f80a11f1602d405680530066065c0068225065214d48144073863a01cc03280b50ace0b1c192827904f640fc14980a10bb2155c2a7904d140d153e0508065207e3e2c0b080530a9d155e0508065207e3e2c0b080531a6e153e2a782011ea9153e2a78557157909ee05a856700ca40fc137826d04f634dc67f88d30466407213dc26f127a09b413780b50ace019481f85d904f6284c45f854d1a2a08cc1038cde84f709b413780b50ace0284032903f1f160584029904d043e3b844698611040e1b9c66185ff20c909e60328073058e0c9481f85d904f20c7455f8a0f1576087c1808cfe84f3019481f80b500e6159c1638293064a02840b08053063a3e2c2ec827b157e283c55d855d209a34da039c065207e02c42ed80730ab60b1c192829304f23c0c12545919f6e355c1ee8d6084f315b40508065207e3e2c0b0805304f2164478a8181010a00bc0ad8651046a18e46468c6f1fea053481b46398bb20c6c31c893104f624fc2ae8c988ca30284042815b0302019481f816100a6)) (q (ReplayFast.packedGroup 6 0x20411781f70326078a688c06507f6131422880530afa0cbc804837299b734342698d108afb3c9c2be422787f6411a039c07300ee05b4171822680e702ec0628072844f35cc12f8fcf1e0e354c1f2808300a6028c30886150dce1b6c30385ff0cfe3fc41138d2319b6294c6b38f6907d23edc6204a538bb617641ff856f0b0a29642ac8a5299b7014c05186150db619fc30986e90c86153c1b781ed03fa002c1958cdb0446350c0cd84fd00a208c40e842279e0e3f3c6b98d5307ca097c02980a30c221b9c2ff86150db619fc7f8805f0c261ba4321869100ca3e546b38227195632c6280820b03d1089e12f80830652002c1d58227075e32c42a6840e9fe335cc6a983e500a633e4281868b06dd3f3e7838d53070a0e246a183a71acd292e28b850314953efe0328f629f6f08d47db4fbd8a962c427dbcc330ce13e560418aee9f270ccc7c4c0cf07a12bbe1f480d715de0eb269bc1d71a6d3e0e0298cfb1aae34946a381f7006a0e140364cb18bb2287a338c02f01190c1e30b86c70ce2358412f816f05c61784183831519620c5c68e4cb187d632c4055858304160a6a658cd610b3e16642ec85171fc22942523cd590bb2136465884cf148d3de61608cee883b020c1fa83ad003a10742b34c9d87aa014c1978c9c9957014c64ec38906dd31561188fbe8ab7014c2ec8285045e33e40ce82610ab6336a628c0c3017630b2265c4cb01453136348840e988f07dc337493d8bb20204117801b12791076041841d075124f62ed85d9010208ac11780b7033a24f261cc5670ada09f2577c01d016d107620e80b68bdf033c2f7493d81a2094234ac5d90c4f0204117802907ea0eb22bec0530bb234246ac8081050a0314117838919de06741308cd10ab7028c0f98033099718547f8806c84f3159c17e8d1b0afa353209acd7308b231fa050c5a10b320da42388cff18d6344c68a84590bc22e0a039cc411ed2359a032c073018a02ec06180c100ca40fc6528ca3184632d47b48cb10ab632f429a8aef00ce082c486407380ca028405a813500e6324478382fd195501ce09a80a100ca40fc7c58161016a014c2ec8279030606046b2855b00e6189c78384cb0d2a1894374861301463d8480f82e3148228ec64e855d19791a5609b813901be0b8c63744cb816a019409a81831aca028481f8f8b02c2014c34a893d014501ce2ad82790302060c09a80b50bb2132c03985151e0e3d8480f82e3148228ec2ae905c8a2b355c657859107b6053455b40738292132c2ad80b500ca04d413c81831aca060403980a1207e3e2c0b080a900a6028c30886130dce1ba42ff86250c861a347a585151e0e157c06f813b05c6329c6968ff514261a2e002806a8abf31bc63b85518be6284a28acd2b05c61452265c279030606042654279826a0284032903f1f16058405a85d90ab630e46b2817f03ae097c6518c6b1f2a09e409b86250dd218bc7bc427980ca40fc61c855b016a04d46b281d704be328c0398ff904f202847c580a9015a014c2ec8149141e05346158fd1008e311c6618097006607fc1d780690bfe1b9c34583a10aa2157c1868287175d30e62ad806500e604d413c80a1207e3e2c0b080530146184c37486250d1a3e0c0bf81d7187204dc00480df18ea31ac7838c4c98730284032903f1f16058402980a30c261ba434680731f123e4c7838c390012037c626ca1318ed30e67c98f0700e63e240508065207e3e2c0b080530146185436d861f0c261ba43468c3918c632c4509811508a23eda61ccf0702920284032903f1f16058402980a30c2a1b6c30f86130dd21a3430886e70bfe01cc0a68c51189a11447db8a1318723f4462a8cd09f6f02d4058832906ed3e4e0a4813500e60284032903f1f1605846578c75029a30dc7e88c55199d3e260a480a100ca40fc7c58161194631ac0a68c2b1fa231546614f838c2e1b1c35286130dd21a3432186251f16058405a80a91f0604e409b800908460b8c6958d371e0e284c69644238c2e1b1c35286130dd21a3467f8ff91946344c68a839d0bc20ebc25984c7099e108c6864f8382c202a405681491efe3d2c7c18d2b194e3c1c0a5814d1a5a314c6178535008e0e841d780969f0717641718515148228ec78380db8bc2036a7a5ccbd1a6e3d2c17182310276001c1114f7f99fe328c6898d150bc212cc0c383231545186e30d80a29ec331fc1f08c76993b014c83146278302060c09a80a100ca40fc7c5816100a632bc63a8c9d01be189a7a8d03f1a0e0bf434a4d659aca097412f8d2b05fa34da6b2d03f19fe341c17e8930927b1844373862d0306019481f8cff127a328a64ecc751a0e34ac06f90388be31b6c2f846959ff20f8468a455792623dfa28ac149195e052c0a68c59186e3f446238c9d199d132e032903f20b231aa13cc0b504f21d7c6a9851504f509e62b382fd0afa354c1ec8d4c826b0284032903f1f160584029855b0d2a04d464c8c890996097c0514135826a156c032903f0bb2155c51d8279030633fc69b8f510a6a34b213cc5570bb228ec5208f610d2a156c03980a100ca40fc7c5816100a606146b281d7014615347c48a3d04f2037c2c18a17071231ea2abc5571ec204d434a855b0142019481f8f8b02c2014c7c480a31f0635961b485990b4211c40c28d6503ad3e267b0813500e60284032903f1f16) (ReplayFast.packedGroup 6 0x1a3435290831e0e427484a909b0c1a35b41718a13148217846af4d6d87fe176c6b685e10966100c1ce8b2b1ff241241e64d6d9abe344c1ce9049076a3102306c13500a641a41e9807702da0774051909b2106019430986e90c4a185c36386a5213a42541c986150db618f40598329001635b4228837b0a0218326b6c16d07a60b2c84b8c7d1ada118c847509b8c261ba4312816d00ee40742f9909aa13b05b41e9909999f233ec2f084b3099e328284acf070c261ba43469095213642642f08af4a13305b41e980af00ee426284dc6130dd21a34312816d07a602ac05780771e8a40741ce82e3075e0ec41da81391a8e310c0a4804b012d42662ad8d5f1426344a84bc5e10969425630886e70bfe014c00281f900d9420e057859f0b3217646a98ced1aae145c2f08a4117562e94171854b1a0e2ebc11f822b0506333c0f98912a0d305b41e980af00ee17641fa83f91a9233b413080a30c22184c37386e90c0e1894321868d1faa0e7400285f320cb341c824822b186e08c40464fd584c202ac0578077075e0ec41da8d3b186e41240258d0720d202621d1c16d00ee014c00285f300da341c0f9823f199d04d603b80530b3e16641b483d7071204d482381dd0a2e0e8c69a8ce51a6e05bc28180a3174a2e7c30886150a9a1b9c36d86910cfe104c2568370874704d482381dd07ae01dc029816d0746028a7a3ca13076a319e67090491851283e1718a1687470f5c1c490470c2a1b6c33f86130dd21a3430886e70d2217fc46983a301060ea41d683af0652103c7ea8caa87470e241eb836900ee41946558fe10a060e8c67c8ca10a963e9a469c3ff09b217646b98cbd203a133c7a3437186d20db41b88329065e41547f08d60826b0e241eb836900ee014c2cf8599026a34d4672816f11a634dc0ee85170a06028c5d28b9f0c2218542a686e70db61a4433f8413095a0dc2469c3d700ee014c1fa8d2d065e234c8488c9c91a719f433f86e90db61a3430a839d01460ed412d857d985e412467f413587120f5c03b805302da15f40ee80a30c261ba4312908308a204d40598065141d04d603b816d00a6028c30b86c70d4a184c3748625015e04bc2ec88d3026a156c11f822f08b2319c0c9904318d1420e30a86db0cfe184437385ff07120f5c0299082a127014c30986150dd21b6c312867f211a0db22bec3f502da0f5c1ff807700a6176c26c909301460974130857d19f233846509049099e0f3461483b51641424e1fa83d70c26185437486db0c4a19fc8468cab21231404827508f8166283e08c816d015e01dc2ec802501b20394117813b026e0b8c507508d82da01dc004832f02760b8c2be508b8c5a063a398c0650e6142268008d2aa10f1244236445f88be136a842cd2b1f8e31bc06f816b1f1f028c7c78114a10701ac002836ca10317640b18313194d41fe24884daa0c70f5c2b3856b0ada3bd62808ef49f770f941b48065098a114426080531f760ca419790551fc235741b8505581060eb27ddc3e500ca131422884c100a60db41b9838b0a06415277ac3711dea104a68ec6150db619fc30886e70d220e24029832f193a0db4281845119c612ec2b79062949b17647dd8a4c988f3ed403b8053188e347467781f70ade3d4a7dac25904c6338a511ccfd19c2140c7da4a218bb602141da83cd0bb2288c5128559144141f61f683f71a9941ee02f80b6949735646b48535149541e66519049184541de61e90491a1941c668a90491885292e1b4859f0b3217645258cf29a830f6c6228f448c73020c1f983ad0666019426083a905c6086417b85db0bb2411c8378f6909a6106412683250c72350450e892904de280a6a0c38b070a350231cc12f02b6176468c8c2d194a0e1431c506f858233ca7c4c083075a0ccc00e83a90bb63e547c480b6a0db019483584c508a2014c339906c9fb33f6463d501380a6140433781f7202541b66ab8fc718fd41ae1fb83fb1aad35761c583891aba134c6ac506580a61a2a831c4c7082541861fd8c44a0bf0e2c6b8505d80ca014c82d84c5098211441b68373071614042b58d6909a635c282dc3ed07f635a27f6c05307120db482f840c883b01941cc8ff907ca0f5c68a841d1a19336e1658fec996340fc029832f19b60fb46588d0d19fa15bc1c4841320be0db266dc06500a61314260845106da0e2c1c48cda996340fc02f83ed1a1a32c464e5059859631da349c06500a633b47e383f718d21a4c2624c4780ee014c0518c4703fa338a82accf709a633ca0fec0810c221b9c2ff80530bb208bc0ce8cc1006607f40344c47865e020402980a30c2a1b6c33f80650bb2140c64e837308a213141f6822f1a3e064c623505387ee131426080b708be035c26d504380a6140c0f9866ea06f099403b816d00a6028c30a86db0cfe01946848ce1206e341c7e39039859631aa81bc06500a60cbc2818373193a1144686902d87da1312815c2cb18fd3ec60328fb107160e246b88d6920530fb426984c09f63020402985d900da00bc0198c431f62337a80ec6110dce17fc68a8081050a33ec83386089a230fec62283fb044e3f3c688900fa00240267fa8d4907aa3c9c6a64ff587ba0f5c7938d589f9f095c1308ce29a23089c1fd816d00ee014c05186150db619fc31e8d111f9e3fc68048d429f9f0fec8004d4380a617646768d071a36)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc02980a30c261ba43468cdb1a0733fc6958d371e0e42746964cdb810e40fc1b8855700ee014c05186170d8e1a9434585d9213632c466782e31476290429a85591472144c6a983f31a91333e68983f71a0d32c681f85d9195f178452084b305c6133c651468b80ca1a2c655c16d21011a2e043903f06e2155c03b805301461a2c30986e90d1a32ac69a8d3707e634b419790689957021c81f83710aae01dc02980a30c2a1b6c33f86130dd2189430886e70bfe1a2c1c4805f18c60b8c09d80090002340c6554c63a07e344c1f98c378c2a1b6c33f86110dce1a4481f901d19623422345c38906e2021c02f807700a6028c30886e70bfe30dc34585010416079c0cd8f1519911a2e02980a30c2a1b6c33f86110dce17fc1c4868b195530de03b805301460e242ec8a0f0c2e1b1c352901d0bc2132626484b2911b05b40b78d3486e3021c181c511209d08861ff84cf09b2088213dc5d921260b8c2568a408443176451b8b95171e08841818cfe826b185436d867f0c261ba43128c9d19564234696408780ca17641898135010e34bc06b806504f61e0469b83711a56018478387d59a5a145605b84d3810241cc3ed43719a6e33942cf859906d2140c28b87d10faa02da13dc135010e34bc672859f0b320fac1f78d2b0a2e34dc2818b9f174a15342c18ba0810f04d4032816d010e0f4c13d84c1208e131c1b8845f1e0e3f1c7b08f7119b641b430e8cbd0dce422a22fc3d300ca130409785911a9a3da41d384d302b634ec28a8d51072221721b8c06506d20f942c88f951ad109ee1e983710ebe35cc1f283e104f642521b8c3d3208d021e0b6813500ee014c043845f208e077405186150db619fc30f83711f761a4c043813508be05b403b805300ca411c0ee80a30c2a1b6c33f861f06e23eec30886e70c5a17fc26084c7059622347e38c631ee2063a446ccaf0316419c0a4814d199e3f4461b437180ca131422884c100a635a483684d320be0dc222fc59f0b32176405783ed07ee0fec1f9905b20fa33cc6ac85170a062e7c51c8ba50a6a0bec2a6903715362e84143822a810f04d4032845f208e021c67c8cf319f6178406b87e301b71f9405b408782da01dc029813508be411c0ee80a30bb23fb41b48f07010e22341718a3b01b62902446c06100ca22347a3cd671a26035c7a3488d80c201942f087e5016e04bc06b80cf20ee32d40ad814d1119021e0b6807700a6028c30986e90d1a190c31285d91ad240747a280d705c606642f9839d0ec604e411183af010e0524118809b18853fb60ee813500ca167c2cc85d90a2e42547f685030fa22e7c51c8ba505c617842a68d1305122e827f6c6130dd2190c312816d00ee35a480e80d705c63d2e7a5813888bf05b409a807700a6176422f81dd0146184437385ff1fda420c1f58d6719e635a42f08a4105c6343411f906719a93fb60b6807700a6028c30b86c70d4a167c2cc83690a2e3fb467c8cfb0bc2425c5d2836b15e93fb62ec8fed20cb140c51c830117493fb60b6807700a6028c30986e90d1a18946b98d69203a0fa418382e30be63f5609c8fa989520e7222fc16d026a01dc032805307ea0fbc1fc8d591ace33cc6a6832f04c2028c30986150dd21b6c312867f21223ea41b98c7b07471144847413588be0e8c672813500ee01940298fd5098a13048238451098e077469b90850b3e16641b4838919a2140c28b867b174a2e7c373854d0d22104a7eac07707ee0fec1f98d2b1a6e34b4281832f193a41a433e854f8dd21a321d1c3a308bf0f4c1eb83db07aa411c7a243a3826a0ffc032854f098a130482381dd08be0e8a7a3c081016d0e8e03284c508a2411c03b816d00a6028c30a86db0cfe334430986e90d1a189430886e70d2217fc26084c719da355c1658c7508c235441c9840d075e0e8c6a48d6d81060ea21d1c07707460ed45098c372092341a668c05307120dc22a7c16d026a01dc02983f707f60fcc0ee80a30c22184c30a86e70dd21b6c348868d0cfe153c6768cef19f60cbc7a38fec8a9f01dc0b680530146184c374868d0c861844373860707e60fdc05785d90a9e0e248358d491faa0e841ce8535000a41922a7c07702da014c05186130dd21a3432186250c221b9c2ff83fb07ee0fcc2a78d491faa0e8c1ce454f80ee05b402980a30c261ba431286110dce17fc2a782e30c1b04ec000806a8a9f01dc0b680530146185436d867f203a40dc281823f0a9e32740f98cd0826b0ffc03b8053026a18341ec90991a6a3394695816f00c23c1c696904703ba34dc05186110c26185437386e90db617fc312868d0c3e41a419480091ada0e4c1bb8d3308a2118c08a8c6e87b30f641ea8f5ca13305b4306807700a6411c0ee80a30c2e1b1c35282c1213142562cf85990bb2354c6ab85170bc22e945208bab0fc6152c1718baf0512341a001c0530146184437385ff00da000c33742898bb202041158289016d183609a807700a602bc1e9860d1a6a34ac0b78f0707f234b40ee8d370146184430986e70dd2181c3469069000a425467f909d8a6a0ecc1d050958bb241241158c2f04620ed4046506994260e7467f83b5209230ba6b6cf071a5a01dc02985db06520014004832d00da04dc69381f30292332427e80511fa20f341b1460d87a604d403b80530bb205b483481dd0146184c30b86e90d8e) (ReplayFast.packedGroup 6 0x185437386db0bfe19fc6688451098a20e403784cb8ade132a037c05300de33ea41cc3690b32167c28b8d1719c6349469187d58bc2140c5d2460d80060e240438c451ffe238410081f919c501be0fb806e826b176450b40db80ee014c043817d0146184c37486250c221b9c2ff821920821832001c3ff010e176c001903f01b60b1c2c2827b026a05b44468d3719fe0fcc2b7855b9a5a14d45d34135810e000c81f80db058e0ffc2ed858504f6155c1c4807700a6028c30886130c2a1b9c37486db0bfe1a4431286430cfe04d418382e31a6e15bc20984a1081d0c1e03b80530bb204ec51e8001000e01b4136822284f717648208d251476290413cc54d147904d61ff85db0b0a33fc67e8d150ade2ebc5d385e10ab2344c64e83f31a11036e03285d907f609e403285d906260fd41fd8003015602cc0578389010e01dc02980db02fa028c3088613026a1b9c37485010bfe1a443128565107215b4209840f075e09ec6af8d35076a0b8c62081390292025a13dc6150db619fc1c4805304f634b4197830706d9036e1fa83fb000640fc1c4808700ee014c67f8d1319fa095c3ea400386d20ffc043859f0b32176c06d85850a2e000c0b68d37099615bc7df8d1689972ebc5d385591741000e04382c7010e036c2ad84cb043201dc02980a306d216642cf851707fe176c2c2838911a6288c0018cf919ca33ec1f982e31a3a3f845264a2386d216642cf85170bb2338c8208d250a0628e2469c219010e156c45f800319ca414467d400380ee014c05186130dd2189430886e70bfe04bc0fb800300da140c0008d37209a04ea45fcd1720a234922adc1dd1f6a3e12265c5db010e02bc2ec83ff01b6156c115822f033a0944118802906d201dc02980a30c221b9c2ff8691099622fc1fe8c4719f607dc7d848bf87120da41d583af0782103c2b78f828ab70da42cc859f0a2e176c2c28a231a29132e6718cc71a4a065482140db80ca17641fd80db04f30c4c44640db80ca176418983fb015e0e2403b85d901b634d42ad88be81b70fd40578389010e01dc02985d904f2036c117819d11a6339468b8cc904aa07dc01984ca91a70e24043807700a63f3c3eac0a30c2204d484986e70a021a442b2856d08260c1e2568af484f30fd405580af0712021c03b805302fa028c30881350dce140434885650ada104c207827b075e33946968d17076a0ec40fb8f53185e315469340db87ea021c03b806500a633f467f82570146184c84986e908a21164312908f18d5021e0328267010e017c81f80db07a60c1c3ea8f5104f2234c69b83e106e2035c05b87e50aba1f6a469c75f00ca176432282e308be1d8c82947d5860e0f4c1b483dd06e23e543c0859086e33e246ac430787a60f5c1ed83d51e8a0bf47c48d4881b7019465580650bb20c4c1838371010e40fc02f826700ee01940298a0f04f2359405186150db6187c3ea88d318c6036a3eacd2f1a6e035c7ca87d498c7176463140db9a2a33fc68685e101ae036a507d07d141e30dc6578cdb20a2191266dcd2f07d634aa657ca0f1ad20fac6ab4c379a1a0fac6834a0f87de0fe46a6430780ca17641898306874f028c2a78612860f0dc4043903f00ee01940298307208e155c05186130c2a1ba436d868d0cfe0e9c6578a0f00e613047c48c371aba0cbc7cc905c995f01dc0298087207e0dc418390470aae028c02f80650bb232bc631c2e314821d8c2f080b701ae35a2183c371010e40fc03b8053060e19442ab80a318c634bc1f68d3498c7184c374868d06e21944043903f00ee318c03983ed07e6416c7cc8d588ca30fec1f78d66860f0dc4043903f00ee019402986510aae028c30986e90d1a0c1c1d3ccff1a5e34dc7ca8f5a860f01dc02980a30c261ba4346862506e2021c02f85d9195e0b8c5208ee1027604e42f08d47001235a41d38fa9060d32be30b86c70d4a184c374868d06e2021c81f807700ca407468685e11f2a12cc684832f09420e72328c07707ea0fbc6ac8d2f1a1a0cbc12e82e30146184c37486250d1a3f521b8c065195601942ec831306e111be26787cc86e30dc4043805f00ee0194029846f1aca028c30a86db0c3e194462288d31a6e34d46958f0720a6134c69648d3a07e017c03285d90c8a13148368f890ce60b8c51d87630a6a414c6a4467388a2014c68384650ce631aa322c5d91aa6344c6b98f0705c619146af465180ee014c1b8808708de359405186130dd21a3481f88d30ca2340a469c371208d11be1b88087207e01dc0328053071211bc46985570146184c374868d141e33fc69b8f991f1234b2507c6150db619fc30986e90d1a1894043903f00ee01940298073098a11447c4836d0be630da039c0771ae6344c0398f991abd234e1c48087207e283c4698d34941f0e240328053098a130422884c720c5234e2ec88bf941e344a237c371010e40fc02f807700a611bc2ab80a30c261ba4346865119fe34dc7cc8d2d010622fa328c6170d8e1a942558087207e176465788d288df0e241b88087207e01dc02985670ada194465384ab044211ba328c08706e215ac28085670ada40fc255838907fe01dc02985d909b219445078ca28ca3133c7d387cd0ca10dc603285d906260dc25bfcb8f095a2dfa345c5d9148228dc2568a3286e31a2c1b8816d111a0fdc69543718d16021c81f83710aae)) (q (ReplayFast.packedGroup 6 0x1be001827b00ee014c09a81dd0146185436d863d0c261ba432186250c221b9c2ff8005010e0da403781fd060e0b8c6728d3703ee140c7d643078b32167c28b808700ee176451d8a410ec604ec09c8a39000e03740a48559044631747c18231046a013c621828581a202520fec599026a167c1b4851703ba09ec002807700a617640fe8ce519fe34dc0fb80810a062e7c3378ba50326153411682311ea507f609a827b00ee014c0ee80a3000a0a140fe8ce0850b021c001813500de16642cf83690a2e0194142893d0bb2419468a4285810e000c09a806f0b32167c1b4851704f601dc02981dd0146184c374868d000a176405783ed050a036e06d822a850b3454039850319d101be2cc859f06d2145c2ed8cf30b0a35a4281806f174104d609a827b82da058c6534135826a09ec043817d000a01dc02985d90146184c37486250c860a1467282e30ec604ec09c80070292088c1188235046630a47e98cc0850b185436d863d07de014c0fb8fad0a0215e42b1427b810e000c2ec8d2f05c60c847b88a06826b3c9c00280030bb233cc6868d2f04c20204115816d01b708c43064005810e0b1c00180871a3e01dc0298d1702da001469282650146184c37486250d1a036c68d8f9b026a40fc2a88cfc826b0fac0328ce30c32348c45f80e1927a33f206dc0871a2e05b403b8053000a349413280a30c2a1b6c33f86130dd21a340018d1f00ca038481f8cfd01b622fc1c5807320523482070cd251a3e20e41f68fba800b021c0018f271a3d000e032800307a60f5c1ea83d91a823efc0028f071f8e34b4016d05919dd00161ed83d707aa3d141e985d91a56352404183ad0d2a107419982e31a760e3c50b4003810e0b1c1ff80870bb603842c2800300ee019402985d904f61584002903f0aae156c0b680a30c2a1b6c30f802d0ade104c51e864505c619cc262402d81c2001481f855700ee014c00183ff010e176c2c2827b0ab605b405186130dd21a3432186250c221b9c2ff812f0bb20c1a002c56104f60ffc04385db01c216140018065050a00140b6816b0fba2232002c0e103ba09ec1ff80870bb61614001807700a617640028d3719ca156c2b784cb03ee02042808f530cde08c480a400581c2077403b80530146185436d861f0c221b9c326827b07fe021c2ed858500061764002856f08262ebc51e82fb04fa07dc3498cf8800b04d404080e103ba01dc02980a30c221b9c2ff800307fe021c2ed858504f60a1403085611e8a33ec0fb800500da0e4c1c78d711a8e0cc41bb84632055001603b80530146184c374868d0c4a00b40028001005e0e7409b860d18860ebc0a48231013904d607081dd00ee014c05186150db6187c30986e90d1a189400183ff010e176c2c2827b050a3c1c2b08065026a1314349906d206e1194165855e8ac309ec1ff80870bb603842c280030d9240fc2ab855b02da15822adcd371a5633fc2b78f070ab5158603b80530146185c36386a50c261ba434686430c4a184437385ff207e0ffc04385db01c21614001812f0bb229341fb864519620c1e7a28d15209a17cc2b08306949b17646ab8d070ade0b8c51e46c984f60ffc04385db01c21614001828507ee223400180e107fe021c2ed858504f60a1478381dd015e01dc02985d90d9234dc6728d2d0ade07dc5d38f530a6a08c4469c22b19fd1b2600180e107fe021c2ed8585050a0fdc05785d9026a08ac118860d19f6104c67c460d80ee014c0fb8f711ea904d603b80530146184c374868d0c4a0ffc04385db01c21614001812f0bb219142098f451a2a41342f981350ac328f4202839c882715bc2f08bae850b167c2cc8d570a2e132a13dc3ff010e176c07085850006345c68d8d2504f602041428ce30c1a186469185e10826158230cc065098a11947c3456182da01dc02982650146186435386c90c2e1b1c35285e1096615842048af48c1b021c040828519c60864132816d00ee014c2ec83f7045e331c691819303e6178433784139756152c5d740e180ca17641898003010e01dc029841301c240fc622829307f60fd41fc888d1a9234ac68380a30c261ba4312868d0be60ece1d9839c81c3000c20980650c1a03840b6816b111a34ac3eecf9f18dd038600184130c1a422400184130a92021c03b80530bb2095c05186130dd218943ee82e31476290409d800701c603844698a3909c216fc2828a238dae1ae2469c50f202633b23eec08700ee014c001841304ae028c30a86db0c7a18348008ff08c1b021c03b805307f60fe44468ced1a5609840fb80a30c22185437386db0c9a18f430685010aca15b47b8827c8c1b33b40298fad1a85104e04390031a35000e04382c7000501be7e28b9e80070ffc04385db0c1a1614001838900ca014c037903f04f6104c0b6888d1a6e1314260856f099611442638ef488271834037903f0aae021c1ff85db0b0a09ec001838900ee014c05186110c261b9c37486910d1a104c69b8cff0ade3e643ee840f186634b2209c60d00de40fc2ab807700a6028c30986e90c86189430886e70d2217fc04383ff0bb6161413d80030712019420982e3060d104e68a856f175e104c2f084c70982344a037c3ff010e176c306858500060da403b80530b3e16640ee851700de028c0b68d370996345a037c3690b32167c28b83ff0bb616141c480650c22) (ReplayFast.packedGroup 6 0x3141e980af0002086c02985d9192232647839007192608fc824822b00f6321460f8231014600cc1da8fc1011901ae018806b014202cc0bac5d9015e01940b8c147004a3c0a050c5d9015e01940a38025045e3d5c000821b01420fcc0ba817118fe31dc29a8c6a82eb24c4000821b02ea03840fe8503205505d606283d3000600b2050cf570b320da42cf85170bb202bc0328147004a08bc4988027071203141ff83d30002086c02985a1000a0ff423883ab075e05d40508079014618443738691081e103426781f70a9632f20fbcba5095a2df20baccf9059631f20a7cc7f059633ea070cd150a06338205cd03919c101ae06283d30002086c0298c9904ca01ac81f8f8b200e0fcc0028c970146178430b86c70d4a1322035c001193209941c48369018a0f4c10d859f0b32145c643850300d6401c1f9814f192d01ae0008053047e41246428c1f03e617aa018c00100ca1764043813900623234697807f1eea051c00c80e7017200044c38c8d2016014c1e983f507f60fe46968d351a560cbc0354031a08e021c00085990bb216841fd83f90062038464a86511eae05d463d403180020fec00283f907a602cc05780870272014c0398c9100f209747ab80a318ea184437385ff00620b2c67640e180020fec1fc83f50b3217642d080e11926357c7ab8c7702eb11c422c8b83060228ca070c0e1207e00041fd800507a602cc05780870272019402985d902ea3d5c0a3802501b207ac2808c9d00061a0412e86c71a2631ac3108c2682eb038481f800107f600141e980870272322412e817481c300041fa80e100020fec00283d3015e01942ec81f7028e0094117822304ba09e61308ce08447021c09c817483ef00041fd800507a6021c09c8c8704c205d68488002827701fc7ba81470032039c05cc0b9016d04e606080c5196900c6000806500a617646488147004a039c62c8031026b3e0403440e1992633bc7ab90588173033c0af406b87121164035836d0c5217fa043c3ef0f01001e00080650bb2323467f807f000d01ce00080650bb2324468380079f42051a002c17102ea31f47ab8c968007014c03d8f8d193900067df800101860304652800100060304653400380e60b8c00185d9000d000e03980650002030c05d80c50006001405c8087185e34dc03e8f691a5a14d43ec8fcb01bb339469b859f0b32145c6958503173d021e03280010172176403982e30ec61d840628003018602ec00280b70bb2290451d859f0b320fac28b8a390ab20b0467d40738002030c7d580010176030483c40678b3e16641b485030a2e1f445d285e11e8d00162ec8d1f1a5e35a483b82e320a228ec6b385351ab20fcc1b8400380ca000c1f787810002031406180051a2e0b8c2ec80b918a201f43b080b68007000406280bb0186176468f8d2f20ee0b8c0018007800e082c4614007800217640338a16800741bc6974001810e1cc400080870bb2001c039800b00060b8c51d8a410aba0c9465e80db8636281a001c00100e61d7c001901f1a6e34d478383e508bd01ce793807281370c840374073800e00041e9800300ca34bc6228cf300e635347838d5907be0b2c7ec407380020f4c622800307ba0f8c6ac86391acd01be7b88c4e800f00040018087000e1d7c005807307ca0f847ae845f064a41d4783806f1a5901ce69b8325197a01be18d8c4e80173e7469240078002001c67f800b1ff20e641ef8d111a25002e20e8ff4800f0f4c34a900e800b038468f40019f7e0014001808700ee0194029827b000240fc14980a30c261ba431286430d1a01bc06d8073000e34bc69b8d2b1e0e34b4269853514260e84004800b075e04dc1128149046208d461780d10135001e507829304f601dc2ec82e314761d8c09d8139026a001c06e80df0292088c118823504662adc13c855f20a214d43228fc71a9101ce06d806f000609ec03b8053000a021c000903f0526028c30986e90d1a1844373860700e634bc69b8f991a5a020c7b483e91f6e30ba039c0db00de000c13d807700a600140438001207e0a4c05186150db619fc30986e90d1a190c31280650bb20b8c51d8a410ec604ec09c8009000e03740a48223046208d4119813503ee09e4828855900e60dcc22884c484f331746218cdf009a0a120fbc5d905c61d8c520807701560fb41f48073157e178404a8c5d009a337a09ac5d9148228ec2ed858504f235a206dc06f04f601dc0298005010e000481f829301461844373864d1a2a33fc1498321062e080454e8aa30a9a09f2037c00304f601dc0298005010e000481f82930146184c37486430c4a036c09a806f1a5d04d600180770bb20b8c3b1813b0272001c06e8149044608c411a82331e4e316c61e8cd5188a0134055809481b740fc686806f87de3112000c00304f6001403b8053026a077405186110c26185437386e90db617fc31286430d1a18f403780db000234bc6958ce51a6e3c1c0fb8d2d1f5a284c280832d097e349a000c0030432283c0ee827b00ee17641718a3b0276001c1118235156e00040fecfef19f5000613d807705c604ec000805303ee01a206dc06f0006021c03280db1a5e336c49e8cfe81b701bc001808700ca036c6768ce119e60fac49e40db84f604d40ee80db00de04d400280871a2a3fe41cc90370c8a17841928fa481b7020400285d901b5))) (q (q (ReplayFast.packedGroup 6 0x321c03380a0800b00240ba83f907f6176c8248087079a1764040822f043200042cc85a1000a2ff46968d2f0afa34d46958067076a31bc2388459163d05d62ec8081045e006c1448566800b01dc0028087001202042ec822b0462412411f8faf2012053c82380ab0bb20204117801b002a08ac7af806e82e70cbc01c83b5017e023400685f10c15053e00081151811019e012801b0b3216840338118822b00045f98c0d17de2f8c1308039076a02fc00cd04501190026004800518da05b40b5888d1a5a33fc69b8c6f1f8e0452002c019191a089c0024019844e2232004c009029e00620b8c00117fa01840388041007e3ee460c8888829f0b04089413985fe20da089c2c318d103860008bf305962f9a039c21500e100668108ce4801300240018c6d003201cc069805d01c234b428a8d3681c331b417180d300ba17643b180b681b335cc26c80e11ad1006600c8f791a5900660018f8b00ba002403980d91f8e0fb42558019022634dc08ac53501b9044e7d783d30156044c2ec82e3022a28ec29a8cbd0192028c30986e90c4a190c7a5411594963f6206cc0d906d20fac08a8d2d1abe358417185e1148d045626c81150c8a34d208aca0f01c2329c69b84cf0a6a2e3a070c5d905c6414451b84cf19790366055859f0b32145c05cc3fd042a160c79c852e80e700042ec8bfd181231c460b40038006411a033c11f08cd019669780c9194d00c60008beb01923032004cd09006234541f08ce100ae00045fb80d31912017400c8f8b1946019400480a3017a30ac03e80b6801334541f08ce100ae185436d867f00123f1c2628d0708a20cbc07083728013185c36386a50c261ba43128ca31a2a0f840008bf701a6338467f8d130bc212cc7bf84cf026e019c004842280cb328c6848d1507c2338402b80190b3e166403280a30192343461b83ed07d60384689851719d1019668a83e119c2015c0008bf70c2a1b6c33f80651a26333c1f6832f01c234342fb836e80cb185c36386a50c261ba431283e119fe17841d184b48063021c686800117ee034c02e8ca30006089c05b84d908de344a00cc01904ba096c672401984f233fa001c3230005001e8088c8c80070004001806f042a2ff2001c0ab209500067df800100ca014c2ec80030062323468b898700fe3d5c0a38073004a009c06c80191a5a3c1c1d683ab1a560f4c1fa83e907e60ebc003822f0aae34dc69a807902e604e40514019800200c44c38c8d0bb201fc03281470032009400180732016086c03d811519ca40fc67f806b0a6a34dc09d80b902e6418469a40b980a602e4051413b87a60f7417e8d2a822b00040188987022a05946534115800600c468b8001130e32342ec807f00ca051c0738c5300e63df42ff86e70c3a184412a807b01b2014c051811507a60f7c22884c51a6904e602986110c2a1b9c36d86910c3e04e463d8c271acd04e61c4856f081d04d61fa8c448173014c30886e70bfe04d2050c2cb18bd01ce06080c3194901ae0be829319f900c604d80038002086c03280530bb200c40018c8d130e34dc03f81472016009c035807904be14d46968f07075a34ac1e983e907e604e46978d35071205cc2fe406b800e000e01880650bb601ac001903f0172028403983ff01060ea41d68f9320f5000e035800100ca1764001813b01063c1c1d68c91004e051a09dc0030062077403580650172000410d806500a617646488c99190e324c039806100f60f84040823f209208ac1449053190a307c05b8005192e06540f980bb05021784337854b1235000e01881dd00d6000403280530bb2000c262845102760e6404183a9075a0ebc014802706520ccc7988c8f1932321c7ee8035070a0f941b9867b0cfa1a0c37386e90d4e19dc2f68641069e0d3411780010436137c0298f8b191206647d6800d03e60b34164842f1fad04ee03580650006131422884c106d200c40ee85990b4204ec7ab908682770da42c8800100a632646438c9300e6140c197823f06e63214341819503e61a9c32081e280071664018859f06d2145c0ee806b00020194029800500060e6404183ad004e0ca41998f31191e326464b8fdd070a0f942f0836f0ffe19fc36d8615014602ec09c8f69183d000e018806b00ca000c05c85990b3e0da428b800100ca325464c8c87192e01cc06b85e10a0602043fe80b6800700c4000800503ba01ac03280b9018a0da42c880011932321c6498503000502e62ec813a80e70004636406b80d601cc0598031207e05d4050c0010436019464a8c991f2a401a039c00100d60284057803100ca1764039814f1eae051c012822f01723c1c7ca8d4c829f32541f58c90814302bc000821b00ca17641f6905b07e632546ac81470a6a00941178d0c80e71664018859f06d2145c035800100ca16840398f951ad232546798d670a063d5c2f08c7b08e211645c440738002001401881dd015e01942ec80731eae051c012822f017101ce1e980af0002086c2ec8c99190e324c803807b047e41241178c85183e064c05d904280d702cc0578031000201942ec806b00e600140a7903f126205c4050414f800201ac0398005006207740a74073816602bc000821b00ca41ac82983f300e614d46a4414f815e01942ec80a11eae051c012822f01723c1c67682cb18e902e6000821b0172053c29a802c8143) (ReplayFast.packedGroup 6 0x3d5c002905718ed001603d8003025e086c00280b900de07b40388987194e345c02a81652046339481f820500d633fc6648535046634dc09d88d480e3001404d406f800602e4001806f00b60364054807081b3000c037805b00fe17647ba814701ce3ccc0af40b99eae00045fe82c317cd0016001812f000a03640f68971041202e206cc005207e017c001812f0bb60c8c0a1821b0da2079412780b9002a033c03840b9800a40fc0008c0917ee0c0c29a8c1680cf009c0098364800b000c002812f00ce261a002c003000a0854001800500de034c051c05b00e101be020807f0bb23cea032c043041d00b602a805718d100167ab80e08007000c81f8005192631b40378c9107ba00b4645806f19220164646903f191209740008be91f16320c0b380c7063601940f68205201a3d52032d03f191a320c0b38c8904ba322c063831b00be1b44645806f1922016481f8c891f16321411985111ff500b60028003207e0c0c63640078202409a002c003207e3e2c02f80010bb6001c0028bfd1a5a345c67f802d1a6e14d403280d5014601c40208043007e3ee412582391832207a051c001041a2ff2032c0051a5a000c81f8cff1f16001c0168d370a6a329c68b83250bb61614697856f063a2aea016cf270276329c0b18d17018e40fc035806f1a56016405186130dd21a3419783b31a5d00160018007064a00b4002806505c6037410680d51f21019606a8325207e017c67e8ca306360194651815b022a30aa002c003000e0c94016820d000900261ea83e11ad100160018007064a00b481f80b901b20b8c06e800500be01c405480ab001103662ed858519fa34546518d0d063615bc54f4005800a03641718d2319760c6c06d40dd8bb2010401f8fb9183220ea05cc003000e0c94016903f00be311405580b900cb00fc1068070805b40fc0164007800600040328bfd02da01946968003207e33fc0038d370a6a00045fe80d30412329c02f8f7702250196032800118120374001416d8b0605b2032c003000e019406ec16d01a6082402f81e901ba00540f2416d81a60824191829a80cb40fc00085d9182e31c45fb4007844e000c81f8f8b00be0004446800717fa34b467f8ca71a6a082406983df00ca34dc2ab85350fae05c46958f990d1a1ba430980a3017a3ddc61740659a6a0f7c0008bfd194e40fc043806f1a5e01946958221099e016405186170d8e1a94258845908a631bc08f8d32800f000c81f8007064605b465d8d1305c60c6406d416d82da0b8c82880db063232f20b6cd151946178418c8aa2829f0f7c1f08d72800f000c81f8087000e034c1048323209501be1fc82fc800f00045fb82e300dd000e001800682370fbc2b34003823633940018d1704aa015c6968077194e058c06381731a6e407c05186110dce18b4326816d063a07d413e856d0ade34bc0a78ef282db329c0b180771a2e031c672805704aa407c05186110dce193469b832500022ff40be80d51dee05b46648195063a19bc55a827c82fb34d469b8ca71a2e176c2c28d2f09b2133c2b78b9082e7345c65380c702c60c94672825500ae01dc18e81f502e634d41fd817d01460f74844417d87f6031c12a86110dce193461c417380ee17641ef8f550eee281c54e8231043e234a0b6c00117fa016c0f681ef00e2010c664415d87ee145a0a7c4c7031d046e001809a822b053442440dd8a4201c206dc5d9140d02e62ed824d02b602e417180db0bb2281c496831b046a308a06dc5d9194a30b40a6883a817333f46158ca3029a0c6c424402d800217645fb8bf917d60b8c06d4009898241fc262400589b233f46518d131a1a0c6c2678a968007176400280ad015202d40b08003191a324c643807b00ae09840048c6d193208fc824822b045e0f846428c1f0462005401c802d003202f4641402d80022fa41d783b5192a3bc414184248013099c7cb4003800a02b400085d900122ff400180b919fd000e00480031a6e0014696802d0a6a0372089cd2f1a5a176c61783cd02b60ed40a6887481bb00045fe80a9042a05c205cc0b9045d036682880d880df136400085d9182630345f584cf146d00b60028009005a34b2033c2c519c900b667280b5208e34dc69585030b32167c28b8ca701ba14d467f857d209205340ad888680130c8c0374005800217640048081045e001405c8be8800b17640048081045e000400280b917f9001603b80050bb20024040822f003608ac1189049047e05b401680a100ce02e6069801b002a01ca033c00100ce3022050c0d71f95019e0008c1707c22fcc02b8114805b05b403b80050bb20024040822f0036019c0508175005a412404085d9045608c411785990b3e145c7d78193043202e408985db079a0b2c63d8c1b18ea0ed4510850306022cca05cc07718fe35a483886091aae037c0b940a18bb20024040822f003608fc824822b0462001403b816d0142034c2cc859f0a2e02e405b40a18b223ebc0008c09022a05d40504067800a16447d785d9001202041178025003608ac1189049047e08642ed806702ea0f340a780d3016e046408d811f096e057460c82c118ce33dc6798ca109a221c41da8f7882eb035c1f680b680cf00142ec8009010208bc03380a18b32167c28b800117e6305c60287d5182500162ec8009010208bc000817507f60fe40028c8d17d2)) (q (ReplayFast.packedGroup 6 0x2be00f80af015a172c39a856b06261cf42ac83010d8f38f4362c2c51d051a0634086c5043e1f6a362c6bd003e02b404083131cde0b1471746898d121f8225ec6890fc212f42eb87be8d7710142b844bd8d0e114400f80af015a008425e86bb0b9607ac18986c50d0238ec1628e808d8b1f3425687e48d773c5c24c86bb0f591afe2bc84268d7b00840f2852303d51aee24f84a70e091ade24d8f16891f123c30346b19dca1792357c3010c951a9e29e86a68cb70af432d46a180fa020414386a08d5312242f946a7810601f420c83cc8d4b137c278402f805e01a200fc689003e02b408c85d70fc11a8629f824c8cd70b34335469385f20c043c4468186021f920a6c07d00fe053434046919c2a0544707414d829a384c0a88e068d031a0472b468d84561a2e03283268d1302b4189832305ae1dda343c07d00fe056a341c07d00fe055a340ce1102a6380a0a6c14b029a37e233fc53b0bbd19f6025809888b723f4477834711b9068e2c3858908b506860d081a30b55197603c82531319037e06f865c8cf7041411546778b7e179233ac3f9044119ce2c183eb084919c60ce822c8cdf1bb436e466d89be13d2331c5730cc317ec372439d8a6a0e7232ec0551f1d01c6129827700e240ca04ec2610a82150c04e465182f203ac08c464f87ee0882176c2ed0459193629c82f70432089a325c21f0a9a3a7a324c09302bd191621284d88c87138436b4641864e05d426d463d89ba13c231cc5070c6f0ae4355463389ba3f5a315c49b09ad189608082348c47041c11a46218b3a08d230fc0e7027d18762a685e48c33136c26b83270c2f05d41914615847e166c78b461389de0ddc3614367834a3c121afc35f002e0d9a308c3c106cd183606880988c17012c1e0833306c118262d382608c0f173478b45fd854a0bd22fbc2a5046917ce21882788be316dc2e945ed86ae09822f5c5b30bbd17a614683268bc316bc05c410b821608e22c8c10d04f9163608182788aff0a1c193457d8b5e177a174c66505d1158e15282268ac30a1c2c2455f821a08aa2aec6e10d85156e13f83208aaf0fb420f80b68aa30bb480b444980f60f841a741899446141a044c1890892022228acd6d1fd2415227fc5b30b5e074a269c03f012d132e2a283ce83b708440ed44c98af60a6225fc0ef054a04fa25ac0d3008a11c2259c11908c204b2258c1cf03a20a9c11a433d8b1e177a19dc33d067616aa238c215014511be1fc826488d7035c7f3442380ba108a232c309016d05d60c1817488bf060c77c445386560db2227c53d0bbd11360728118889705fc02e8ffc88933f7c317442f8086028a211c17f016d062e7f9818a883b0fdc10d44138afe177a207c02906c510362d685de87fb0d3c62643dd8d2210321ecc4fd06c90ece06680a2875b03441e28098866f0cc41b24335866e0cd42d543ab8792177a00cc07500310ea602b866e874702f47e143a184ce294a050c06101410e7e03a867080db014c036406980a601a2046c0750119089603c822486df01641b7408980ea02221cec07b073d0db602c836c83c7015c0f1437f80f60e72045c07501150df637186d886f71b8c35d43798dc61a821bbc6e30d5d0dce375864886e31b6c330434f8dce1e1a006c6e7001905de33a8176863319d433643078cea197217ec6750c950bbe3548688859b1b4c36242cb8da61af2164c6d30d0d0af636986b0850b1bbc14242bb8dde1afa15cc6ef0d6d0a6e363866285271b1c31942898dd218da142c6d50b1905de3158176801b17a4006409b8182014c04d41cb80c2072a04ec07d0139026603e809884fb16cc15d41e580be079213dc083075507ae02f81ea83cf017c0f341e980be07a2117c081045d08a60408228845b020411642798b62112a132c06106f1046602e8118812f01f404b409580fa0252130c5af09fd09762d8844e847f16c422442398b62113211ac5b3057108ae2d982bc844f1764177414180fe050209fc07f027d051603f8144844701841bd422180c20df210dc06106ed00161cc8004841f00047d141fd8b663c020fbc3391df907ce06a8ef683bb000460b41938002304a0bec001182105ce0008c0c82e30004604416d800230120a3c0011801050e0008bf8827700045fb413780022fca08ac00117dd044e0008bea81c300045f340dd80022f8a06dc00117d103660008bfc817315042ef409ba07601a2039c545049501c6327864280df01841bf4005800640640018f411e861764189806f1eda02b4812801500f605840bf823f209208c40398001000a2f9a037c0030bb20c4c0bf806f0136085400185d9062605fc05c809a80df01c410d80030bb20c4c0c1817f0b3216840ad806f1756222460c80d9024211ac26b8b7e80e3000c2ec831302fe026c10a80030bb20c4c0bf809b00e202e601f8f431e7901c600185d90626099c0388f9718d901c600185d9062605fc04d82150006056c2ec831302fe026c0c180b5061a3d0403885351f0a021c2b384d9050e02e441d821f103502e62cc85a11832036405c812108d501c60388ca281b332ec0a68c4081731a2c10f897712da12b44b4409b80022f9c1628bf280e33384615814d102207c477b8cc280df00045f5821b02b62f8c0a68888800b00045f48beb17de2f8c06f8039029a02f404481370c0e1b9c31140038006) (ReplayFast.packedGroup 6 0x154c33b48698902120c43448898902120c5824875869219b2437c19f045d20ee240848308ea2ba241cc2d30f6d134681785e4899b20e426684d119711cfe39f82d70eb120e665b84cf1ad520c616c88b69037120424189b48f1b0b5c4da418b8182062a259c18109651bee2ee86fa8ef316fc3bc4457903e115a339c0d70ce5076e06b81da874315241d04037806e1e321cfc0bb073d00060008efa8d2b01dc03d8c931e0e324403c8c89207e321c34a8c990b3e166440d41458bb205140138f73016a41540bd8002903f1764058801d0166415418980028fa3122c3e843b3807e0eca40ec0150451206e28185170fa5205e13383249027099c19348078336079a101c2031e7d2016226812c8fff0fec260c18309811fc625384a510dd1a463488e588fcb1f747de8b0c8fbb154c2a68b088fb70d2c1a488da8fb31a242b944d3819a134a00cc0bf07b6006219ac5ab066a13ae275802a8faf16dc77385e28f7f0cc40e547b585ea0c4a237c50f08dd1ec606080688f531ea43d88817035620723d8c1a7035220c23d4c805102606b4403463989ba18f42a986388eff012c04a41e38a06078a32ec05d0efe0e141c48e408aef02cc2bb85668c8f40cc323865c811302f404447a780ba018423480b3016213023c6c153017a022a3c4c5a504711e0e6d18da7070236923bfc05d00b636441c08d968317062c03445f98bf210423bdc21f1dbd1de62a985048ee3154c17f86768edf352c1c78d388ec7096c7e447378a7e177a002c00502e10ee66f583b91afd1cc60c59066830f1c340c387848e57029c2c085330a860a5a1d1c07707451a7626e84ee87b3007400783d888af16bc2ef85410a761e9a179c5b70bc5037e0b580de840306b427b41a385e6115c23982010346148c29585290932124c34e84090f5e1f043f387e9085a0d2434fc4dd1e4a13bc356869e8d3b0074007836500c2017c02e87b50fe61fe43e2834906d638fc1628e848347115c24c82f30346115c100806100be0074007873105aa1de43b7840909261e0c3b8851f0a4a1dfc1b2877b06d6077c3af469785aa1c52179c7bf08ad068e22b84990e6e068c292851b0f9a03c422b820109261a5c17987af08121ed2179c45708e608043eb840905e51a5e22b820109260e3c3c441a38f9a03c40d186970d3a147c24f87b48d3b1f3407881a30d2e1a7424f87b08d3b1f3407881a30d2e1d8c3e68457092603c410081a30d2e0074007836500c2016c00d849f0f661ea43da836b0a5615fc38b81d10e5606a4735838f1b591a6e2168f248d2f115c239878f0f5e1f9c3f584930692147c179c7c10fd210b4792869d0885068e10084570f9a03c423987d90f1e1ebc3f3849306921f0421684430d361a5c15e82f309de068c1c4878c8fb310243b147d7893e1faa3e6c05d00b6048a3c6c0b30162018402f805b003a003c2618de71b7e37741b285290a36149427e85691b6237dc0f885030e3d1e2610080b30162018402d83810986379a3b1c49f0f1517fe2ff862906d91c1635e81d288af115c02f805d0ec639441628e9888af018402e870508ae1c6c3b184690e3211ec38a445784021d8c78b805d00c211a405985cb0a5615a43c484570f9a0e4c3cb87930aa61e6a3c4c78d070e1e22382c20100c2017c02e876308d21f643eb8e910e0a38aa3ecc05d00c211a402d81f91bce115c1c3878c8fa317343e847d780c2017c02d8387072636e23eac7d508ea12043c647d58f1e11dc3e047d180c20174218846c8d471fa40ef871a88af018402e805b1be6366422b8de684031a8c02f805d00b61d8c1008d99058a36fa100c6a304023c5a3e6c06100ba3b5c76784571ca91c1622b878c84031a8c3b1805d00c211a405980a70b9608043e6852b084e1c123e6c7190e2a1c7c1b58788840302cc053805f03f2080474b8ff71ced1d8e05980b10c0e130a351c4930f9a02cc058806100be016c26187d10a561a8c74b8dbf1d22160c73b82010ec51a8e3e680b10166130c3e885250a56140423987d50d7e160c24c86a28fab018402d8def1d9207e43b147d18a0202cc053806100be109c2b48e971d92140c76a47cd816602c424c8493098602cc053805f00ba00740078705084e147c29287930f661fc41b283491d160b14721470580be017438247bf89321cda3c4c06100be017472582c51d211e1e2a181c70c13182478247818a8217aa3b1c71906d61c523b0c36b0ebf0d24742473d80be1cf410081ff1cc11cf602f805b1b6607ec6d446a3803a003c1b2805b0e7a1a8c3d987f10e3e0d240fa81f91b891a8e02d86a30a060dac38c81f503f23722351c75f0e321c5c38e842d06923c941ca82c90d451d7e030805b03ea07e46e3473d80c2016c38a879303ea07e46e485031b8d1cde3c5849f0f1d1cd624f87a88e631c6c396c49f0e2d1c1674b82c51c991afe05980a70d7d1bee27f824e8ddf00540f246ed832a078e13181e284cb3bfc13246eb815615aa374c5b31dd11b9e0ad815f01ce3cba371c5d90bbd1b6e21983628db30d2436ac4df09dd1b4e0ad8159008e0262309c54d09be184c29b46d18a96138429b46c98a8a024c12646bd8a86177a344c3770d9d1a0603e80810a86071c12744bd80fa020413f81bd049102be3b184bd0d0e1a2435e86810d923c5c05787368d931bec24a84a70e59))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe44cf8b568cab175c4988f1f1742278c4b68b79035a170414f8285133e2d12142c4df085a0a1435586550cda11041594ba1933e2e3e5d08b5c931b0a1435586a492d325a45c78bca9263175c07d8931133e31aa498c931133e3102498c99f1261256e21584f492632634642849f0bb22b7c4ad893117fa170c0d68c7f18d927360d589cc990b267c6144c83893e2dc24c6c5d919063c7c233898d17fa11124c6c9e913d62e9c2a686f50bf626344d44c8393de0a9411a810d185131fe2a685e318fb3f6c3524c7b84e615ca63bc49f12b531d6081849904f122fe45f8c7189be14e2637c49f15a131b624f8b4c98d7127c5a34c69893e271a633c4e10b8e152c631c1df0a0d317e2a385de8cc319842ba4c5d854a189262dc26f04da233262cc3f31ad93156136857292030b444804c5385a223e2627c4ad130d311e13988a2986715345204c29893e2d42613c5bf15c50b6e16d88f897830ae43654b8f8a962f0207dc0fb185a2b7a597cb8f165d2e9e2a685c30bc52e3e24f84a116392cbe5ad84a5165d2e1e62386610b712cde1678a9495bf2e9c56f4b33859e29b2595cbe7138d2c7e00a802906c12b7e5a284a11631229e16b88a6956f2d742438ada94970b4447f49c9949629fa40dc81b136a27cc24089d09037272440d8b32939326ac24289c89497121c52f48d7859e0b4446b42f1815a0bc2496c05b00ba04aa41dcab7107624b45254ab7963e2b7c55b4b2182b219440934b1f966e2d6c23f8ace95bf11e42428ade95ff017402d8128956f2bfc23b8b8694972d0423d8ad8933f040c24c87d7986609e23cfc9ed0dc311f44ea467f89c2152c29c46778a9a170c78640fb81f60a94273c10d0469119e27389ee81f730b407d846689cf12b44ea44e3956e267a233c9e3088b12844de435d94960f3a179c5af0cfd09962a682f281f703ec78d84ba81f7119c273835704ca1b8433b857d0842128407d43359e362e0207dc35d06aa0d5c2d785d916522c9c3cf87a1158e03ec2a68409163e12b423d8ed51da6159422284e30b96313c19a467789ce0d5c61482648c9b13842ac864d0ced139e37082650afa30b42738c290a9a1f5c25685c10bc61bd42fd84a10ae2102456347d7984631342508b1e8dc309942be8c2d1852139c2a68b2109421f5c23e86e0964312b425086e19e362c7a273c4a1164d122e2a98f0c84cb0994233cc2d165509962ec857d171e2e442a6846706ae2c845768405091609945c9448b8ae21b3c37085f108fe3c6c5bc446785a6309c5c9426589f2103207dc35d06aa16bc2ec843108ce122c2f980fb04ca173401582ab0b55099627384e304c931461378572989f0ab42d54c4d8862122c11f4c478aa615c2622c2d3183d0bc60c182f0984f12646134c438a9215ca61ecc41187930b62d78c2c9883127c5a54c3d97f22d5a19ac5d900560aac19a4c3986d61de261bc4090b7e154c2568f0c9867166c7954c2f866609ea233c43108cd30b62a086e298570dcc36f4c2989422c92613c10304b9119e245846698472e4c2508b288b17162c1594c1f859e2aaa60dc047019e025260cc2cf1541305e5c98c138946222a608c22905e9303616b89a0972b278c251882c96572e542508b2a9813040c11c4c05952e12845394b2d9dda174a4e6c1ad114521de2d886598a7a1b8a27ac65906ee0acc43b84f4937f0d0c11c4619892e1862447c4a30e1921de1a180f1047121ce43988770942224a439c4a909462cba438c8710942128c4394871965a12a4447482f90e226fc254882e90e3128425188288ac30b4c4e643f58ab221c47b38676867f14ec6b6827b07d20fd42b0833e98032d14251887897fb14f4206457d8a7615f25f9c4a717e52c8e2528b2297f3127c5c74bf781e20aca5f9c49f11052fbe2528b2a97d715642df85e2916b0b6445a4be9893e2a5a5f3c4a513792efe5d58bbf17c7127c5c94bbf893e0b7454b4baf894a2ca25d5c49f13c52e9e252849f16412e8624f8b94973f00a41144b89894a21da5bfc4ad0bc52df62c08e6696f70a7c2e3828496d3077c1b58e74966b13842ac85049667121c4d24b1b851a1612587c41909b10a3e14780b690f712a44dc4843894a210a19fc029002e0cfa438c4e10ab214da19fc33f0666098429381cc90db21c4587886d094221ea587c4a309522c6a438c4a5093e129c438487f90fe12a458e4b0994e212a44224acb947a27441678a88947b0b4c51e465b8cb60aca55fc0d1012d229e16c88a686430bdc1904abb88f212145724ab785aa22ea55ac5cb0a2d294e0559054949b16f42e94a4ba0aa0fa41e848d385a6234a3c2c4ad16f5042e1ac810a8d871b0c1bb86d48e7f1cfc16782d30f09291e21b802a933b0b5c4ce4a418b860bfc2f24a3d85ae264a4cdc2d7133528ee16b89988afb17642be44678b9a119a51cc3ff09b128ce0f885069447120c2428b009443120c2428afa942f120c2428afc81d703ac0a04a1387ea159a507c6c1140f1b342b8498d881215c24c3c5bf0aa6178a4bbcb6d0aa62d9a4b8c54d0ab22c2a4b4c54d0ab22efa49ec54d0ab22da2498c4ad166924b623e8487159517e626785f887fb032c1fe4805900a04aa48dc54b16d514161b5850491fb15343eb47dd8fba2c3a46ac54d1e6d234e1678ab0917f0b3437a85e4916f0d6c0e48260911b) (ReplayFast.packedGroup 6 0x9943048049075a284640f85de81bf116406f4a0785f2296a4e6cf2f02b1139616c88c9093e233a13dc02904f6005c29d82ab09ca09840e686250b4617aa4d8c17d0bd52526067894884f714ec2d780931362177c13d89c9861a000a4d8c2ab0a76139413081c704c90aae2be851905550eb60dd88a707590d8617f83609337229c312498d9512127c55544b38966048a4bfc487142925966148b8e875b03e411a42ab855640f41d6467d81f200aa1d6c2ab075a0ccc1e08a530cf9229e15382a900550eb6155853b0b5e229c1d68584914f229c2ef49498dd616121d6c04b075912064a4897f0902259246bc18102550aae27e82aa914f3cb400142ab812630bc155436186022842187c4ad17010aae29d85af0556040c2ef8003061e0562155c53b0556092c0258093076616bc1b0802903ce00142ef42ab914e040c15548a78096024c1b08029045d1e2e52a8559149d151e2a38a23156d19de04983cc8cb3040411545618ac229b45448481155515864e48485090629922a3cb1716ee12045e644e386022812155c22b04cb04f446b84e2827b0b4c453410b844e11cc32c82ab18ba042c22284850ac1042e07d847309ae31742e8813d0956136c20c83ff0cb21a1c13284850cee20e4085426581f611cc26b813d0956136c32c86870832042c3cd879704ca1e2a20ac54d1e190aae11384150a8e0aac5d4454781f6089c239841509b6106432c82ab0a8d105607d847309ae04f420a495b8832136a21dc48515e10996132843b0de21ab436a495195762b5423f8b3c923b297c23f8a7a920339046c883891c7d19662ec80fb0b62177c26d84d7078604f411f84310cb1228632881588cb3105426b4227844e196478d8c9c90ef06b40d588a48fc3167478b465981f6125c11342858662088a113c227050a317447e444585a626c2113c227050a1f842cb82a510ee111432c82d317cd1116152856d088a247416f88a090ef089c3f082a510ed1f8611382850c4a24043f089250b6e323c16985e91161249616989ee888b24942db8c8f0ada0b4c222492585a6274a480c2270c4a21de14282d313d627bc46a841b102f0bdc40b4227844e0a9460c8284844f0a14113864d85ae2a72113c64d050a089c3128c0d05ba21da326c939050a18944cb89011545089e11382850c4a24945d0828505ba0a144e985b7191e22b42f886df0dba1b04772864d0a42272a492c6251516264c49b89018b6e256a47ec2d313d11f86169891e844f0a1431287e1044e0b744f547e1850a189411387e111fa0b7449288d5062e106a47ec2dd04de106c4f747e185ba27a2331cc8d1e09089e5518a9d153e153479b85f105ee1b7c64882268a0b10b4546441b8a9a198c2f842f185ae2a1a142c2850a0a1f84178434b8696106a3f0c5970cb21952178c2850a0a2d3c5d482f101f519de4e7867713a5141607d859d0d6d0b6e2a58504850b0a1416d82ab0ca90b6e14282ab175203ec5a782db08320bc22a3cb4f05e32ec45d6854d05e20ffc57986d9078f1ab450342f189b212ac5d38af30de21ab436c42db81f6136c24880fa8557123c07d4285850a19542ec840d0a8e0aac2f48f1f05b60bc45c2890c85e30bc448089d485e30bc42e0842d094a2f9c3f0895085b7314c4e342ab9e3e1764206854705b614ac0e7835f055612945f3895114e623c44e6826b16f90b6e53e89c70a560b6a178cbef16a10a161e38284827b04f4178428597522ec45a789751702170431289ed035a0a7c14243c781f60f1c09e88fc9263204c2b948fd8c56126c20ac4c5082a136a1e3c0fb0bb210340ad83c709cd1f8626f81ad13191ac605584c48cab2ebc5a744e78936136a20dc34915910aae1a58349158d042e20d8415016d03ee08586b109ce0a94155810b01f61e7a273c2ab021603ec3cf84e70ca91e7e16989e48cab042c07d8c6a866b127c54042ad85a6266a155c10b0caa03ec5cd410b82160aac19a82a513c50aae08582ab066a0a944f442ab8556042e169810a85570aac78d82ad0669111645685e9139d0aae08582d3066a0a9448f8335054a0aac085865508ce16f43cf89ef191e23f422242ad854a31a2155c10b066a0a9460c410b8caa0cd449885a9055a0aac61187e10fbe042c015835118110cd664b8334993b040c5904335866a19545c9498d853e263264cc5cf0b5613ae27484ea992f0b4c312833513c5275e4eb847f135532561a88238992700a40e848a1914217a44b14c9184321b046384c8f83522d1219ac3351e36323a43bc5f10dbe1ab436c89a8888b22c42f489ea866b0cd43128655191e0b4c3cf89e913de119c47e89eb10ee1112647c3350c4a0b4c634495b835a2d1219ac9310caa0cd449886550c4a25d45d48b81191e27b40d684ad0b82137c2d8829f12b62e9c611865917590cd6228833492b71bc4379895b0dad323e32a8bb0991b06d40e0802a99170b5c4664c8785ae232245ec2d31179303616e89ee94ef0b4c6064a0194020b3c56049c3938629da498c931190d322629e83d0990f19545a74c859772127c5b14c7f9ede18f260fcc1f13e5306616b82d3132d270e16789c2979730644f646c385ae2a12323c6c318e1094e0cc82530c8d2e8616e891c96f3086411d4b458ba63bb4352493197c6195632a89310d6303ec5c5466d8d621b2a32ac9310caa)) (q (ReplayFast.packedGroup 6 0x84040801100fa0bd437d80ae833b334c2c18cc482a716b42d98264808711cc07880430259035612281ce808710f4078804308e6049c2d685b10b662ae406a881b05a20b4c47f4043887a11cc078843f0766057c0ce84db1e6a32a421f847301e216bc2d685dd0b660ecc021853302be067426d8f350b06332c0a98c30833b16b42d885b3103603cc4348893090a217a0a9c15304a21ea2021c5b30b5e010c0e9819d039e17741d9806504990efe2c1853281a30efc06883e908492ebe7b784ee887b10f45d3847301e204b25d3c215064d2cce1698b3296fb0e441c98d3c90bf2b3c079885e887b10f455cc5ad0b6216cc565488983d6085a440c5ad0b66220225cc4b909ad105e25b841709a922064ef85ad0b622d040798880890316cc2d685b1103616bc24081ad16c622245dc45958b5e16c419b401f8b2e007a236c58f0b2a0174030846c803f0bd400f4ab598fa1872207c5c718c5092e133824a802b00542074a0f854e3c124fdc357047d05ae029805500b2364a066c16b02c6361a01fc03f019922ee024860c914b1b642428b2c902f0c0415182e48feb154c2df8f0c8c37059c064861a82a30fac110414b829632040a98c1c829705440a58c2081ab0354193475b922e22ec0d688a48c2f069c0d489f681ab017426d84d70c2e136c06a801108e11ce63fa8739035a1d6a401ce351b1a0e2c719436380460d8a034cff300d11fbe0a280da8fdb02a405a84248fd7125c096423380f201dc7004071832e08cc03847e981a60c9a32dc65b04011c0e01c808a87e30b14381419f833e0792037c3f1067201ba3f3c2d705a626423f1c8a7005603dc11a47d98a9a0f1c3524405880a0d1c344c5710d1213ba3eac10704551f462ce8f048f831b343788573102e18723c7c2bd102e1e3a3dec349090a1ebe59684f68f1f154c3ec863c8ec318e416082bc8ebf08ac0838b8e8ea30b2c37a42cd8582223215ec88d1fb618f2125c4df057a0b3412584f08e9f15342db832305ee187437a85fb12610b9e33282e68a6f283c29b473595720b3c4fd471b80ba016c3a8465d893e1152285c1df0a15175625186f889871c6c32e892d016602c4261845505a61d7425685d50eba11cc256866e8e371974169874e8cbb19743e38455125a126439a465d88aa1f3432e81a3093e1edc081888e8cbb24b422a84ad0cba126438d47518206048a37fc49f09461bfa38dc49f0f711c0e1618e7c8d471a8c22a46bf80c2017c02e8e3d1c4e140c71c46a38fc612b43de465d900612b43e345d580be017416182c11c551436255866e88b31b7c1a18b7c88ab11543f6805d00b60b4c3a881230202041c38144558baa2ebc32e81a30a1a1c6c030805f08b2115474784990a521ebc3c7806100be007400787e706ca1d7a32ec2c50bab143438d80b3014e018402e805b003a003c29585290baa1e3c2138e471b260e3c1c98e3f1c9212641b245d58a1a1c6c29580b3014e109c3c785230fd214a400e800f0cba0dac1b287d10f81143616c87ed03da018402f82d10ea2175c3c787c10a1a16742e586230fd21a8c3d7836b0faa1754747450d85b21fb42eb87c10a1a1e3c0f6806100be00740078f2b0a3e14943d783650fd21a8c3b087e6849731c40d28219049514363f587ef0a1a2ad43f3806100be017402d801d001e0b643f681a30bae3cac35f878f06ca1f043d7834912020b1422c8e84956b1fbc28d8ab48fdf1fac05985688fd71fac3f78ab585b21fb23f7c06100be1fbc55a85cb0b4e3c5c168875109321894381c7af094e1c0a3f7c1a30fde018402f805d0fd2154c5d38e2d1d2611645d7c5d70f812e9e0f686a28c7316fc31c4ba18126132a5c7cbf3180122de2a288b68bdb15042f6472f8bb21cba0ebcd5703ae2e1678380028e6303043984b818a861b8a5bec6ad09ed2dde0de8f04962f069427b4af1892e09e2564c1bd03f92b1e24b84d69443288456a848716ad19be33785f0958302d42b340078a4e001a55dc07d01060f3a066c0cd01312ade16b8c0494e729cc2528a7c8f4312943d04a3b988a28ea555c157025a048c248865094ab045c0954a53886a3cba527c1030d050c3e1878b92940f281c56045f9886e0d02121c10d045608d42d485f8800f001c12182649453087c11d491d923a11e42428a60944740140a1435586aa10cc11c42f580fe020417a4a198202057a17dc2fb05cd25fe2ef903102b5090e121853b0b5e177c0ad815f18920c8a305c17b1e5d17be40f815b02be01fc39780e71892013c0018333005509ee13d8a19090a28a213dc48312fd090e12180078a7616bc00385de848714ec2d786e304f616bc29d860b0bbe167c12185ed067e09ec2d7853b0bbe000c2cf8261009617b4527424384f616bc29d85df07660c8c2f782428bf313f411c4243848604ec03c80490ada044c2bf8327039a0264014819b0e5e0ebc09b800501b6015c12d8f6920aa00040b1817300620f4c2fc460b8a76288c28c827b0b5e177c2cf82610c160ecc19381e90009288e13d85af0a76177c0248a23067e000c527c5ef0afe0262511c27b0b5e14ec2ef80490766024c0e6802903360c8c1938f63000a02d482a42258a6a0892397c029004a3cbc39780b50d6341540014609821a08e41d6c5a9046909ee2be827a855702a4358427b84f60aac03e853b0b5e) (ReplayFast.packedGroup 6 0xf947d946d18da2245c16a8ab08da30b6416b88d08cff19fc16a82d910a919fe40a82d71011120e23c84831205180e0ff87b0876f1ab436086d5076e1b422dcc4a10952220a20fc41f0b0903360668d9d02ca3612175c1bd045503be4b48bc2818705ec17580ee80a7030c029825907ca3d3a09cc1390c0620fa2aec5b90aba19fa42dc4a9094a216a43fc87f094e2e221fec3db07f912fe1158235037a0ecc21780a9143212fa508c0d7084d1dfe5258a108bdb0f343bf83ca8b4b27ec2d285ec97030bfc50f436380220d8a387c3910706360a0a6c14d0e1d044601380170221236616c88d8827304e4301c2f90c05212e0cb81951ce100be05d802e81eb03d4253849f1095270e105886f049120c63f389c2905720ac4184b7f85a627d2076c0ed0ddd2dce18085e6861f0c3c5d845ef8b822dfa25cc5d90bdd042e276810a844f13b4113445387ae114a104c0d3041108ce24884b880eb01d4119417982f23d62576cb851a552b7656e8af5095a2bb24d0c1f70f7e0f32422cc1917950e1e4d0884507160e1c1c18dd8934326845b98391071a378a5b9cebd072637524d0c9a11d7d17ce24a84d48aab041c2f9426984d215542b94b5b957e03ea284c5c906d613740ef850896830a2c1934b2d8aa610a2285c5c906d6142a58bc49504f1190632083228b1b125c2c64abf8a8a1b8a55cc5cb1e2d29de24b84da93432684763442586be10941b24a4b94962f5c2ac8bda949715342a98bd4940329dc5004a1197b22f7c2a58bdc8fff13744c387510ef10f1e2a683c70da91a262a986888fc301e47f14447809e111a32bc553111a1d44283458b82f60c4227cc4f90a5d15de3f08f048aaf00fc09141d989ba1bc437986ad06f60762278c1ad0d5a195c2c584f088db11b42ab456796e6127c5e4446d83063fac0c183fb0ace11b426245678aee2842236c49108d9155e0c1815b0ffe0fec262807f0ace155c83f49d182ca026a47ac3f313a10cb61f0832c8fb737641da8dd688b71f6c22d88f4831705940c5445b88b61f6c1a288e48fb71f6c22d45ff8a9a31c21efc2f9060229ba1bfc3df06fd01b603683d70bfd291e10f867e81d303a45234a49820e09e42d48433086a323413e45398a7219ac1724a3b808e2afa518ca3b183d282e53682cf136908b6014822c940f101c2b8435986b208e24f9c54504a1274619990548d7b16bc35e49a1908a0e3c6f2468989ba1a22218c43113f517ce24685f2931b0d0c1cc8ba0902f087c40b493f86862c5a499c27f064d22864508122924f1674312488f911e1152449c02b1dc63252440c54501f519de5f18b4e8783151433b439d878230ba0abc17b02ad0cb6196839c90d311f42418a7a80db0e2403643e381ae3ff206fc3e301bd0dbe1f2850306dd089612f822488a70e0422941a1834208ba42fc0b50152109a42bc51303cd1bbe0bf811887fb15bc1fe4257830613120b3c16704ae0d3a036c0c500d9082610486ef014521164228ddb07123b0a422c381070a37b2418cab305f22922415c2ff0602282a414c829124e0c0449f482985fe0be4499436186c2281a3d6ccd319960eec6124611a0ce17d4376404b809616bc2d886108f530a1c14181528b2b0114051413f80961652077c0ef027d1e8651882f915151e262e08c268df70434341461382021a0a2fec54106ae2aea25ec0cb00e108763d087ac82670ac425e80ae826304c4099821c8aa309fc0574447888e0d92267c6850c350ac6040807f0bf909160de865882d314fc206414b86ae1e242f6411f90a6215c446884e81eb29fc251884481e72cb436a40eb87a20f341a183990c25035642484a3152d025e0678096808716bc5c0401f803e0b4c021406980d20642021c5ad0296010c1938a9520fe1ea2021c14b003e0ac42d685b100862d0454482450b6216b483f8b5b0bd22b645b984090422334a021c0d50422007c158804319ae035407980f5029603c40758159023e2202075c11f0ca203aa08fcc9b03da03ac08f846117da33640b4809a81d7048c6328209058a32fa06ac01f01e60ac402180f10b5a1544168907f0b5a205448a815f01aa326c66b8cd3099e33641d980ea81ab16bc2d980d48aa30b44482414b859e007e2d685b3003e277c2d985ad20fe27cc2d885ad0b66127c4e8401f803e0c9c2d982d7132d007e16b801f042a052a231c829094a20aa0a5c5b305b222c200fc01f09b2010c07885ad0b6204b4091849d08c6052c17b86fb0b7a0b6426c85b30ba61b942fd85510f6a17a4122849f11651ed62d785930b1e16b4299852d0416145a2a8c2670a9215ec79b857313fd052e2d983231831007e02180f110be007c09680eb88c2048a00fc5ad0b66007c191821504c9007e25585b305ee007c33789a0803f060c069805b095616cc3da811f003e108c26d845f07e60c4c6b78d5b029615440758d0f01f614d413f88308f6b03c40938491030612ac189814b0f6a05040af80fb04fe0eca3dac0d3002611c20a5c2f701e2165c2d981590f6a21a40a5866f106921a61208f4890bf010c2d9899506460bdc2d984ab0cde27823d4c5b113190e7e81a839e8df716cc4cb41d98c7a141c0d281d9042d10fe28b852c887b1a84057442580960f321f4c57b0a6509162d685b10b66091452589d0848b0b4c2d885b303a70b6445640218b2e))) (q (q (ReplayFast.packedGroup 6 0x162426b417982b205e409343f185ae0fc452f46998a661a6435146b185ae2472351c85d094e2b3234cc659020205640bc8213024504960af8159076605e409243df8d320f7c501469985f22e0234bc4a310c1110e0288442816f0a2c05b4459820e1164007467d8d560aec63843b1876221021dcc4a315f90ec62518a6485030a0405b42dd85ba282a02ec05d07720ec41dd8d7c8cc7043417e825d04f2014436d42dd85ba0b4c4c7465d94ba1284532464180a212c2311c09902bd186610988a08bab05ec0ac459190b62b0a007c00f142d16260078640851f003c14744ff801e2922074c00f01d113ae00784ea89e3003c64c43e3801e0f8a277c00f1125130e007899a8927003c3f14465801e1192246c00f114d117e0078c8c88af003c30c4455801e117a0bac00f02e9111e0078f128377003c0dd40b7801e02da015c00f0055110e0078ee285bb0b743c64429957e042a213c4a7094a2162208c1a50d490fc624f8a6487b30a8c26f821f0a710d3625388668697127c57b430b8202192216dc5ad1dd107460e886a484971514049824e83b317ec125857283a3104435a41a395b20d2c582419181ee06360078662830f0b4c4d4412986a208fa030c00f021219f202fc05f14da0b4c080898e80bf017c080878c80bf0abc16e8a0a80bb1f6c6bc405b870a3a1a007c00f0bae076435181a2803b138416d401b86560d32007c00f00ba016c00e84550036017c09181030e59017e00e830b001e006c02f818d07e1017e00e830b001e017402d81d1093a04a200dc01d0616006c108805f00c208ac261406188aa063437f405f803a0c2c02f84c2803b061c00e805f0f56129c380401d8fbe0c2c496847300c2006c0c887cd01e2061c00e842680c317c42e985bb0f910076252801d051a207c36f86e50d5a1a642fd83d90886162421684ef0f3a1f0c03080b887b31b942fd86df094a007413f83d906921d14278872887b300741468267103e01842ef87cf0a3a150422b87a30ae6152c3d2406184ce01842d787b518861fca0c8c00f0fbe0c2c3e680f1125a11cc0c3801b0e321c5c39587150b7610b42e986df0d320fc4221805f1e1e0d0c1a4819104c21c72185c3d906161974213830b08aa017c37f442790721d320e8c71b08aa130c2ea801d0456070c311418d820e130a00dc3270039003e0f6881f001e006c213818d09fe177c27d81d10a65109e0f6881f084e1cac2f5442785b20b443ac43d9892224b2185c48d0f4d0bf608688cb0b21074640f800f0036064435881d0839b0c4c1914191801e006c0c881cc84e714f42f54191903e003c00d84ff0e09063638381f90e79027e0c8809f031908ee10f864683b3126c4964187892e24b2059c6ab0c7902c62a58c50814f024c4f9401d8eea0b5c00e405f80ba016c0808122803b1dd40ec892d04e602cc05880a7003a003c3cc82d50e4a0bf4185876705f2124c3f583850712017c11d836b0f8e1234248836507b211542938659030e109c72f423b80ba016c00e87fb0a3a111c091405f80be017411d8e3685fb0a9478c862505f90fc637c84a70e2d0bf638684a70f6d09ce0ec873e843310b42e284dd06922eba0ecc77501620c440ec851f0a56086417f88548433124c34b82d50e3e0dac2eb871883b321c43ba805b0432170c17e87970f220fc452086f50bf615cc13382730e2a148c0ec879287e315343ca42fd81620c443ba821905fe124c2e182fd05aa1fac29183890e460fc42a484288927018402f805d107d0fc602f805d0e42153436342fd81620c443ba821905fe1fac43880b300c2017c2b482fd0ff21afc16283f107160dac73f84930f890bf6297877505fe0b3c02f805d00b60bf43a986c5042e06f4399826f111e38c2362c52f0422196438487d5094e1eca17ec05f0d89086643880b106221dd4059805f003a003c3cd88010fee0b5416787270eba148c2b487fd043208440fe87690faa0be41b287b90d7e0d2411dc2c51cf50866167875d05aa1c9c030805f00ba016c10b81a5037a18f439d86b50d5a09bc17e86cd047615d410c84090ac611543b4849b05f2200c447c2c51ce521c605883110eea02cc29485250a3621c42b4885505fe017c16a871f0d8b154c36286be90e30b54391485585aa1c9a41fc3f11c711fae02f805d00b636d41628d8e8e0f016c39e81f103ea36aa358c53f0bd51a862a585708c47116402d8aff0fd6123426144598c4608ac46886a10b520aa40d28473092e126422c8c8d0e36115444785bd0ba61ac436f86ad137e13da358c4a30e0d116617586230b52325442a88d10932125c43985bd0456070417586230b52325442a801d11a2125c23981a50d421ac443885d308b220fa50bca170d42188c15485a90d62041c115823900a200ac1aa84b0945301940914a178c46167479581070456071c17589038afe14ca350c6230b3a3cac78c8133015e1a04350853291a3041c31188cb8b5209e2441c207087d21560838f1b0aaf05640af86510aad1ac615386228c1f0b4c4d9446788ce278a2a7c2c70d61104617e8a2887cf2f2450b8b5887c30b1c001420587b60f9c1f08ed083cb2e3424f8b48811b0234208419b833608140f2432d8a9e0cb2046c60f011920fe771823890130cac40440df80ee037a40ac815152a0b64465481585ae0b54482480980b2) (ReplayFast.packedGroup 6 0x190430440b192ce02c45b54459926e2a1c5418a4714090ff620486a087cf281410f893687b325843bd8a2c86b3286c49480b1143909c62d4835884df125c35f4191854a064202fc5d100bd096637d873e84971ca422c423d883232220b3c0330c0504c62198c9480ef01dc098415784b20ff2034c0c100d101b61c4806c8283031c0b341338c3e1cd200ec5c5003901c6038813316ee168c374413380e224cc03881bd0faa09143ae407f845e092a038c51d0a4201c403f813308b219ec0128029004e055c0a083230b7a0c4c0c184d708e6174c36f86670f1a129c07481010ba9055e03f845900e21db432c81a50202055c2e8805f047a17441f341878cb224fc304407f80e201fa0abc0fb0ed903a641e88991042205c44e407f85ae2a7a038c5d100be03a403881330cf60094014802700fe05061528c5d0e020504608407f80e2116413885bd00fe174c37285fb090e174424e8b8f02022c8203fc74f12a101c6396827103da0f64038826f00fe16f40c386c306921ef40d2865905ae11e203fc30d020e055c24b807f00fa1bec3b286930d221c2a137c5bd0ba61b74772826e87b311fc358879884e316f423483d908b2117c2e986df0dca1ab42fd8271090f0c9c1918267062615d40c18a3884e309c45c7827b08221962234c2a51e3207f431281a508be174c36f86ad0f261a945b284a71129117e23f848516850f661ec871f08d2117c186810702ae125c03f807d0df61c443b586930d2111a63cd845e87b311fc24287990f96055c5a1427b99062f1a138cb65093e2eea137c2d715522a4c5b98a0c81d3174402f827b01d211a424383d90a8d01c62f886df0d8216dc46a854d083620ac4148c7104e22d14137821f00e10f662f886df0d52061c1ec864c8a8f11a435480e908be1c7a243c4690d5203a42428547090d11a624880e9026611a22a3c6c30b6e15342a382d7140a24dc27186988a8f0b5c38d44878d52124407487bb05ae2a2c234c67b06460094189837508d1061e2f886dd1dca16dc16b818688bf16f42e986df07b20b5c55e43d98cce1ab436c879684f7174402f80e90aaa09ec22f8b8e84f717442a38485090e09ec510854d06022d4c1ec895c875b041c1d68af08d631ac416b877302ad1e6e16b80d5180a1bec03083510c111e6616b8edc81d30ac4074445f820219640d2823d8f2a057c38a80850b7a08f461585d281fb03f422f822a86b30a9c07e835909191e5e16b87448f2b1c543ca8bf9043e11123cac795043e289a3cacc4116ad1e4e5b884a711351e462a687c089ff1e4453d447989fe1b5407986ab0cca1d1423c8791894e211a27fc851094e2a120c3c82b030d009624680248927182c191418d89fe23ec25088ee804b124c012818c8d53041c354478d96da2dd44b18817145d1e160c18312832306442fb4775864605fe402817f025519ee0e0867a8e8b1d14545446388c6129c43d476d8eda21f42518b588edb127c25388908ed31e145c5419984c6066429a87e08ecf2c8c5a3433585ae0cd4552475d85ae1d4a30fc2d313390be60c183228187030c0bd861f046904263d084a514f20be45124061821207040da80608eb32efc56541099e0a08ac084848c88d3060c0bf846880c3123403082348ea72c2425388428e9b0b5c46c47458e8a24da396c2a50e5a07f23a2ca05102e2a12380c2290612158a241c701094e120a39fc10d06aa0bf413c843503751cf625489a28e77128c435473785561362399c1c30cb1155e78d81030aad1cb6784858a8e571f9c25488248e53070c0074727892e256a392cac106251c8e253867e8b17158c2c58f0a8e4311fc2428b388e3f0b5c559471d894e2132277c5b30c4a040432c85a309dd1c6e540848514cd1c665b0849f176d1c5e4cc84a1132100fe01f815e8e2b31dc4b6470d809201340af41b7886a06da0e2c49f15ad06de0e281b700551c262528b268e0f04b479a84da8e0b0c8c26b817509b51c0647784a9101d120e252880c821f120c08743e7890e0f9a362c869151e11e453f46a3893e237232ec4a710c5183e25188628b23049c09580411de113fe24f84a511e511f60028a22821f23dc23e88fa81fb043c07e44f195c211e45684445893e28da21bc4a910f103f607e802a869b129c4424187955e187455940f785ae0b6446240e98bee0a9478281b5038216cc2ec80e901ee13c202fc34d0c1e0d340c3805f0e9e1112213c2d310350d3602f8051084e116462e834d15ad109e028818700be116462e874f10ca129c56a43b1886e13c216ec4270b21061e362805f030e21ac22c83b0830f3174028405f85ba017c02882d710823c640c3405f80a20b7402f85f680a3014457944ef85521bfa1f8c9ab0946209a1d8c4a715b5014602883b105a626a422c86a2876301441d882dd00a20b5c16c876d118a055c4208187894e297a0abc49709fd01460c3805105a60b642f488a90afe0c8c080862504560c4c0ab82a71e4101460c382dd00be19642d986250b460aa415386ff07e2293c304805109de0b5c32e43f180be0b7432c85b30c4a168c15483f10dff057c39b844f117600fc37cc4b309b11b6e08081268d8f024c0ad4187830e2bca34cc21f117d061e34c818687630b5c1d846998d32116416b8a628d332bcc34c81868d8b0b4c4db41d98a9a076235fc6870b13)) (q (ReplayFast.packedGroup 6 0xa1c03a804d01be3f440d9812b093a08f416e407580e2080c2c0807503ee00142f540bd9d120e3c74a407580e20a1c02680df056a080c7e885830af616040d98387093a0c8c08e80bd00e9037e27e817c817b05142f5407580b6131c0b582871e120c547858075087a096c06684ff03b61e0c05e83d3088e060c10280de84b7016c16284be840b145410240bd817a0ada0edc25b04c6370a0d9c07103663c142d181c3064d030e0618dbc83670c9c03881b3046a168c0e1c5810bd506ce038852503661044026817d064e16042c18fd107a221b20d9c57f00e10196193806501a608ac020847080b7016c2aa417d99260d92082c6ef1451030e74483851d1d01c603880c3045604143f48ba70145030e3458071818601c40be8f050b4607f40d983230f02070c5a083131fca060c32241c382fa3c1406180710b461e0416c8482836717442c6417d84fa06cc0e180c30ba205f419381db09b505f60d980c30ba209f441d817d09f617aa13ec1b3038e030c2e8849d064e070c14b80d70e6d06ce03880c2831f10ec13e40718ba214b4038853281db0fac50840c38aba158c27884e109da147419381ed0cf63c14153828b042a082c13f8229012a0c5415782e1053618141b886310cbe0a2478281fd0366131c19180c301da063c272802f006638241628dfc836720ec24e877f0aca39b46fa884b006606ca270c3270ac613c42ae827f0cf60a2c04a820b042a14b40f68315055e0b8414d860506e218c478285a70b3a07f42c684c70646030c0768725031e145c272802f066e13822c6c49d0ee9158e7a6855c8ac31fa4051455d8aba13c42998f050b461e0443f455d864e13c40ed8fd10a6613ec27e83d110fd076e29981c703b5138601984e08aab15546dd4247848e17aa2aacdb7070236e22a3c23501da048a282c5150005037e6c08d9b1b3e37c46f48df7017e037a02dc05b071e0e24742405b80b63a3227fcd791afe0e046bd44378fca10da278c411171d1396170829b0c0a1ec40178dfb058a381225fc901071e0e14723418f819a123425f80bd031d138601a8e0a897f35d41628d76891b361c1628da0890f0fb426b435182e6051c1c0816c84e30d4413844798b4e0d0221bc971162910d6253888a88230c9c24d857700ca1dd21b3cb67057a2dc2125c24b0fa90d663ee8b10803b0d9c1ac854d18a224bc00e892a881f1c245a64367943e28d4528801d14b10d5621b8b18869b20b425489bc866b20b425389c6862f20d425389d284870d345a341d9862e15ca092cf1b0485035616b80d481eb0c0444640d5953a0b5c06a407d810201f412740d581aa174460c855503b2049421a80f505b211e439180d5183215540ec8125086a03d416c847900e2129c4298819106e213c420821f090a157207ac12501aa0d5460c855506ce03d2092c33518320354080873318ba103c2488124881f306419a873301aa1554272433583b203541aa8c190aaa16f419a8411086a0d9c16c84790e3a0d9c2074479919201c43a2866b08b110d60ec872d1831104619a80d5086a306219acc1901aa040419a849118ba05e219acc190cb206942de80d50aaa17442b08b45066907661aa8c1903b20ba634082e883b303541aa8c19061615142aa847906ce076438e8c1901aa0d542aa854508f20d9c20881d885e3129c42441d98b7a2a1c0ec8a8b0dea187416c82f109c511e606a835518320c2c21ac55501e910462de840f914a017a174c1c705d107660ec8a8087cf174400343678922256a1aac2d706a90d6e2708559081d0d5e16c88c686ab29cc55b80d51e361aa41f342f19592232206ac2d701a90ba62a08f050b4e0aa4153826106a60d6c01542cb98d62e2a13ecb3f08fe2b5a0ddc4a512a5057e1d984b504a1052e39084f081ab17440a580d505e230640dd82d906ae16f40a580d505e2057c60c81bb038607f448e80710ba61b9413e82cb09fe0ba42538367108109f634082eb16ee1e1c082848d06a61d4a052c0a5053106ee24b810704f20d542d484350eee06ec13e43e785a61caa1b3c853003a213a0afc15f05e2149c0a585d105b20d5e33f84a71191057e0af835684bb125c383825c86af0bc42e8852704c90bc60a582f106ae21342538a8086af16f460c82f106ae0d9c36f891d0ba50d9e26f86ad0dae1a9414e836683b32a1c0ec8a8a86af141453e42f19832057e1d680d581aa052e2de814b183216cc08082350cb217dc0af81590b52168c14e82a90dfe19442c68127024611cc1d984bf00e21ccc02f82e90a0a293445286df0c862ab2174c3e705e2157454142c986022352121c103092e2c820a5c5bd0ba2052c36282d905d2174c36f86ad04860b2424f8acb0e662322174c5d114fe2a3c51888cf085a040411a822b00e21ccc14e81a5154e2a942708c7e8593174424f8acb15021044115424382020b4c24f899282973b7408185d105b2052c51888cf0c12090c11a8f1905d605641a18aa5053a282449d812f0daa087c17486aa82970b4c2de81030ba2174c36f86e5059211e41aa824304ca1d0438b8357029606dc60444798d5a040c23c81310a8e0d0c36a877d090d151e3048c18890f0ab4138c271046911e61698a6308f20d0c304899688f3174436a8a91055a1b4453a80711db22ab222fc24308bd11a60fe8563034a2de222fc55f021a) (ReplayFast.packedGroup 6 0x2c4026830d041214a403680718e32045c24f8a2b16ca2d7c325895e80db007400a802900fe1824084822d009a0c3403687951d3501b6036801d01d202c400a8609021200a403f822d009a0c34038864f01a20d240da40d1861a025c3ca8e9e80e30134186810900da0da457680e9002a0074014807f01620824304822d0b66173419d8071023a02bc06882b50882385a068c659003902be0988ad680e308242948609005201fc02683490cb2069403886a50551025e04b893d12ed01b600e806d047a1892038c6ad0d9a1aac3328349015e1e3415483fd032101b600e80e901620424194804d061a07b406880fd08a20534038811d1ba63abc754806d1d6903f6074804d061a007425d81b501fa01c2098c2171281042600e8029002a01fc058804d01aa0d842948131068606cc0844131809a007400a80d506c20f7c294882b005201fc058860904b60d24084407f837a01fa084c25b03b6037e24f81c28163005428e801d009a03a406a830d0a4601441b080b102620cc41ba8ba10c1220ec24e822d190a091c753834916dd02c6026801d01d2005406a852306c21474028830d0b6602c40d98333000617ac77483c3045a159c06f883b093a091c75984091789037e00b80270046037c10386588163148c2748609021217e405841098a46005c013802301a202c4038820d01bd005600e8015066204220c8c2a907b22a0a00ac04d061a07c400180e9003a16cc00a82090a5206441af810d05d6317a11ec5a908f10826399852c802b148c27480150a3a0d7c10482070abd0826493851683e30ccc0c8c1090039053600e80fd8426196200ac6090a3a00544418658802b16742e78f05093a0052074c04d061a00740748131000603f4309806106621824139804d01aa0c342b283750a460d8405840fd803a03f409cc61300c103f600e80e90662182407e852b009a03541b083f9061a02c41ba856a81fb03a407e83f90a46175c11040fd803a040400b824501d205641988609027203f4311413986ea127432886da8263020c19c806081d3013418681310006007407485eb02720f2450c4139803a189408085a90b4e1a0c1a080608263284c295801d0106018402680d50666047e304867681d303a4294811f003a19ec31281010b52169c63a835f06821a0c26140fd815615a2074c04d023e03f418680030b663c4200ac421002a03a207ec01d0cb2084c08087330a5a03f41af8f1b1e3a194409140fd809a03f208fc01d0106018419981098c122b7a07ec42100a20c34288821300e20b0402d40e980a2084c1c3409796ea246c5b8401d803a01960fe82b1032200a456482a5009a08a42c5401d809a00740de87d500ca14a4174823c80cb00740de80650ebe126c2bb4065803a2ddc2d186e9003a2ddc15381bd00ca0a0c29f82510a42134c4444065803a06f43ea804d061a0d7c028810901aa00942968b77054e16742d185a905d606f433d85b3055e140403280971cd101960748064812f08c40f68097045e383474d8039032e06c431a82891ef618043b1802f1cf608246e540e989a628ec0f880708163127441d84bb061e3ada012c131029a2d8a00ec01d0a56007407e804d061a19ec2d980b10d4e113c20c853d004a000c06a83a50a2a0d847a480d8816303f41d6804d0479007607e83ad009a035400e852904f1007607e83ad009a09f414d848f093615dc78b81a50b6a090c09c80b1094e0adc35286ab0d5a3b9433282b90d9a047c0748ab5003a1dec41142b79136226415e889681630aa435286ab0d5a199415d86cd0f1a116455a80b085530d9c5b641398272129c12d429b809a0a5e06a827884fb148c02680d501fa0eb413cc435169d09c61788a7c84b71e8417f84e281fb03f45c741b595ba047475d414d868a0d245984131868e0d2458e40fd809a0c3408387d5046a06d42ce82a904923cac1b0814d01fa04c44394249809a0352123ceb11d3a14d475c41098ea60bfc084423d81aa21fa11dc0a9053108ae6e883851d5908162a98bbc834316fc596406583420922026c0650099080e57d8afd1602170c55a40af84060d245ab8b5516ba171c55a404d815e18940268204842f2b6c56a86af1429045e5218bb512f21abc5dd404d856a0a9415480af009a048c08b89cc840b19640574203976e0d245ac41db85961e544b28c3d0a9a191a0e1cbb701de29144be823b178502be0e185a31e0a01340ed848f015e06f40e3890283870c9c0e18247015f0c9c05781db009a124438241c383b6013419184910256045c0e141f98bb614120f8c513042d076e1258b8e82fb05f40ff81f91cc905f66d781f11b75037e2e784eb0a2d01d606f807480db00d403640db82c6059406d8f5701c101c6038817d070a0e3c75540719d4a372c1c48ea2809b01343468070809b040402641c383fa0c4a0d9c6fb021a09c200ac35f06c6005408682fd088609e2068c85f004e0344797815a80e30134080807082fb37341c08dce809b092c02640af856202ba08ec43706b104166dc83831b6d037e06f8dbb07223a1a06fc393071a36da05ec04f06c901c62a38322809b01c4026868b045601042f48560809b01c42f4804c80eb02f46de404d864e013478285a3038601c2026c327009a08d4154810506450136038804d023a160c0d984db0b0220ec4d8404d80e2)))) (q (q (q (ReplayFast.packedGroup 6 0x7141698b12838b0a9457e82a910ce267c0e242a987720a961548b03162a0a94535804d13660a7c2e1849b0bae1adc55c80510b362c2c2978933128e06b4319863d085a1ad456b830717ee2c5a154c2a514d601344d982d10a5223a2152c29d059e26ca14ec015009a23a416a8a6a80a3014414e89a684e709fc0df827280a3014457082d111be0b4c2948ae880a30aa42768051059e298457582d111be0a94571852b15ce1e3c0d6893312850aa657582a515c6176416888df05a60b3c5748a610a562b9c3c781ad12862b941528ae315d61e243c883b705b62b12153c81706021342152c29d134e0a9446f82d30a462ba2152c29d05a2269a14ec01511be013416a8a6084d725cc135890e839323ac16889b4805707240dc802a80f301e412f8808853703cc06a427d861e03cc13e428981f619c2142c29f05650a0e287867484fb1da45ce427b91ca23a446288e711da0bfc15e40a18142145a0aec3fb02b909de23586c884e7029c08e41b7895a06da12cc5bf0cad04a624b812884af034c2ca4217891210c2037c06f02a20a141e541b78b822fac3a88b34825304a42d281b713f5081e2a0897e83572b7c0c88965187a151404981ab042e03aa0fdc3c7131a14da0fac5bf0aa6081c367857303f607d2123c49f14bd043e2a5810e847306b408742278b8a1b6431b8b3482431aac3568ee50d9a04820ffc66d18a107c64a581ad136d076625687fe837707dc4d083ce8243154c0ec888c821b04340dd895c815b02b409041e785be06420edcbe914f9074e2a689e8839b0ecc051804507a1061e0ff802e82f70d0c3d741598b46165c774414d934612944d240f3809a023e04783270afe09fc0f38186811f003c079808f0d7e11cc191855703e22d04369817b044e0732079c00f011e155c0a6408f801e023c137808f001e040c78d81590ca2049c23985bd01f603cc1a182390baa0c8a079c0f311f9023e007814d06461afc17b847303a6023c587850d03b5074e007810b029a003c35f8473064e099c19181cd030613641ff81d305a627aa0e9c6611499064663489e2829b05342f48190829b0c9c133825705a630f44b2841b029906460c8849f03a508e611c81588037006c13b86530cf108e65298238847b2b041f18a13078108362cc833c811f2c3c20c853d0d0e0a3458d832508aa023c236407180e208fa007c20d001e08ae2e8874d002a2802106c04d05a627bc007c5d1041a003c60c820d809a0b4c5ca804d047a11cc106822b0b6e0b4c4f48ac714ee256c25583ff082a1d5c2c4423d809a0b4c1158315041a27a411e82470e4e061a123c31505a627a411e825913d508f6164823c8457091c02682d305b216dc11581d284b3083429e828d08322c6c2a483211e6d095e2e88426848f0054122c2d3066907d60fa8638847b17c437285fb0dbe1b042db8b450a9a106c2ff857103f612f20f3c2d303cd074e16981d2845727a445288a884272c6c298420d841a084c00a822b05ae0d5a106c5d1042608ac00a820c84570134109c2d304261f9c41782130b7a1d2c09881a508ae26e43de89a284270b5c2548212842f0ffc3ec421385a61bf4412846308ae16e2106c4a90cfd082616982d71329081e26e837706f628cc31e420589ba30e20f8c2d303e1080e16988b483e3074c25282d91155079e4f4874f03b70b6445e4129886604a20e1c2590cc5070610389c2837b02042328f6a8367154c35d401d87da00720d1c48709b50486563902d14ed00fe090803e817f3c6c05f411d823a06cc16981a301a906d613f82c68347068c4f441b387ce04c20d1c9eb0e9e27ba0c3c2d9030d064616c82d31165061e16988b882f3135c12b831e829b273c24f89f082630474098413989562b1a098c2d3069904be5d3812c823f0b4c05fc6e113ad023605f808c805f0e7c017401984c6006208ec659009a1744007c00f002a19fc2538116801f005400780d4822f0b64643410f8cfa1a92086c4a1093e2532084c01508bd03f647c849f120d03e600a81e7100e283a077c1c71e0903a640884a711f1037e0878915120a11d447f4025804a068a068c4a91115008e3f8835480230044011407f812a033c03f402380460d9455d40b189ba141a057cc6d172101fe375841e80e30d0c34e406d81ae0a62030c06d00c208aa036cea31b960e2c753406591ae2012030c3910706373200ec7ed0989005600e801509de01940308015003a040424d817880c30184104801c80c3018400e81010c321962030c01d0b6601b42ec82b1054a07f42fb8061038203e41d8406d802a0074080849102f1005600e8c5d003a04e400a804d003a14ac06a806d00e206cc33b4071802a007402680d50a56047a036c01d002a013407480d500da149c29580510a420c342d9807106660cc41af8003021a157c209823502b2084c14e812f00fe02bc5e98bcf0ab22f42057c0af030e0b9c35540af8f16296a03fceaf1d6a0e246e9407181aa1824597406d809a14ac06a8360802b005400e802901d201fc116804d061a042403681b306a601c40748015003a00a403f806d06a602c419881b306860424116804d061a025c7578659034a084c27b8dd30d5a1b340688203093e02ba068c0df01a1025e04b849f01de25a4102827a81bf0e242b880de80db00743048109002a00a4074807f045a) (ReplayFast.packedGroup 6 0x1de2a185af0126010c32486c701ce2afc7748eeb02b20834103860b0b3e12e439780b503f2017411781bf04ed01c629280068087192436380e70086124a02fc5c3054d01762d782610bb616aa02dc209166e277a01ec27f0646060c01e86bf00b900f619181830d0e00f410a820b00b6020c02f8e5b058a387a02fc2150646060c04180710162016c105805f071238841628e5c80bf085419181830106016c105848c80b7085402d86870079016e191818304fe1a1c05b805b00ee12dc02ec0fb0625016e19181830d0e02dc1e9828b08aa01c4058805f029207b418a81230136016c4e88033058a0174108820b1cc5017610883890416399202dc31500be01c414580b106461a1c22a8183016e0f4c091809b00b60b141058dba80b70c5402f8071051602c4191868708aa060c05b83d30246026c02d82c5041608446d4405b862a052402f8071051602c4191868708aa060c05b83d30246026c0b28f650c5a03240b5805b1bd237842248263041636e202dc3150292017c038828b01620c8c3438455030602dc1e98123013605947b2862d0192040c07f816b1ec609fc02d807b00ba056a03dc039058a022202dc28d0f6a0e0413f828b0132022c03d834f0bbe0f246ef820b04c6016a045cc070756375a044c20b1aed01760a48f650c5a03240aa805d1afa3604105844904c635da02ecf650c5e3f7c064808b01120ebc1da805d046e2c7c1768dc0813705240f6809b1b3636546cb8d9300f60324108820b1b12362c0ca826303c6140c1d4863b0c7e03347ef829302aa027c6ba84030e05026e0a481ed018202e41c480b30066059c04d80690c02058c2018fdf1c3a022c0aa8dfe817307b47278e470422082c7128e2902ce06542fa81e281670e241088e2281630c8c3438174807b0fdc01e408388c201de22688a080e30a34006405f81060fcc01ec2f9016d00763ad801d0c2e21dc491401d922e185c4c0401b8ba20072006c01b001a0b4c579400d801a013403881c5003626d402f82d9115200f403b85af064602e417b87e50aca34da03bc04d136a209c1398557029901c6006804d0e7a0524006804d003626d402f82d911520fc402687490252129c4d2403d801a013400d89b505b222a428e805e803b02fc40d401b801a01340e2801b003a172c55c8473136e170c2eb8f2b0d6e01444d289ab085a12b4409803d0d9e1b2c1bc8ee508ba0b0c2f3403d83a615ca00ec00d009a006c0e289af003a22a44db855312620134367837b18ce27a200ec04d135e14a44db89ad0aa6038c36589308037006c2eb80508037006c2918ab90936126400e849f01f1007616888e280370714006829f05a2007400d80710b9200340e2849b0932238c5678529085a2bdc01e812080e3126c57c401b85a2131c00d88e70a52126456980771619006e18a801b0932127c56d401b85a2006c24f80710a52126456840718932237200ec1c505a23c5c2cd801d00e214a447688e7189e154c37a85fb140e236c4fd86a280e3071400e8071161a02c4569899f0c1d02c6263807680e3007400681c500e231bc4cf869680e30c5426e801b00e21aac5bd842d15b6267c39d40718d3a0d0c24f861515b5006e26e85c905a20a7c2568c4f0aa6038c0ec80f70fea1bcc35586cb085a101c205837b0d3a18f42b980b1035a06bc0f0801a803b11440598f170b360b44038852913f6238c53b801d158d01c60068f170b360714297817716022be457b80e30d5601c20bbca77158e0fb4032821502f102ce0e2800d05a205dc46e89330a5202ca0bbc00d02ee2be435f865c82ef0714006829f05a21724216812101ee13740bb852911c105de0068af70d7e090a090c04d161a23b42948933160e07c431940f985a22372059cadb15a22b4c4a080e3035a02ca03bc34b085a127c57c829f007b137407b400d838a01dc0068b33001a0b3c14f82d1118a14a42918a6714de29a426e80f701c61aac01e869c81c7154c2e18ee50572038c44640f78aa6170c1be81890de60b3201ec439007a126452f40e3858202c201ec42b068610e411f8a5e801b263c3a1874705aa0b5c45489b5136e0bfc2e180f7135a148c4d785530ee2137415e81a102421a740ff86f30dea1bdc12c803d06f617ec15f82c5032a07840d887790ae60df431a832b07ae0c7413a8629069e00341b684af01c605da07bc98f05ae26d416a8529115101de00a80f7038a03e416a88eb00ee238c24d86b711da16d42e582ff0a5e239c14e855303fe227a03bc01501f20b5447680f905aa00540be88e70b8e071417f85530ee21bd42fd8077002a07fc503889f05d2236a03bc0f905aa00540be88e7038a1dc437a85fb0de60dec37886670d5a154c17f85c70e26239413d84dd0d3a06940d080b10ae609a43bc832b007a07f432c840101960afc0ca88c1101601dc17d417d802a03dc07c82d511d6172c78b801509321a8a07cc01501ee07144628a6d01f2299c53781f514d2172c35b8a65048e3c5a07cc015118a03dc53681c504ba299415289350a861e1c17481c714ba108428d80f902be101c0be42478932091a152c01501ee29b453785c30a3629a42a98a6f002a23141368c550d9a1b2c1b98ee50bca0bdc23483de84bb005407b8a6d09363c5c2ce86251082129c52f810704b90a760e38576838b071414e89b2838b)) (q (ReplayFast.packedGroup 6 0xe146fa40a381463b041c58dde81470e0c1c88de880eb088c0a882210146009c05a807502320b147228e53071a393a051c223005207aa02acf170b3601aa029cf170b36028c0358053008314ac02040539572014c27c80a31e2e1664794800a80a7029c1a180a300aa026c55c860703da14a40548b9700a608044b740538fa61aac35986ad1dca0bbc36680ad035a06bc4c1896b130a251423d85e70bde10241cb83050aea014c1ca40ad8d6a0c1c14240a9976625ec14f81ad0cb5029e4998f170b321af455c852f1e2e16640b440a38146015e02b8f170b3608fc303812b034612d40bc40a38d7e2ae40518ab91691028e253888680ab013402a40579e2e166c58b8607089a060431540559572015c02a89cb0eaa115a02bcab9009a278c02b84a11381015e02689e301462ae44fe84ad1e2e16d42cc89af17fa27a402b89f88147015455c860713b6092c59d4055809a2ae402a86bf1755026e04d800b01e204bc043409f896a0c9a020c60706461dd419380d300810276168890e813703c43eb40098012026c06a80ad08ad0026004829b0295002604f8009013e027459e85d105a6271400a8b430e9e205204fc47f0106026a04ec09b0002063a04dc11f002a026c1258eda8137174400a82d901bd025e5d180f30265024e03c888c81230ffc25585f2811f12540e1408b8bfa04a2044c5bb114900ee01d813c810f175c24d84db09ae019477885910026060408c408380020032040c52b001901fe00682af05a601fc29281c880ff149c006407b80fe01ec4d6407f802a013447282d514cd01ee00682d305a22c1429588e480f313742a986f10de61bd4356837b0bf61a743bc83810ae101ce2e3855305fe07fa038c301007101ae11f800a80bb3c5c011c499001500162a98205178215c2000c07100020014011404985a227b2002cac70a4e1494024800500e50126191857d0f09001606a804d0002047402482ab085e00141794049a0fe000462c853b0b5e15e42c1858507c2104a000c525000e2c3c20c853b0b5e012428c85df041a16842cf85a30002017447a806a809314ec2d785df00020122002c33f000901ce48882d51541012620c853d09fa1464644804900fd01ae29e83cd129217b200cc54d0a8a006202cc1010cb21c3425840578812105202ac4a71065010e014801703a9010630380a30026010437781268033137c04980eb07fe07ea005c019001500e610f80388077023c10140398a9a0b9429c83190b0e1bdc30e4019807208c45c78adf009a064401d853d0a82220400c8c3d0f2a02bc16580fd035a0b4c33b8523021e079201dc04d032200ec1698676807700ec07e804d03222e3c01c82310a4630f407d87950a5614a404b8239059500ee026819100760b7c33b403b807208c401d8b8f081a03ec14487950d1604ea01dc04d032200e40d38b8f046200ec33b840d01f61e547b58cc2807701340f3401995be00e45c7853d0a82220461e80af0596006413681a903a100e60058b8f00721c54021803b0cee03cc165403b8e2a16b45c7803900162d6c16d8043059600ec07e802b015e01340d5402b850e00aa01dc1b50ab500e6005810d12660634168804d165500c600a81168017076c167800a805b08f4015c0a70d1e1b2200cc445144d002e0c8801505aa03f2004c48500a1000e23b869a8003150c2d085d90b32167c2d18001037e01740048003073a09440e084b5026e0b0406c40098bb206d4186400580063cfc23e40018bb2002400081b9045d00062ec800910de01dc0a286950b46167c2cc85a1075e150c118805d06a6057c3f78115026e015c005825101ba001401c83bd0c4e00040b981dd02de0062005c5d910de04dc02b8081075e0e7404883c50482000c0b8817302860f5406581ef04aa002c0ee846f08aa05b40c9832f06fe05bc1d3400b8a9215bc2c2890e8013167c45b85d900ee150c118800b049e0274039839d078a12d40018005027605c408a803100f60bdc80d8303032e002469b80e10a6a097c02a87e08017150c27e8abb0056002c12684cb15de0f42005c08300ee3f442a18231005a021c27e83cb1e0e0e64005803b1f5e0ecc0a187ef027603640b98031041e04dc17183d704a500ee09a819b03b9002e7e8806b09fa0f2c7838399028a1a54005803b0336051c3f7813b01b20d440b98031041e0b8c1d08078801715240a18d1b1a3e329468c800b1a2e066c02c832b0702186c671868506dd021e7e882c681070ecc03dc0db022500ee27e83cb1e0e3ebc0a28695075e0ecc1a8815702e500b67e88f6907c100ae2a184fd00ee02d4015802706ba3f442a7402b8a8613f455d81b900ee08c4015803b1fa200b4193807a805b058405a80a90b3e16847b481f30682000c0b8813b0286044c1b488570306108c793814f018e075c0168199026d01ee27e8fd1016a02a455d81450d2a17641e58399067201ec041808708460ecc3f7813b028603640c9817302260c6c1cd4087828a1a5427e8fd1010617641868184810702d405484bb09820604228806b1dee083c0a380d902d605cc08983d7099e114a03dc0a90bb20ebc26384d91dee0604791820f028603640b5835102e6044c01883d702820f7201dc4fd00ee0ebc2a1824d09960f44043839903e6077406e820f028e1fbc09d805907ca00ec12f83a30225) (ReplayFast.packedGroup 6 0x34c25a83b300a230c461d8025071a04c401f8c3e80f708c40048021005216bc2d685b3007701245f64029801a007c2d785b10bba007461d8389071e30d461881bb06bd00762d785ad0b6601ec00685af0b5a16cc1c4838f072600740248ccc803b033c00f85ad0b6217740fb813f079634fc04c849d002e107426c40098052008401480090462007c2d785ad0b6214cc298807f046200a4040801f0b5e16b42d885b30076007466b82650b1220ea03fc49d0b26163c2d685b304ca067c26c8323052205740de4029801208c40428029042a026c00f8037973e072a014c07f010a003400f85af0b5a16c42ee85b30416085401b83d10052302c5ff838d0776009460788310262013e24e803d09b100a6006801f0b5a16c45be876f045200a4111841d04361484055829909b212740278d6a806f021400f85af0b6217741af83af03760f346018ccd19d60ccc05d9067017a180462b8fdf006e32b203fc085001a16bc2d885dd06d2020c03183850712026c03f8d3c813702042d785b10bba035c04d408386d2021404180d7010216bc2d885dd042a026e2c182990f6a0f8c1f787ed0646284c2118309079e048c11680bc810700342d785b10bba0854605838117fe01fe1af83cd066620741b24009803e177404285af0b62020c1af81bb01360034004825700fe0e2404e82370042334a04ec0211a1501fe5fa823717d900260428083001216b42d78b9b001216bc2d8806706be08c42ee809d06660f342c1807f0216056c373860b064608ea04ec5ad0b62007c2d780bd06ca0114096849d155601fe2d685b104f1002600f85b10b7a16bc1af82670bba16cc00480d505360a345bf85d30dca17ec2ba83ff079a01fc47a84d88107021400f85dd0106027c0dd809d0135027e2d785ad0b62009414d8766813b020c042800d0bba0e1404e83d1014208dc04f8bf481432fb404fc215004102760068383070a08c42d785ad0b620094098809d046e335c01f8bec813b343c01f8bf48137333411b8d048107332c11b8d00810316c42d785dd0022087201dc5af0b6600ea027c5af0b5a09f2010c5af0b5a0efa00fc01f0042013a03fc5b10015008600f859705ea1544010407b8076007466940518bba073200fc01f02a61484028806d20fe16b42d885b30eb101460a9801f0b5a16c42d98acb0422082c028807f093e28c4119849100f6135203fc5ad0b6616c45658153003e164c2c7815d093e0a041198a3080f7164c2c783e30141007e2d7801f0b5a14b2027c5b1001612442c4401f803e16bc2d682150a61007e2d785ad003e0a3429840498076007200fc26700f6160c0a9800d042215ec22885af0b5a16c406a8ba300922fb465f819d19ba007c281838f18963334665804f066d01262d680d50f5201ec0a985af0b661ce40248a55051e0c4420b84811a620b0467a40498b62012203ecbf11806140c60a407b841607a2028c5dd00fa0292006c00d00460204470400d95e6003414d807a801b020c028807b15e6003403f80d5000e01341f8405180a22bca01ec03d064d024e37a85fb18f500c601188c9002a2b2c52f80310a522a02018c0231192005456580310a462a0a018c031150e2a2c01188c9002a2b2c4c984dd0aa61d840498405035a096c53889370bb20b6a018c0311512008c29588c8806300c451e4087969615345a640758b2616bc21f405d9e56041c31040498922002a011c2d900ba013402480038046000a02ec2d500ba0b444cb87d1010d017616c82d5154201d402e408785b20b54550805d8d6e017203ac2d505a2265c02b82d9154207b42ce85cd0b96201c03a8087153203bc2928a6303be2a340f68a9f052a154c0308b69050639e2043c2d905aa2a8453185cb00ea13742e6859d034a0b541688a8d132e142435c86ad09e608d41a4810714f9008e24d802280eb0b5454d406b84d62a7a030cc5b188e24e202bcaf500ae244c03082d113dd018602b8913009a018202bc06b1762015c2948b9c80af01ac5d88523174a00544f7829f00ae01ac5d880030bae12645c1821916a101ae00a892480c30b545514057859e2a8a02ac0491221014e24d800280a3002c079822b0b6e003c78d8051002a157c3048edb034a05ea028c0f3183101062ec89c8804f0ab446989f680070104026802700aa014c78b85b50c0e0184001805100ae262452b85530bca024c37a89d90bf606cc61689ba80af181c001805100c2009c02a8053060203d404986f313b20dec29488af06b627a2001c061001a01540298553004e30dc4f1806b0c56015c25589870de60de41bd8ba70006142c456406180a6009c30389e1136e0dac02a8ab900c2278c204847b08ce12ec76581511da5018601386bf00ae0c5a02ac04d004e01844fa89e913fe015402981c5044e06dc4f18057139d018601389e913fe015402981c5036e01844f14055804e181c02689dc804f009c020809d00aa2e9c035405580aa181c04f8774804f181c3ba809f004d01ae30380650c5501862948086804f3c5c2cd806b05a2009c5d38086804f15b4006805301362ae430380a300ea154c2a580610446088401380b5023204aa030c00d00ea04ac05480a70582140c03086ef01ca38643878e1a81532464105812d064a039437740a7818604141c8838b1d09028e55c856480eb01d40518ecd1d8a))) (q (q (ReplayFast.packedGroup 6 0x2400a82cf003627ac0018057137a27a461986f1076e148c4f340098012006c01040098006002402e800e8013002400f801b00ae0bfc27682cf000200742a28abf002200b41858ee903a634da00ec05711e20074592401f8036000c02b82cf075e12842528027001e017447c8087003d009e001800113d6103c0478b90803f024c520401b8006006c0b480030a560c5400180410732008c02b82ff121a147c1fa890a803713b416780010046001c02c88b0800f14ac001c003000e007c00a82d30bd203cc4f2802f0bb2007c00a80010bd227ac07989e500ae006c2f081251655006e00680150002278c00d8409170e009a017c01513d60004139891f00ae00ae4c582a3060200e44f440278a3a279a00fc02305a6013445840078046000c42280151915000e00186551846007c000826f1089000e0008027175a000c0038b9a8007000c55082cf05aa27b400a89108007015c0018a3f0546009c5d6853d00023bbc5d484df005625d440b866906ee003402689ed035a13d443a8b4e804f00240138b9b0a821b8c02b8ba90a9a00040138b9b00ee25d402f8a3e804f015c00080270006007c51f89ed054225d402b80711751009e00c8ba8800700240008429185a2e6a000c0030002009c422848f0d6e16d42e58057006a14a42958033001a00bc54f8a9b151a154c03c80050bc60244138402f8002009c4228035001a14ac167802e806b008c000802711620b3c46640338002009c4f282cf153100be4f585290a4627944f3805700f21dc2001c001004e000c54b82cf13c5003e16780168007128c0008027105a0b3c4244001801e000c01389ed00020b4449989108003000c000800f005e2e6c4ba802713da015c5d481ad0b861a943568790805f000c013800f00aa003c001802f165200cc5c9808b04f100ce0078003182500be007800301a1003e0138245001e0b4c0138b94801f0034007802705a60d3400480570a82085c37189d5131611fc18081390cdd003e00780270f3d00060018001005e2eb40078b98805f00bc1698003004e17a402a4001800600cc5d68001182d00ce169802f804e000c4f589ed001e27940138001172900a601188cc803f005400f40278492005400f805d002a008c074402580c201aa010c023121d007e0118910803b30cc2a68092802f008c458401386be116c7504009801216b42d9884480130c9c00485af0b5a004c10583e88027005c00480130102007c2d685b1042a2fc400e828b058a0b045f28bfb089605fc22a84d909390076009800d0b5e16b42d885b3004e2b2c1a48bff00ce004c00f82c505822f943778bfa801316bc2d680090a62082c10a80210012004c00f85ad0bba2e8c00e806f00f900260098009003e163c2d685dd0a02005c0f68211041608542908075182a2fb45f881f7032a1bb4603863b1f9a08945fa8021003a06ec09f8241006e0f2a010c0090b5e16cc06a829b04fe248200bc0130b5e16b42d980210a661ea40e7803b0b5e16cc0e785ad01a6095c1d98051002d007600985af0b5a16c41af802517fd004e009801f0bba00a40dd813f03ee00bc5d0801d04fe16c42d68296805f004c00f85dd03ee00a40dd813f0796072c00e85af0b66010c01a4029803a07b400f80130b5e16b42d885dd0b660d7c108820b050619cc01780290a0214b41098844805f16bc2d8835f001a004c3398b7d003e007410885ad071e00946b18131009e0352014cd3d1996339c6a280c50c210076010801f002616bc2d685b10bba16cc29987a9039e00740dd835f002f005c02487ac802f0024006801f0b5e16b42d8894d12b225544ab8089129d004e004800d003e16bc2d685b10b66004c00b802f1a961dbc1c9835f1a9e0ebc299849d0ada1ea42bd84c7039e3554666802907b600cc046402f802e004c004800d0b5e16b42d885b307120e1469e853306be1ea41d781cf0052061c66940178042004e01e8013041633ac006801f0b5e16c43b78067058234a437782c518e5004e0f6820b04220024006801f0b5e16b42d885dd07120e2c1c2803d19a634f46788d6300660d7c033849d075e00bc26380450096109400b811918f2018c2d885b31966048c009818a802f131c2d980630b62058465984d90e6212cc009c149022100262d785b30462002410881ce801308c400f8009007e07b40098215007a072c0fb87bf02a2005c280803517c22fb45ff8c070c1a0ebc105828317e230545cf86ed17ea0cb431d4035803e00f43df8035003e072c00b83eb01ae177410585830ce603b40dd80950292131c06b81ed0102016c03683230846011a02dc0d700d20c5414c4035806a00cc6654047993e0b14630403d8b06046c3da4013807e085401e8009007e0114118800d008e302c6a5838b1ac6082c009403d807e08541058065002716c400f85ad093a11cc01f823100120114067803d1836025400986f8807b00fc1188009008a011c067800d003e16bc2c9858f0b5a16c42d984d9095600f42648acb004e016c28b842d06921a7c04b4065803e16b42d9877509b601942668a30808f033c00f85dd03ee04fc1e58099002e011c20e801f0b5a16c426c849d02590116006801f0b5e16c42ee8c3b00f630c41af81bb079a30d4199838906ca01145f0407b801a0e3c10a8be0807f0024118800d0b5e16b42d8802100f6) (ReplayFast.packedGroup 3 0x3e004800b005100160018057001600340048005001e1a240088a8c8017002c000c003133e0002005c00b00a6000a008c343189a00c2007c00d00ae0d2434440098022015c00a80090006000401189090a4a196478f81c7001d004616780030012279429480168013000c02b82cf0036002400889eb123e01cc4f380230a4622c2008c023062a0064186801b0012005401282950022015c17f84ed00020424009401980063c7c00040118012006c02b82cf0002042c00889eb0056247a008c05700360024000810b002a008c007c90f1146230c48682a300e1002600d8057059e0004004801513d6003c00c89e8801f)) (q (ReplayFast.packedGroup 2 0x15c28d84ab07fe170c2458a9a8003002c0048001001d0016005800d0012000c00283ff09ce2a5c2048a9f000e00c429580111199001e001800b001200141ff84e717d100160058009000a2a7c004800b000e00a2008c0090016000c02e82d1132d003e24f8030800b002c0048a99000a2a6c00785230005) (ReplayFast.packedGroup 0 0xb0012000c0028525153e000454b862b09ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28787 : (runProg 6 (evenMask 217) (s28787,get4 s28787 0) p28787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h45 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s28787 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4726 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z987 28),(R Z5417 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2038,Z6000,Z2038,Z2038⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5027,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1220,Z5611,Z1220,Z1220⟩,⟨Z2253,(R Z6234 u80 80),Z2253,Z2253⟩,⟨Z3647,Z7602,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5157 u45 45) u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u27 Z1566 27),(R (R Z5692 u100 100) u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,(R (R Z4090 u45 45) u109 109)⟩,⟨⟨(R u71 Z749 71),Z5301,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R (R Z5794 u45 45) u109 109),Z1819,Z1819⟩,⟨(R u116 Z2917 116),Z6730,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4934,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5537,Z1038,Z1038⟩,⟨(R Z2077 u100 100),(R Z6042 u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3427,(R Z7197 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z309 7),Z5063,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R (R Z5630 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6300 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3719,Z7697,Z3719,Z3719⟩⟩,⟨⟨(R u76 Z587 76),Z5202,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5725 u45 45) u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2699 116),Z6520,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4174 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5351 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u45 45),(R (R Z5829 u45 45) u109 109),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2959 121),(R Z6780 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4524 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4979 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R (R Z5565 u45 45) u109 109) u127 127),Z1105,Z1105⟩,⟨(R u46 Z2154 46),Z6092,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z339 7),(R Z5103 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5652 u127 127),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6352,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3803,Z7802,Z3803,Z3803⟩⟩,⟨⟨(R Z647 u109 109),(R Z5248 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1706,Z5759,Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z6616,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4264⟩,⟨⟨Z904,Z5368,Z904,Z904⟩,⟨Z1957,(R Z5846 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3030 57),Z6823,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4996 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5589 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,(R Z6174 u80 80),Z2222,Z2222⟩,⟨Z3583,Z7490,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5130 u45 45) u100 100) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5674 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨(R Z1760 u100 100),Z5776,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2850,Z6672,Z2850,Z2850⟩,(R (R Z4390 u45 45) u109 109)⟩,⟨⟨(R u27 Z935 27),(R Z5389 u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,Z6863,Z3231,Z3231⟩,(R (R Z4644 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4908,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z5514,Z1002,Z1002⟩,⟨Z2047,Z6008,Z2047,Z2047⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩,⟨⟨Z268,(R (R (R Z5032 u45 45) u109 109) u117 117),Z268,Z268⟩,⟨Z1224,Z5615,Z1224,Z1224⟩,⟨Z2269,Z6248,Z2269,Z2269⟩,⟨Z3658,Z7608,Z3658,Z3658⟩⟩,⟨⟨Z483,(R (R Z5166 u45 45) u109 109),Z483,Z483⟩,⟨Z1582,(R (R Z5698 u100 100) u117 117),Z1582,Z1582⟩,⟨(R Z2637 u52 52),Z6472,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4102⟩,⟨⟨(R Z779 u12 12),Z5331,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1825,(R Z5810 u127 127),Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4941,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5544,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2082 u100 100),Z6052,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3446,Z7222,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z320 71),(R Z5076 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z5634 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6318 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5223 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1659,(R (R Z5730 u45 45) u109 109),Z1659,Z1659⟩,⟨(R u116 Z2707 116),Z6574,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R Z4206 u100 100)⟩,⟨⟨Z877,(R (R (R Z5355 u45 45) u100 100) u109 109),Z877,Z877⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5833 u45 45) u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6793,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4983 u45 45) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R Z5576 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6112 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3528,Z7274,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z343 7),Z5117,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u27 Z1352 27),(R Z5661 u100 100),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u46 Z2456 46),Z6368,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3824,Z7824,Z3824,Z3824⟩⟩,⟨⟨Z652,(R Z5256 u100 100),Z652,Z652⟩,⟨Z1726,(R (R Z5763 u45 45) u109 109),Z1726,Z1726⟩,⟨Z2825,Z6632,Z2825,Z2825⟩,(R Z4268 u100 100)⟩,⟨⟨Z909,Z5375,Z909,Z909⟩,⟨Z1969,Z5850,Z1969,Z1969⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6838,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5000 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1191,(R Z5593 u100 100),Z1191,Z1191⟩,⟨Z2237,Z6184,Z2237,Z2237⟩,⟨Z3593,Z7531,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z422 65),(R Z5135 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5678 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6420,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R Z5277 u45 45) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨(R (R Z2876 u87 87) u127 127),Z6688,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4418 u127 127)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5393 u45 45) u109 109) u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u71 Z2007 71),Z5968,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z6868,Z3317,Z3317⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4913 u45 45) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1009 116),Z5519,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2054,Z6016,Z2054,Z2054⟩,⟨Z3382,Z7059,Z3382,Z3382⟩⟩,⟨⟨Z289,Z5039,Z289,Z289⟩,⟨Z1228,Z5619,Z1228,Z1228⟩,⟨(R u76 Z2275 76),Z6268,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3689,Z7615,Z3689,Z3689⟩⟩,⟨⟨Z491,(R (R Z5170 u45 45) u109 109),Z491,Z491⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u116 Z2646 116),Z6480,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z784 u12 12),Z5341,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1833,(R (R Z5820 u45 45) u109 109),Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z6756,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4946,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5550 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3471,Z7239,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5080 u45 45) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1302 28),Z5641,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2423 u45 45),(R Z6328 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3780,Z7783,Z3780,Z3780⟩⟩,⟨⟨Z602,(R Z5231 u117 117),Z602,Z602⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6586,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R (R Z4224 u45 45) u109 109)⟩,⟨⟨Z885,(R (R Z5359 u100 100) u117 117),Z885,Z885⟩,⟨Z1925,(R (R (R Z5837 u45 45) u109 109) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6803,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4987 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5580 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z3547,Z7287,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z364 71),Z5121,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5666 u100 100),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2472,Z6380,Z2472,Z2472⟩,⟨Z3829,Z7834,Z3829,Z3829⟩⟩,⟨⟨Z657,(R (R Z5260 u45 45) u109 109),Z657,Z657⟩,⟨Z1743,(R (R (R Z5767 u45 45) u109 109) u127 127),Z1743,Z1743⟩,⟨Z2829,Z6640,Z2829,Z2829⟩,Z4286⟩,⟨⟨Z913,Z5380,Z913,Z913⟩,⟨(R Z1976 u110 110),(R Z5858 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩,(R (R Z4630 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5005,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1198,Z5598,Z1198,Z1198⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨Z3610,Z7574,Z3610,Z3610⟩⟩,⟨⟨Z440,(R (R Z5140 u45 45) u109 109),Z440,Z440⟩,⟨(R Z1496 u94 94),(R (R (R Z5684 u45 45) u100 100) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6430,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5288 u45 45) u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R (R Z5785 u117 117) u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6700,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4434⟩,⟨⟨(R u28 Z972 28),Z5400,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2016 71),Z5978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z6877,Z3321,Z3321⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4924,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5525 u100 100),Z1023,Z1023⟩,⟨Z2070,Z6032,Z2070,Z2070⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨Z296,(R Z5051 u117 117),Z296,Z296⟩,⟨(R Z1232 u87 87),(R (R Z5626 u45 45) u109 109),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2284 76),Z6292,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3708,Z7627,Z3708,Z3708⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5189 u117 117) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u28 Z1612 28),(R (R Z5709 u45 45) u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u116 Z2693 116),Z6504,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4154⟩,⟨⟨(R u1 Z823 1),Z5345,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5825 u45 45) u109 109),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6761,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4967 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5561 u45 45) u109 109),Z1088,Z1088⟩,⟨(R u46 Z2141 46),Z6080,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩,⟨⟨Z334,Z5085,Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),Z5645,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2434,(R Z6338 u80 80),Z2434,Z2434⟩,⟨Z3786,Z7793,Z3786,Z3786⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z5239 u45 45) u109 109),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u65 Z1698 65),Z5755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6602,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4248⟩,⟨⟨Z897,Z5363,Z897,Z897⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4991 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5585 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6144,Z2207,Z2207⟩,⟨Z3566,Z7366,Z3566,Z3566⟩⟩,⟨⟨Z387,(R Z5126 u127 127),Z387,Z387⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5670 u100 100),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6390,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3837⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5266,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨Z2836,Z6656,Z2836,Z2836⟩,Z4306⟩,⟨⟨Z917,Z5384,Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z5868 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6858,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4634 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5013 u45 45) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R Z5607 u127 127),Z1205,Z1205⟩,⟨Z2245,Z6214,Z2245,Z2245⟩,⟨Z3639,Z7587,Z3639,Z3639⟩⟩,⟨⟨Z472,(R (R Z5149 u45 45) u109 109),Z472,Z472⟩,⟨(R u27 Z1554 27),(R Z5688 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2598 116),Z6440,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4050⟩,⟨⟨(R u71 Z742 71),Z5292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R (R Z5789 u45 45) u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2910 116),Z6723,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4442⟩,⟨⟨(R u28 Z978 28),Z5409,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2022 71),Z5988,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z6892,Z3328,Z3328⟩,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4730 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,(R Z5509 u100 100),Z997,Z997⟩,⟨Z2041,Z6002,Z2041,Z2041⟩,⟨Z3353,Z6923,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5029 u45 45) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1221,Z5612,Z1221,Z1221⟩,⟨Z2254,(R Z6236 u80 80),Z2254,Z2254⟩,⟨Z3649,Z7604,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z479 76),Z5158,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1568,(R Z5695 u100 100),Z1568,Z1568⟩,⟨Z2632,Z6464,Z2632,Z2632⟩,Z4094⟩,⟨⟨(R u71 Z751 71),Z5304,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R (R Z5795 u45 45) u109 109) u127 127),Z1820,Z1820⟩,⟨(R u116 Z2923 116),Z6741,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4936 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5538 u117 117),Z1044,Z1044⟩,⟨(R Z2078 u100 100),(R Z6044 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3441,Z7208,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5065 u45 45) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5631 u45 45) u109 109) u127 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6304 u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3721,Z7769,Z3721,Z3721⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5206,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5726 u45 45) u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2701 116),Z6524,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z4178⟩,⟨⟨(R u65 Z856 65),(R Z5352 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),(R (R Z5830 u45 45) u109 109),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2960 121),(R Z6785 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4980,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5566,Z1108,Z1108⟩,⟨(R Z2160 u58 58),Z6100,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3519,Z7269,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5107 u45 45) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5653 u100 100),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2452 u127 127),Z6356,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3805,Z7808,Z3805,Z3805⟩⟩,⟨⟨(R Z649 u109 109),(R Z5249 u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1712,(R Z5760 u127 127),Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z6620,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4265 u100 100)⟩,⟨⟨Z905,Z5371,Z905,Z905⟩,⟨Z1962,(R Z5847 u117 117),Z1962,Z1962⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6828,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,Z4598⟩⟩,⟨⟨⟨Z141,(R Z4997 u100 100),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R (R Z5590 u45 45) u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R Z6176 u80 80),Z2224,Z2224⟩,⟨Z3585,Z7494,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z405 1),(R Z5131 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R Z5675 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨(R u7 Z707 7),Z5274,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u100 100),Z5777,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6674,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4392 u45 45) u109 109)⟩,⟨⟨Z940,(R (R Z5390 u45 45) u109 109),Z940,Z940⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6864,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4646 u45 45) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4909 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1003 116),Z5515,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2050,Z6010,Z2050,Z2050⟩,⟨Z3375,Z6951,Z3375,Z3375⟩⟩,⟨⟨Z269,(R (R Z5034 u45 45) u109 109),Z269,Z269⟩,⟨Z1225,(R Z5616 u127 127),Z1225,Z1225⟩,⟨Z2271,Z6252,Z2271,Z2271⟩,⟨Z3661,Z7609,Z3661,Z3661⟩⟩,⟨⟨Z484,(R (R Z5167 u45 45) u109 109),Z484,Z484⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5699 u100 100),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2638 u52 52),Z6474,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z5332 u45 45) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,(R (R Z5817 u45 45) u109 109),Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z6751,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4942,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5545,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨Z3467,Z7224,Z3467,Z3467⟩⟩,⟨⟨(R u71 Z322 71),Z5077,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6320 u80 80),Z2401,Z2401⟩,⟨Z3775,Z7777,Z3775,Z3775⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5226,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u1 Z1663 1),(R (R (R Z5731 u45 45) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2710 116),Z6576,(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z4214⟩,⟨⟨Z879,(R Z5356 u100 100),Z879,Z879⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R (R Z5834 u45 45) u109 109) u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),Z6795,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4558 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5577 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u110 110),Z6114,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3534,Z7275,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z344 7),Z5118,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1358 27),(R Z5663 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u46 Z2458 46),Z6370,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3826,Z7827,Z3826,Z3826⟩⟩,⟨⟨Z653,(R (R Z5257 u100 100) u127 127),Z653,Z653⟩,⟨Z1729,(R (R (R Z5764 u45 45) u109 109) u117 117),Z1729,Z1729⟩,⟨Z2826,Z6634,Z2826,Z2826⟩,Z4272⟩,⟨⟨Z910,Z5377,Z910,Z910⟩,⟨(R Z1971 u110 110),(R Z5851 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),Z6848,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5001 u100 100) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R Z5595 u100 100),Z1193,Z1193⟩,⟨Z2238,Z6188,Z2238,Z2238⟩,⟨Z3594,Z7539,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z424 65),(R Z5136 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z5679 u100 100) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6422,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),Z5280,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5782 u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6690,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4420 u127 127)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5394 u45 45) u109 109),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2010 71),(R Z5972 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z6869,Z3318,Z3318⟩,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4915,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1012 116),(R Z5520 u127 127),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2055,Z6020,Z2055,Z2055⟩,⟨Z3384,(R Z7073 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z293,Z5040,Z293,Z293⟩,⟨(R Z1229 u87 87),(R Z5621 u117 117),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u76 Z2278 76),Z6272,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3691,Z7617,Z3691,Z3691⟩⟩,⟨⟨Z493,(R (R (R Z5171 u45 45) u109 109) u127 127),Z493,Z493⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5705 u100 100),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u116 Z2649 116),Z6484,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4141 u100 100)⟩,⟨⟨Z811,Z5342,Z811,Z811⟩,⟨Z1836,(R (R Z5821 u45 45) u109 109),Z1836,Z1836⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4947,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5551 u45 45) u109 109),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6072,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,Z7241,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z329 71),Z5081,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5642 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2425 u45 45),(R Z6330 u80 80),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3782,Z7787,Z3782,Z3782⟩⟩,⟨⟨Z605,(R Z5234 u127 127),Z605,Z605⟩,⟨(R u65 Z1692 65),(R Z5746 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6588,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,Z4234⟩,⟨⟨Z888,(R Z5360 u100 100),Z888,Z888⟩,⟨(R u46 Z1926 46),Z5838,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5581 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z6136,Z2194,Z2194⟩,⟨Z3550,Z7289,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z366 71),(R Z5123 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5667 u100 100),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2485,Z6382,Z2485,Z2485⟩,⟨Z3830,Z7843,Z3830,Z3830⟩⟩,⟨⟨Z663,Z5261,Z663,Z663⟩,⟨Z1744,Z5768,Z1744,Z1744⟩,⟨Z2830,Z6644,Z2830,Z2830⟩,Z4294⟩,⟨⟨Z914,(R Z5381 u127 127),Z914,Z914⟩,⟨Z1977,(R Z5862 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6855,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4631 u45 45) u109 109)⟩⟩,⟨⟨⟨Z194,Z5006,Z194,Z194⟩,⟨Z1200,(R (R Z5600 u45 45) u109 109),Z1200,Z1200⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3613,Z7579,Z3613,Z3613⟩⟩,⟨⟨Z459,Z5141,Z459,Z459⟩,⟨(R Z1497 u94 94),(R (R (R Z5685 u45 45) u100 100) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6432,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3883⟩,⟨⟨(R u7 Z723 7),(R (R Z5289 u45 45) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5786,Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6708,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4436⟩,⟨⟨Z973,Z5401,Z973,Z973⟩,⟨(R u71 Z2018 71),Z5980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,Z6878,Z3322,Z3322⟩,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4929 u45 45) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5527 u100 100),Z1025,Z1025⟩,⟨Z2071,Z6036,Z2071,Z2071⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩,⟨⟨Z297,(R (R Z5053 u117 117) u127 127),Z297,Z297⟩,⟨(R Z1233 u87 87),(R (R Z5627 u45 45) u109 109),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u76 Z2287 76),(R Z6294 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3712,Z7652,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z574 76),(R Z5191 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6508,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4162⟩,⟨⟨(R u65 Z840 65),Z5346,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,(R (R Z5826 u45 45) u109 109),Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z6763,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4971 u45 45) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5562 u45 45) u109 109) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2147 46),Z6082,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z335 7),Z5086,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),(R Z5647 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6340 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3787,Z7795,Z3787,Z3787⟩⟩,⟨⟨(R Z625 u45 45),Z5240,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1700 65),Z5756,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z6604,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4250 u127 127)⟩,⟨⟨Z899,Z5364,Z899,Z899⟩,⟨Z1937,(R Z5842 u127 127),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4992 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5586 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6152,Z2210,Z2210⟩,⟨Z3568,(R Z7416 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z389 1),(R Z5127 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1405 28),(R (R Z5671 u100 100) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6392,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3854⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5269 u45 45) u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1757,Z5772,Z1757,Z1757⟩,⟨Z2837,Z6658,Z2837,Z2837⟩,Z4308⟩,⟨⟨(R u27 Z919 27),Z5385,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u7 Z1987 7),(R Z5869 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3197 126),Z6859,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4636 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5014,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,Z5608,Z1206,Z1206⟩,⟨Z2247,Z6216,Z2247,Z2247⟩,⟨Z3642,Z7597,Z3642,Z3642⟩⟩,⟨⟨Z473,Z5150,Z473,Z473⟩,⟨Z1557,(R (R Z5689 u100 100) u117 117),Z1557,Z1557⟩,⟨(R u116 Z2599 116),Z6448,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4056⟩,⟨⟨(R u71 Z745 71),Z5293,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u100 100),(R (R Z5790 u45 45) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2911 116),Z6724,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4446⟩,⟨⟨(R u28 Z981 28),Z5410,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2023 71),Z5994,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z6902 u80 80),Z3335,Z3335⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4904,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,Z5511,Z999,Z999⟩,⟨Z2042,Z6004,Z2042,Z2042⟩,⟨Z3355,(R Z6933 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z247,(R (R Z5030 u45 45) u109 109),Z247,Z247⟩,⟨Z1222,(R Z5613 u117 117),Z1222,Z1222⟩,⟨Z2256,Z6240,Z2256,Z2256⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z480 76),Z5163,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u27 Z1572 27),(R Z5696 u100 100),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2634 u52 52),Z6466,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4096⟩,⟨⟨(R Z754 u80 80),(R Z5306 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1822,(R Z5798 u117 117),Z1822,Z1822⟩,⟨(R Z2928 u128 128),Z6748,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4939,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5541 u127 127),Z1046,Z1046⟩,⟨(R Z2079 u100 100),Z6046,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3443,Z7210,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z318 71),Z5071,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),Z5632,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6308 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3754,Z7771,Z3754,Z3754⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5207 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5728 u45 45) u109 109) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2703 116),Z6532,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4182⟩,⟨⟨Z864,(R Z5353 u100 100),Z864,Z864⟩,⟨Z1898,(R (R (R Z5831 u45 45) u109 109) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z6786 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4538 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4981,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5569,Z1114,Z1114⟩,⟨Z2164,Z6104,Z2164,Z2164⟩,⟨Z3521,Z7271,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z341 7),(R Z5115 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5654 u100 100),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6358,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3806,Z7814,Z3806,Z3806⟩⟩,⟨⟨(R Z650 u109 109),(R Z5253 u100 100),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1723,(R (R Z5761 u45 45) u109 109),Z1723,Z1723⟩,⟨(R u126 Z2818 126),Z6626,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4266 u100 100)⟩,⟨⟨Z906,Z5373,Z906,Z906⟩,⟨Z1963,(R Z5848 u117 117),Z1963,Z1963⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4610⟩⟩,⟨⟨⟨Z157,(R (R Z4998 u100 100) u117 117),Z157,Z157⟩,⟨(R u7 Z1149 7),(R Z5591 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨Z3589,Z7496,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z415 65),(R Z5132 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5676 u100 100) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),(R Z5778 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6676,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4408 u117 117)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5391 u45 45) u109 109),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6865,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R Z4648 u45 45) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4910,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1006 116),(R Z5517 u117 117),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2052,Z6012,Z2052,Z2052⟩,⟨Z3378,Z7001,Z3378,Z3378⟩⟩,⟨⟨Z270,(R (R (R Z5035 u45 45) u109 109) u127 127),Z270,Z270⟩,⟨Z1226,(R (R Z5617 u45 45) u109 109),Z1226,Z1226⟩,⟨(R u76 Z2272 76),Z6260,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩,⟨⟨Z485,(R (R (R Z5168 u45 45) u109 109) u117 117),Z485,Z485⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5701 u100 100) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u116 Z2644 116),Z6476,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4114⟩,⟨⟨(R Z781 u12 12),(R Z5336 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1829,(R (R Z5818 u45 45) u109 109),Z1829,Z1829⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4944 u45 45) u109 109),Z35,Z35⟩,⟨(R Z1074 u117 117),Z5546,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3469,Z7226,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z324 71),Z5078,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5638,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,(R Z6322 u80 80),Z2407,Z2407⟩,⟨Z3776,Z7778,Z3776,Z3776⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z5227 u45 45) u109 109),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u1 Z1666 1),Z5732,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6580,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4216⟩,⟨⟨Z882,(R Z5357 u100 100),Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5835 u45 45) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6799,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4560 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4985,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z5578,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2187 u110 110),Z6116,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3545,Z7284,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5119 u45 45) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u27 Z1359 27),(R (R (R Z5664 u45 45) u100 100) u109 109),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2459,Z6374,Z2459,Z2459⟩,⟨Z3827,Z7829,Z3827,Z3827⟩⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨Z1734,(R (R Z5765 u45 45) u109 109),Z1734,Z1734⟩,⟨Z2827,Z6636,Z2827,Z2827⟩,Z4274⟩,⟨⟨Z911,(R Z5378 u117 117),Z911,Z911⟩,⟨(R Z1974 u110 110),(R Z5852 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3047 121),Z6849,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4624 u45 45) u109 109)⟩⟩,⟨⟨⟨Z164,Z5002,Z164,Z164⟩,⟨Z1195,(R Z5596 u100 100),Z1195,Z1195⟩,⟨Z2239,Z6192,Z2239,Z2239⟩,⟨Z3596,Z7563,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5137 u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R (R (R Z5680 u45 45) u100 100) u109 109),Z1487,Z1487⟩,⟨Z2560,Z6424,Z2560,Z2560⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R (R Z5285 u45 45) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5783 u117 117),Z1787,Z1787⟩,⟨Z2878,Z6692,Z2878,Z2878⟩,(R Z4424 u100 100)⟩,⟨⟨Z970,(R (R Z5395 u45 45) u109 109),Z970,Z970⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,Z6874,Z3319,Z3319⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1015 116),(R Z5522 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2058,Z6026,Z2058,Z2058⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨Z294,(R Z5046 u127 127),Z294,Z294⟩,⟨(R Z1230 u87 87),Z5623,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2280,Z6276,Z2280,Z2280⟩,⟨Z3696,Z7623,Z3696,Z3696⟩⟩,⟨⟨(R Z515 u12 12),Z5176,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,(R (R Z5706 u100 100) u127 127),Z1606,Z1606⟩,⟨Z2658,Z6492,Z2658,Z2658⟩,(R Z4142 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5343,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),(R (R (R Z5822 u45 45) u109 109) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2952 121),Z6758,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4951 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5558 u127 127),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z331 71),Z5082,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5643 u117 117),Z1322,Z1322⟩,⟨(R Z2427 u45 45),(R Z6332 u80 80),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3783,Z7790,Z3783,Z3783⟩⟩,⟨⟨Z620,(R Z5235 u100 100),Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5753 u45 45) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6592,Z2735,Z2735⟩,Z4236⟩,⟨⟨Z892,(R Z5361 u100 100),Z892,Z892⟩,⟨Z1928,(R Z5839 u117 117),Z1928,Z1928⟩,⟨Z3018,Z6809,Z3018,Z3018⟩,Z4578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5582 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z6140,Z2196,Z2196⟩,⟨Z3563,Z7291,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z367 71),Z5124,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5668 u100 100) u117 117),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6384,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3833,Z7847,Z3833,Z3833⟩⟩,⟨⟨Z683,Z5262,Z683,Z683⟩,⟨Z1746,Z5769,Z1746,Z1746⟩,⟨Z2832,Z6650,Z2832,Z2832⟩,Z4296⟩,⟨⟨Z915,(R (R Z5382 u45 45) u109 109),Z915,Z915⟩,⟨(R u7 Z1981 7),(R Z5864 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3105 116),Z6856,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4632 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,Z5602,Z1202,Z1202⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩,⟨⟨Z460,Z5142,Z460,Z460⟩,⟨(R Z1498 u94 94),(R (R (R (R Z5686 u45 45) u100 100) u109 109) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6434,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R u7 Z725 7),(R (R Z5290 u45 45) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R Z5787 u127 127),Z1805,Z1805⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6714,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4438 u45 45) u109 109)⟩,⟨⟨(R u28 Z975 28),Z5405,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),Z5982,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,Z6880,Z3324,Z3324⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z5529 u100 100),Z1027,Z1027⟩,⟨Z2072,Z6038,Z2072,Z2072⟩,⟨Z3422,Z7181,Z3422,Z3422⟩⟩,⟨⟨Z298,(R Z5055 u127 127),Z298,Z298⟩,⟨Z1235,(R (R (R Z5628 u45 45) u109 109) u117 117),Z1235,Z1235⟩,⟨(R Z2289 u100 100),(R Z6296 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3716,Z7656,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z576 76),Z5198,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1623 28),Z5715,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 Z2696 116),Z6512,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z4166⟩,⟨⟨(R u65 Z843 65),Z5347,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u45 45),(R (R (R Z5827 u45 45) u109 109) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2957 121),(R Z6764 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4518⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5563 u45 45) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2149 46),Z6084,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3501,Z7264,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z336 7),(R Z5087 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5649 u117 117) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2449 u109 109),(R Z6348 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3789,Z7798,Z3789,Z3789⟩⟩,⟨⟨Z628,(R Z5243 u117 117),Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z5757 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),Z6610,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4252 u127 127)⟩,⟨⟨Z901,(R (R Z5365 u45 45) u109 109),Z901,Z901⟩,⟨Z1951,(R Z5843 u117 117),Z1951,Z1951⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6814,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R (R Z4590 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4994 u45 45) u100 100) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5587 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨Z3570,(R Z7418 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z392 1),(R Z5128 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1407 28),(R (R (R Z5672 u45 45) u100 100) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2509 57),Z6398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5270,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1758,(R Z5773 u127 127),Z1758,Z1758⟩,⟨Z2839,Z6660,Z2839,Z2839⟩,(R Z4310 u127 127)⟩,⟨⟨(R u27 Z922 27),Z5387,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u7 Z1990 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),Z6860,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4640 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5018,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R (R Z5609 u45 45) u109 109),Z1207,Z1207⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨Z476,Z5151,Z476,Z476⟩,⟨(R u27 Z1558 27),(R Z5690 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2602 116),Z6452,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4060⟩,⟨⟨(R u71 Z746 71),Z5295,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u100 100),(R (R Z5791 u45 45) u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2914,Z6725,Z2914,Z2914⟩,Z4448⟩,⟨⟨Z982,(R Z5411 u127 127),Z982,Z982⟩,⟨Z2024,Z5996,Z2024,Z2024⟩,⟨Z3341,Z6903,Z3341,Z3341⟩,(R Z4706 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4905,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1000 116),(R (R Z5513 u45 45) u109 109),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2044,Z6006,Z2044,Z2044⟩,⟨Z3372,(R Z6937 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z267,(R (R Z5031 u45 45) u109 109),Z267,Z267⟩,⟨Z1223,Z5614,Z1223,Z1223⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3656,Z7607,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5165 u45 45) u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1577,(R (R Z5697 u100 100) u127 127),Z1577,Z1577⟩,⟨(R Z2635 u52 52),Z6468,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4098⟩,⟨⟨Z774,(R (R Z5309 u117 117) u127 127),Z774,Z774⟩,⟨Z1823,Z5800,Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R Z6749 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4940 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5543 u45 45) u109 109),Z1049,Z1049⟩,⟨(R Z2081 u100 100),Z6048,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3445,Z7218,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z319 71),Z5075,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z5633,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6316 u80 80),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3756,Z7772,Z3756,Z3756⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5222,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5729 u45 45) u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2705 116),Z6572,(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R Z4186 u127 127)⟩,⟨⟨Z875,(R Z5354 u100 100),Z875,Z875⟩,⟨(R Z1919 u109 109),(R (R (R Z5832 u45 45) u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),(R Z6788 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4982,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R Z5571 u127 127),Z1115,Z1115⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z342 7),Z5116,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R (R (R Z5655 u45 45) u100 100) u109 109),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2454,Z6360,Z2454,Z2454⟩,⟨Z3823,Z7823,Z3823,Z3823⟩⟩,⟨⟨(R Z651 u109 109),(R Z5255 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1724,(R (R Z5762 u45 45) u109 109),Z1724,Z1724⟩,⟨(R Z2821 u117 117),Z6628,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4267 u100 100)⟩,⟨⟨Z908,(R (R Z5374 u45 45) u109 109),Z908,Z908⟩,⟨Z1966,(R (R Z5849 u117 117) u127 127),Z1966,Z1966⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6832,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4614⟩⟩,⟨⟨⟨Z160,(R Z4999 u100 100),Z160,Z160⟩,⟨Z1182,(R Z5592 u100 100),Z1182,Z1182⟩,⟨Z2236,Z6180,Z2236,Z2236⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z418 65),(R Z5133 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5677 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6418,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R Z5276 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),(R Z5779 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6680,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4414⟩,⟨⟨(R Z966 u87 87),(R (R Z5392 u45 45) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6866,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4911,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5518,Z1008,Z1008⟩,⟨Z2053,Z6014,Z2053,Z2053⟩,⟨Z3380,Z7005,Z3380,Z3380⟩⟩,⟨⟨Z288,Z5036,Z288,Z288⟩,⟨Z1227,Z5618,Z1227,Z1227⟩,⟨Z2274,Z6264,Z2274,Z2274⟩,⟨Z3666,Z7614,Z3666,Z3666⟩⟩,⟨⟨Z486,(R (R Z5169 u45 45) u109 109),Z486,Z486⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5702 u100 100) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u116 Z2645 116),Z6478,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4116⟩,⟨⟨(R Z783 u12 12),(R Z5340 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,(R (R (R Z5819 u45 45) u109 109) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2949 121),Z6755,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4945,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5548,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3470,Z7229,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z326 71),Z5079,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R Z5639 u117 117),Z1288,Z1288⟩,⟨Z2420,(R Z6324 u80 80),Z2420,Z2420⟩,⟨Z3778,Z7781,Z3778,Z3778⟩⟩,⟨⟨Z599,Z5230,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6584,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R (R Z4221 u45 45) u109 109)⟩,⟨⟨Z884,(R Z5358 u100 100),Z884,Z884⟩,⟨Z1924,(R (R (R Z5836 u45 45) u109 109) u127 127),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6801,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4986,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5579,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u110 110),Z6120,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3546,Z7286,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z363 71),Z5120,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5665 u100 100),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2463,Z6376,Z2463,Z2463⟩,⟨Z3828,Z7831,Z3828,Z3828⟩⟩,⟨⟨(R u46 Z656 46),Z5259,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1735,(R (R Z5766 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2828,Z6638,Z2828,Z2828⟩,Z4278⟩,⟨⟨Z912,Z5379,Z912,Z912⟩,⟨(R Z1975 u110 110),Z5855,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3058 121),Z6851,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4626 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5004 u45 45) u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1197,(R (R Z5597 u100 100) u127 127),Z1197,Z1197⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3609,Z7569,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z430 65),Z5138,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5683 u45 45) u100 100) u109 109) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6428,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R (R Z5287 u45 45) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5784 u117 117),Z1788,Z1788⟩,⟨Z2888,Z6698,Z2888,Z2888⟩,Z4430⟩,⟨⟨Z971,(R (R (R Z5396 u45 45) u109 109) u127 127),Z971,Z971⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3320,Z6875,Z3320,Z3320⟩,(R Z4670 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4921,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1017 u92 92),(R (R (R Z5524 u45 45) u100 100) u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2064,Z6028,Z2064,Z2064⟩,⟨Z3386,Z7144,Z3386,Z3386⟩⟩,⟨⟨Z295,(R Z5047 u117 117),Z295,Z295⟩,⟨(R Z1231 u87 87),(R (R Z5625 u45 45) u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u76 Z2281 76),Z6284,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3707,Z7624,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z526 76),Z5181,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1611 28),(R (R Z5707 u100 100) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,Z4150⟩,⟨⟨(R u1 Z817 1),(R (R Z5344 u45 45) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),(R (R Z5823 u45 45) u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2953 121),Z6759,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4966,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5559 u45 45) u109 109),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3489,Z7257,Z3489,Z3489⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5084 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5644,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2432,(R Z6334 u80 80),Z2432,Z2432⟩,⟨Z3784,Z7791,Z3784,Z3784⟩⟩,⟨⟨(R Z621 u45 45),Z5237,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),Z5754,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6600,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩,⟨⟨Z894,(R (R Z5362 u100 100) u127 127),Z894,Z894⟩,⟨(R u46 Z1929 46),Z5840,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3019 57),Z6810,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4990 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨Z3564,(R Z7298 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z370 71),Z5125,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5669 u100 100),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6386,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3835,Z7850,Z3835,Z3835⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5264 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1755,(R Z5770 u117 117),Z1755,Z1755⟩,⟨Z2833,Z6652,Z2833,Z2833⟩,Z4304⟩,⟨⟨Z916,Z5383,Z916,Z916⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6857,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R (R Z4633 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5606,Z1203,Z1203⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨Z3632,Z7585,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z469 76),Z5148,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1553,(R Z5687 u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6436,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3886⟩,⟨⟨Z728,(R (R (R Z5291 u45 45) u109 109) u127 127),Z728,Z728⟩,⟨(R Z1813 u100 100),(R Z5788 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2905 116),Z6718,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4440 u45 45) u109 109)⟩,⟨⟨Z976,Z5406,Z976,Z976⟩,⟨(R u71 Z2021 71),Z5984,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z6882,Z3326,Z3326⟩,(R Z4690 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4933 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5531 u100 100) u127 127),Z1032,Z1032⟩,⟨Z2076,Z6040,Z2076,Z2076⟩,⟨Z3425,(R Z7195 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z304 7),(R Z5061 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5629 u45 45) u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6298 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3718,Z7659,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5200 u45 45) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5717 u45 45) u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u116 Z2697 116),Z6516,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4170⟩,⟨⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R (R (R Z5828 u45 45) u109 109) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z6778,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4522 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4978 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5564 u45 45) u109 109),Z1103,Z1103⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨Z3503,Z7265,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z338 7),Z5102,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5651 u127 127),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6350,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3801,Z7799,Z3801,Z3801⟩⟩,⟨⟨Z646,(R Z5246 u127 127),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),Z6614,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4262⟩,⟨⟨Z903,Z5366,Z903,Z903⟩,⟨Z1954,Z5844,Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z6815,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4592 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4995 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5588 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z6172,Z2220,Z2220⟩,⟨Z3582,(R Z7456 u80 80),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z398 1),(R Z5129 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1409 28),(R Z5673 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5271,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1759 u100 100),(R Z5775 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2840,Z6664,Z2840,Z2840⟩,Z4371⟩,⟨⟨(R u27 Z926 27),Z5388,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u7 Z1992 7),(R Z5872 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6862,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R Z4642 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1219,Z5610,Z1219,Z1219⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨Z3645,Z7601,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z477 76),Z5155,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u27 Z1560 27),(R Z5691 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2611,Z6460,Z2611,Z2611⟩,Z4082⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,(R (R (R Z5792 u45 45) u109 109) u117 117),Z1817,Z1817⟩,⟨(R u116 Z2916 116),Z6726,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4450⟩,⟨⟨(R u28 Z984 28),(R Z5416 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z3351,Z6910,Z3351,Z3351⟩,(R Z4707 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28787 ok28787)
