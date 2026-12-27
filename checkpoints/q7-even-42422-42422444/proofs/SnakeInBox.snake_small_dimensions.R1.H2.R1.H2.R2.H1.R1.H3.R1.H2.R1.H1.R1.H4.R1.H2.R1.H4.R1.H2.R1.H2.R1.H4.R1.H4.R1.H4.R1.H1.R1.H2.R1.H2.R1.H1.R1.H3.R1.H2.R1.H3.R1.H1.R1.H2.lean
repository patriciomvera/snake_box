import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s29640 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15704612970) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 855760903269236748) (lf 92919941079177) (lf 92919941079177)) (lf 114912724082885) (lf 131407411994831)) (node (node (lf 113261375783050) (lf 112160655638556) (lf 113261375783050) (lf 113261375783050)) (node (lf 8781505959783715651750) (lf 7010429357724455305228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734814781461) (lf 1007675)) (node (node (lf 14362787986) (lf 918833286741590068) (lf 14362787986) (lf 14362787986)) (node (lf 11585104751532957909034) (lf 7969714100451206758426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 122060489244874) (lf 3375413)) (node (node (lf 6509830161) (lf 119860458373196) (lf 6509830161) (lf 6509830161)) (node (lf 14228693186) (lf 7969885260326791331908) (lf 14228693186) (lf 14228693186)) (lf 13134604253569890156580) (lf 3457387))) (node (node (node (lf 2483134469) (lf 810731502521712664) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 6125012661583527231496) (lf 102815948431523) (lf 102815948431523)) (lf 6375989319) (lf 1657386792661942320)) (node (node (lf 10805715081) (lf 131951865233436) (lf 10805715081) (lf 10805715081)) (node (lf 797232803100295312) (lf 7453205258689818394636) (lf 797232803100295312) (lf 797232803100295312)) (lf 103367511432038939215151174) (lf 1148553160883421374)) (node (node (lf 972865490711117960) (lf 1144013269855141940) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 102266662387868) (lf 7969786161343779700768) (lf 102266662387868) (lf 102266662387868)) (lf 105785658228184424664121374) (lf 3350935)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 5973270597) (lf 1108012517094375590) (lf 3375485))) (node (node (node (lf 614411) (lf 117657945423896) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 7305676339897124077576) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 62128917192781) (lf 1007667)) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 7969849200743446724620) (lf 12550824083) (lf 12550824083)) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 981886983751221386) (lf 117659958689846) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796011694) (lf 7231979450987862016036) (lf 139650796011694) (lf 139650796011694)) (lf 1144037465621446862) (lf 3227987)) (node (node (lf 94569275629730) (lf 126458467762266) (lf 94569275629730) (lf 94569275629730)) (lf 5973352457) (lf 13355992207350703931434) (lf 954846693215076376))) (node (node (node (lf 918828891648401546) (lf 7822194192156302082076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154468903) (lf 8191237149027105013768) (lf 3154468903) (lf 3154468903)) (lf 5839167571) (lf 8523800679)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (node (lf 65425170161703) (lf 7969759133148945661972) (lf 65425170161703) (lf 65425170161703)) (lf 123159866687700) (lf 3178789)) (node (node (lf 2214846491) (lf 8634058113476532584506) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 7674737344151785357360) (lf 13624729795) (lf 13624729795)) (lf 123709957996704) (lf 3277151)) (node (node (lf 1035927981531652258) (lf 15704342628) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 129206509461699) (lf 69826438324327) (lf 12214951990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6198808653873847435288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768366002340) (lf 936845487771353136) (lf 96768366002340) (lf 96768366002340)) (lf 114362968260804) (lf 140203773452495)) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 3288702993) (lf 7674512144379207122956) (lf 3288702993) (lf 3288702993)) (lf 12544308436063486509076) (lf 14093884496544902529118)) (node (node (lf 2214797321) (lf 954862083760619572) (lf 2214797321) (lf 2214797321)) (node (lf 12819325107) (lf 7453250302382673575962) (lf 12819325107) (lf 12819325107)) (lf 999919527894007962) (lf 3522869)) (node (node (lf 123705863938193) (lf 13691027532) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912925767) (lf 8781623064364780814404) (lf 6912925767) (lf 6912925767)) (lf 6912794663) (lf 3342703))) (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 7453178234893030866952) (lf 129205167022243) (lf 129205167022243)) (lf 14027448519) (lf 132507124760752)) (node (node (lf 14027071633) (lf 98967321215016) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 7010501415318493364236) (lf 3959857203) (lf 3959857203)) (lf 14564384979) (lf 3318163)) (node (node (lf 32437539397651) (lf 9371999930721760002100) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341879) (lf 7305793446681575456800) (lf 8523341879) (lf 8523341879)) (lf 123710025195727) (lf 3547567)) (node (node (lf 12013854883) (lf 119861129461846) (lf 12013854883) (lf 12013854883)) (lf 663623) (lf 843877) (lf 3473789))) (node (node (node (lf 1663115) (lf 1008889886126374936) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 7305703361494888349704) (lf 11879686315) (lf 11879686315)) (lf 132506252353743) (lf 111830139851395718072385586)) (node (node (lf 29139004465171) (lf 131952670539816) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187605) (lf 6272586620770541846548) (lf 3557187605) (lf 3557187605)) (lf 48934106603545) (lf 3227925)) (node (node (lf 15944730714125) (lf 12214632502) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228259873) (lf 7305703380186586021930) (lf 4228259873) (lf 4228259873)) (lf 53332690018337) (lf 3473749)) (node (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 58829979623499) (lf 129207851638955) (lf 954848892238331932))) (node (node (node (lf 385035) (lf 8043591149838238384156) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 7969885227341442498568) (lf 7449468967) (lf 7449468967)) (lf 14430150867) (lf 7986798647)) (node (node (lf 954848893111279762) (lf 8634085127377715462188) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16577454263) (lf 8191210134026410508308) (lf 16577454263) (lf 16577454263)) (lf 123159866671256) (lf 3227943)) (node (node (lf 6375596059) (lf 1053944574500438074) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7453367415764194721854) (lf 15235375299) (lf 15235375299)) (lf 6913040483) (lf 3408225)) (node (node (lf 3288670247) (lf 128658296356966) (lf 3288670247) (lf 3288670247)) (lf 8634004080183119200394) (lf 110621361578709332299202606) (lf 14228217940)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (node (lf 96768365985928) (lf 972886379418288198) (lf 96768365985928) (lf 96768365985928)) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 8486511165991677591580) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 6272586616372495335436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118761551708308) (lf 140204310388959)) (node (node (lf 14563877013) (lf 117659824472116) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 7969849208440028119066) (lf 105015911211163) (lf 105015911211163)) (lf 69825498701915) (lf 3391803)) (node (node (lf 123156108116120) (lf 139651667968076) (lf 123156108116120) (lf 123156108116120)) (node (lf 127008023044291) (lf 8781650096957661364312) (lf 127008023044291) (lf 127008023044291)) (lf 127008828350631) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 7969714090555602108424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14966972619) (lf 958563)) (node (node (lf 1812111379) (lf 9371765736944066543656) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 7969732107153134878732) (lf 12282405043) (lf 12282405043)) (lf 14564384967) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 8486340043499488362550) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 7969885240535582031904) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862863) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1144031961552814166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 581641) (lf 7584129065) (lf 3383707))) (node (node (node (lf 80999653353768227677749252) (lf 126454038577176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686285) (lf 7231979435594699227144) (lf 11879686285) (lf 11879686285)) (lf 132506252353681) (lf 1859795)) (node (node (lf 46731190542357) (lf 98967589650476) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170901) (lf 6272613642368306118676) (lf 12148170901) (lf 12148170901)) (lf 6510288981) (lf 3293467)) (node (node (lf 1279038238836817932) (lf 128655075131446) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 7969849217236121141290) (lf 4765294659) (lf 4765294659)) (lf 1585320401457315872) (lf 3408215)) (node (node (lf 100616656707747) (lf 1144037459110953056) (lf 100616656707747) (lf 100616656707747)) (lf 99740291233317385788735498) (lf 129207784521898) (lf 11275427880))) (node (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 8191264170624869285896) (lf 12819243183) (lf 12819243183)) (lf 14698602707) (lf 17114783927)) (node (node (lf 12282175635) (lf 128654404042796) (lf 12282175635) (lf 12282175635)) (node (lf 450601) (lf 7969930269934786052116) (lf 450601) (lf 450601)) (lf 12765696389844703002698) (lf 3195179)) (node (node (lf 2214846493) (lf 9371981919621785370682) (lf 2214846493) (lf 2214846493)) (node (lf 5704884293) (lf 7969885257028256448574) (lf 5704884293) (lf 5704884293)) (lf 15504007363) (lf 3539297)) (node (node (lf 335911) (lf 139653681234026) (lf 335911) (lf 335911)) (lf 1679437) (lf 132507192090831) (lf 1144034161448697946)))) (node (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8190984947447971807240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449747535) (lf 1974385)) (node (node (lf 9731940489) (lf 1144000075715608604) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 6272613637970259607564) (lf 97318390276241) (lf 97318390276241)) (lf 1761367) (lf 140204243271902)) (node (node (lf 88520954912905) (lf 1008905279289163828) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532061) (lf 6272631663363885400096) (lf 1532061) (lf 1532061)) (lf 69825498701855) (lf 3522875)) (node (node (lf 2885984291) (lf 9371954912317672259668) (lf 2885984291) (lf 2885984291)) (lf 126458200121538) (lf 135805189808295) (lf 3252619))) (node (node (node (lf 1138699) (lf 8265096191712208519192) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 7231871349203642138632) (lf 26941055131661) (lf 26941055131661)) (lf 16040845519) (lf 974931)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 7010555458514021908492) (lf 12550856883) (lf 12550856883)) (lf 14430134471) (lf 3244301)) (node (node (lf 837755303000948874) (lf 8633995060882726027318) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 140200551833775) (lf 7231889378995314442276) (lf 140200551833775) (lf 140200551833775)) (lf 140202699579599) (lf 3342667)) (node (node (lf 55528894341157) (lf 9372026971011221946454) (lf 55528894341157) (lf 55528894341157)) (lf 729157) (lf 61030076604459) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 7305793433487435923464) (lf 3288719403) (lf 3288719403)) (lf 8855446076609906966672) (lf 958565)) (node (node (lf 83418980732527781374738436) (lf 102266124582956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309043) (lf 7453205263087864905748) (lf 4228309043) (lf 4228309043)) (lf 123709622509781) (lf 3490077)) (node (node (lf 10537361557) (lf 9371864826031473524794) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 8191327239711350259754) (lf 13356277955) (lf 13356277955)) (lf 123710025113761) (lf 3391835)) (node (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 120410282221763) (lf 69826572574827) (lf 12080021515))) (node (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 6051198665889813790732) (lf 16040452267) (lf 16040452267)) (lf 14698569875) (lf 1144050110474928310)) (node (node (lf 12215058578) (lf 100067638165556) (lf 12215058578) (lf 12215058578)) (node (lf 335897) (lf 6493974574551758274586) (lf 335897) (lf 335897)) (lf 104576584825607806998102042) (lf 3457325)) (node (node (lf 53328528777241) (lf 9372026955618059157562) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 8191291221909447508030) (lf 55531042086981) (lf 55531042086981)) (lf 1053968771877191842) (lf 3506533)) (node (node (lf 3288670217) (lf 720652914045222924) (lf 3288670217) (lf 3288670217)) (lf 1495239061920104516) (lf 132507192058031) (lf 819211))))) (node (node (node (node (node (lf 286731) (lf 16107044871) (lf 286731) (lf 286731)) (node (lf 97318121824393) (lf 720660610626617370) (lf 97318121824393) (lf 97318121824393)) (lf 114912724082829) (lf 131407411994799)) (node (node (lf 1187857) (lf 8043735265026314502172) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7231790286609372577804) (lf 1450033) (lf 1450033)) (lf 12544308436063486623812) (lf 25502367860)) (node (node (lf 1253401) (lf 8633995059783214399540) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 8191075029336124031002) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 122060489244826) (lf 3424565)) (node (node (lf 87046200935750735069642768) (lf 1008918473428697164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 116561924366530) (lf 7969903274725300846660) (lf 116561924366530) (lf 116561924366530)) (lf 1892455) (lf 3260783))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 6272586614173472079880) (lf 129204227498147) (lf 129204227498147)) (lf 7449731143) (lf 132507191877809)) (node (node (lf 11879456905) (lf 9372026939125384740892) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 7674566187574735667212) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12618104422856315822162) (lf 3162371)) (node (node (lf 1269787) (lf 8634112153373526245428) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7231979448788838760480) (lf 1564735) (lf 1564735)) (lf 105785658228184424395685918) (lf 3375425)) (node (node (lf 12013838499) (lf 9371999948313946046548) (lf 12013838499) (lf 12013838499)) (lf 581701) (lf 1108016365720617126) (lf 3391869))) (node (node (node (lf 1155211) (lf 8486484142194890063896) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 7453250292487068925960) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 7584096337) (lf 811091)) (node (node (lf 14161240211) (lf 11275108392) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8191210129628363997196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777753) (lf 3260687)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (node (lf 1144019321196298414) (lf 8191246171619522560036) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1144036915530088654) (lf 3375445)) (node (node (lf 98967322140834) (lf 9371981937213971415130) (lf 98967322140834) (lf 98967322140834)) (lf 663561) (lf 131407411962059) (lf 10200743943))) (node (node (node (lf 7527046286980976582794) (lf 774704904525938716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8781532959386884407304) (lf 4228243499) (lf 4228243499)) (lf 6107603027) (lf 8523800663)) (node (node (lf 117110136316053) (lf 9371900847131911159852) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292339) (lf 7969786154746709934100) (lf 12819292339) (lf 12819292339)) (lf 1008925627905638552) (lf 3195173)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 7969903263730184568880) (lf 14161600707) (lf 14161600707)) (lf 1013431976446263456) (lf 3318163)) (node (node (lf 1384489) (lf 1144042956669141092) (lf 1384489) (lf 1384489)) (lf 129207314800843) (lf 69826438324303) (lf 1053944576715079738)))) (node (node (node (node (lf 1204363) (lf 6862891440528599253016) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 972881980969123902) (lf 792726454291169416) (lf 792726454291169416)) (lf 114362968260748) (lf 140203773452463)) (node (node (lf 5435957261) (lf 8486484144393913319452) (lf 5435957261) (lf 5435957261)) (node (lf 7583703085) (lf 7969660049559096819724) (lf 7583703085) (lf 7583703085)) (lf 117112149942421) (lf 14093884496544902529086)) (node (node (lf 5972893705) (lf 116560312827956) (lf 5972893705) (lf 5972893705)) (node (lf 12819325099) (lf 7969759136447480545306) (lf 12819325099) (lf 12819325099)) (lf 1826911) (lf 3211577)) (node (node (lf 123705863905425) (lf 126457528238156) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 7969930297422576746566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029808136231) (lf 3408241))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 7231844327605877866504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14966989007) (lf 132507124760752)) (node (node (lf 14027202705) (lf 6863008542915004121128) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 7231862344203410636812) (lf 3557187619) (lf 3557187619)) (lf 122610110881991) (lf 3482023)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7674728328156437577760) (lf 8523341871) (lf 8523341871)) (lf 140202833862875) (lf 3227975)) (node (node (lf 15235080355) (lf 9371927891819419615318) (lf 15235080355) (lf 15235080355)) (lf 5436399625) (lf 925799) (lf 3506557))) (node (node (node (lf 1155085) (lf 8486511163792654336024) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 7453277314084833198088) (lf 11611234469) (lf 11611234469)) (lf 132506252353741) (lf 2023651)) (node (node (lf 46731190509587) (lf 139649252048936) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557072917) (lf 7010456383720266088468) (lf 3557072917) (lf 3557072917)) (lf 6510288983) (lf 3195163)) (node (node (lf 18143888187405) (lf 1144014369366769718) (lf 18143888187405) (lf 18143888187405)) (node (lf 401441) (lf 7231979454286396899370) (lf 401441) (lf 401441)) (lf 53332689952801) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 9372026973210245202010) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99739700883462732043010058) (lf 130857656139978) (lf 10469212167))) (node (node (node (lf 385031) (lf 8264952078723155656732) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 8191246156226359771144) (lf 7449600047) (lf 7449600047)) (lf 14698586323) (lf 7986667575)) (node (node (lf 954862087250813074) (lf 123156845821996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577388711) (lf 7969876226739257507860) (lf 16577388711) (lf 16577388711)) (lf 1794139) (lf 3260711)) (node (node (lf 6375858207) (lf 12483067962) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 7674728344649111994430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181475939) (lf 3440993)) (node (node (lf 26940786663433) (lf 131956831289446) (lf 26940786663433) (lf 26940786663433)) (lf 8634058124478226456714) (lf 110621361574202983892762670) (lf 14362435670)))) (node (node (node (node (lf 1597587) (lf 9371648634557661675544) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 5460866824533992112136) (lf 1400875) (lf 1400875)) (lf 5436465227) (lf 9372026984762365821102)) (node (node (lf 3288604689) (lf 8634085118581622439964) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 7010456379322219577356) (lf 97318524526761) (lf 97318524526761)) (lf 972894631594852500) (lf 140204310388927)) (node (node (lf 10805780617) (lf 981883681524891700) (lf 10805780617) (lf 10805780617)) (node (lf 855786745484361882) (lf 8191210137324945391642) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690034719) (lf 3440955)) (node (node (lf 123156108116112) (lf 117661971955796) (lf 123156108116112) (lf 123156108116112)) (lf 127008023109831) (lf 135805726941383) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 9371783742546483036184) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913991695749628042) (lf 6272631650169745866760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16040714443) (lf 958547)) (node (node (lf 1220755) (lf 102265856147496) (lf 1220755) (lf 1220755)) (node (lf 12550840499) (lf 7010528436916257636364) (lf 12550840499) (lf 12550840499)) (lf 16577667287) (lf 3260681)) (node (node (lf 120407060603027) (lf 8633913996089433210934) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 7969903254934091546656) (lf 105015911309487) (lf 105015911309487)) (lf 122610245099727) (lf 3195211)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 5973352517) (lf 827433) (lf 3408255))) (node (node (node (lf 81000833945388945089052676) (lf 128653061865496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 7305766411889671651336) (lf 11611185293) (lf 11611185293)) (lf 1080987069898670284) (lf 1859763)) (node (node (lf 46732801155093) (lf 819749696892747820) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 6493974571253223391252) (lf 12148056213) (lf 12148056213)) (lf 53332287332377) (lf 3326235)) (node (node (lf 1279039888305586188) (lf 131953610063926) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 8781505956480817807402) (lf 5033730115) (lf 5033730115)) (lf 1585320401457250336) (lf 3424599)) (node (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 113813212455107) (lf 1071985919098699946) (lf 11543863340))) (node (node (node (lf 81605370723245044590002182) (lf 9371756723147742019612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7969930263337716285448) (lf 16040468655) (lf 16040468655)) (lf 14430134467) (lf 16577781975)) (node (node (lf 14429659283) (lf 9371999926323713490988) (lf 14429659283) (lf 14429659283)) (node (lf 450585) (lf 6051252716781923729434) (lf 450585) (lf 450585)) (lf 12765696389844703002650) (lf 3260715)) (node (node (lf 6509830175) (lf 128655343566906) (lf 6509830175) (lf 6509830175)) (node (lf 6778626117) (lf 8191246185913173721150) (lf 6778626117) (lf 6778626117)) (lf 15504007331) (lf 3375461)) (node (node (lf 2751782921) (lf 139654083887216) (lf 2751782921) (lf 2751782921)) (lf 44535388921869) (lf 132507192090799) (lf 15033524320)))) (node (node (node (node (lf 2483101701) (lf 6862999526919656341528) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 7969660047360073564168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5302214727) (lf 7584211025)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 6493974566855176880140) (lf 132503030833321) (lf 132503030833321)) (lf 52232775721043) (lf 140204243271870)) (node (node (lf 119307817394325) (lf 123157382692916) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482925) (lf 7969732118148251156512) (lf 1482925) (lf 1482925)) (lf 69825364451415) (lf 3211583)) (node (node (lf 2886000675) (lf 14227898452) (lf 2886000675) (lf 2886000675)) (lf 126458200178887) (lf 1108016365720846534) (lf 3449251))) (node (node (node (lf 106507) (lf 954846690597830680) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 7453232278088559411208) (lf 24741897609229) (lf 24741897609229)) (lf 1712209) (lf 974899)) (node (node (lf 1269907) (lf 8486466136592473571368) (lf 1269907) (lf 1269907)) (node (lf 12282388643) (lf 7305703363693911605260) (lf 12282388643) (lf 12282388643)) (lf 14967038151) (lf 3293453)) (node (node (lf 981870491076804746) (lf 112162400469046) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015844192430) (lf 7305676355290286866468) (lf 105015844192430) (lf 105015844192430)) (lf 1008928926708973774) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5973254153) (lf 13355992209000575549514) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 8264898035527627112476) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 7453367386077380771848) (lf 3288719399) (lf 3288719399)) (lf 1080987069898670224) (lf 958549)) (node (node (lf 99516071190675) (lf 9371783753541599313964) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309031) (lf 7969714097152671875092) (lf 4228309031) (lf 4228309031)) (lf 119311441764505) (lf 3522845)) (node (node (lf 88521223348365) (lf 954865382295502906) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 7969849220534656024624) (lf 13624713411) (lf 13624713411)) (lf 123709622460577) (lf 3440987)) (node (node (lf 127005875298467) (lf 9372026976508780085344) (lf 127005875298467) (lf 127005875298467)) (lf 129206375243971) (lf 69826572574823) (lf 12080734260))) (node (node (node (lf 1433739) (lf 7822257242551085383708) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 6124985642184786214924) (lf 12819226791) (lf 12819226791)) (lf 8043744303020015894674) (lf 1040507)) (node (node (lf 14362542226) (lf 7822257255745224917044) (lf 14362542226) (lf 14362542226)) (node (lf 1405152774043533336) (lf 7010483408616565243930) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 122610245066955) (lf 3522861)) (node (node (lf 53328528777233) (lf 139650460008506) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 8781587032269226901566) (lf 117111747289283) (lf 117111747289283)) (lf 6778806341) (lf 3539301)) (node (node (lf 401449) (lf 720652914447876108) (lf 401449) (lf 401449)) (lf 1495239061920104460) (lf 140203907735759) (lf 1138788))))) (node (node (node (node (node (lf 286739) (lf 16107266160) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 855768599447978010) (lf 97318121808009) (lf 97318121808009)) (lf 112713566560397) (lf 140203773485263)) (node (node (lf 1140957193) (lf 954848889621086236) (lf 1140957193) (lf 1140957193)) (node (lf 7583703087) (lf 7305577262904345001996) (lf 7583703087) (lf 7583703087)) (lf 12544308436063486623764) (lf 2089087)) (node (node (lf 2214797333) (lf 112162266251316) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 7969732114849716273178) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 122060489179290) (lf 3473717)) (node (node (lf 88521223381137) (lf 8634085144969901506636) (lf 88521223381137) (lf 88521223381137)) (node (lf 14228750533) (lf 7969930296323065118788) (lf 14228750533) (lf 14228750533)) (lf 7449927751) (lf 3285391))) (node (node (node (lf 2483200005) (lf 9371756720948718764056) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715875) (lf 7231817306008113594376) (lf 129204361715875) (lf 129204361715875)) (lf 7449862223) (lf 16175186128)) (node (node (lf 14026940553) (lf 139648446742556) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 7969714092754625363980) (lf 1466419) (lf 1466419)) (lf 12618104422856315822150) (lf 3195139)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 7969849211738563002400) (lf 4228341815) (lf 4228341815)) (lf 105785658223678075989245982) (lf 3408193)) (node (node (lf 15235063971) (lf 131955623329876) (lf 15235063971) (lf 15235063971)) (lf 4765294601) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 1269899) (lf 119856968712216) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 8191120055436793167880) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 123709085573325) (lf 811059)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7969876222341210996748) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 3293455)) (node (node (lf 18143888236565) (lf 123157516910646) (lf 18143888236565) (lf 18143888236565)) (node (lf 516145) (lf 8191291207615796346916) (lf 516145) (lf 516145)) (lf 1843297) (lf 3391829)) (node (node (lf 98967590576290) (lf 128657491050586) (lf 98967590576290) (lf 98967590576290)) (lf 729097) (lf 131407411962027) (lf 10201686040))) (node (node (node (lf 918828892453707914) (lf 94568469331996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7449468971) (lf 7453376393276635529224) (lf 7449468971) (lf 7449468971)) (lf 6107619411) (lf 8523800631)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388647) (lf 7231979442191768993812) (lf 12282388647) (lf 12282388647)) (lf 119311374647448) (lf 3162407)) (node (node (lf 6375612447) (lf 9371927876426256826426) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8191327243009885143088) (lf 15235342531) (lf 15235342531)) (lf 123709555343520) (lf 3342687)) (node (node (lf 26940786663461) (lf 16107044964) (lf 26940786663461) (lf 26940786663461)) (lf 129207314768067) (lf 110620845065368920025317422) (lf 12483387450)))) (node (node (node (node (lf 1335435) (lf 702645111464624152) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 999903578733396030) (lf 92919873962120) (lf 92919873962120)) (lf 112713499443340) (lf 9372026984762366017742)) (node (node (lf 2214731785) (lf 119857237147676) (lf 2214731785) (lf 2214731785)) (node (lf 7583703081) (lf 8191020978444014092300) (lf 7583703081) (lf 7583703081)) (lf 119311307415701) (lf 14093884496544902398014)) (node (node (lf 10805780629) (lf 9371900851529957670964) (lf 10805780629) (lf 10805780629)) (node (lf 12819325083) (lf 7969786158045244817434) (lf 12819325083) (lf 12819325083)) (lf 53332690034775) (lf 3309881)) (node (node (lf 88521156264080) (lf 128656551526476) (lf 88521156264080) (lf 88521156264080)) (node (lf 118211393151171) (lf 8191327255104513048646) (lf 118211393151171) (lf 118211393151171)) (lf 131407143526599) (lf 3457393))) (node (node (node (lf 581639) (lf 9371765728147973521432) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 7305631303900850290696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16040730831) (lf 16174940336)) (node (node (lf 7674638256168252833928) (lf 7822239234749645635624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 7305649320498383061004) (lf 3557187603) (lf 3557187603)) (lf 14967054551) (lf 3383707)) (node (node (lf 50031738740763) (lf 139650057355316) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 7969876233336327274528) (lf 8523341855) (lf 8523341855)) (lf 123710025162959) (lf 3260743)) (node (node (lf 12013887651) (lf 123159664394326) (lf 12013887651) (lf 12013887651)) (lf 729159) (lf 843817) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234445) (lf 7674638242969750470664) (lf 11611234445) (lf 11611234445)) (lf 123709085556881) (lf 2023635)) (node (node (lf 46732801122323) (lf 810742497637990444) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 7305604288900155785236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332287348761) (lf 3244315)) (node (node (lf 1279039888305635348) (lf 126456051843126) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926021586976) (lf 7453340383171314171946) (lf 175926021586976) (lf 175926021586976)) (lf 53332287299617) (lf 3539285)) (node (node (lf 88859811120685952419553286) (lf 139652607492186) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 99740291179273090748661770) (lf 130857656139946) (lf 10470121500))) (node (node (node (lf 385055) (lf 810733701544968220) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8781541966586139164680) (lf 11879702699) (lf 11879702699)) (lf 14295916739) (lf 17114783975)) (node (node (lf 954862087519248530) (lf 11543543852) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974220161190) (lf 7969885233938512265236) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 52232909840411) (lf 3309863)) (node (node (lf 1318945) (lf 1144016568390025274) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7969876249829001691198) (lf 1613893) (lf 1613893)) (lf 7181492323) (lf 3490145)) (node (node (lf 3288670247) (lf 139653412798566) (lf 3288670247) (lf 3288670247)) (lf 8634058123378647646346) (lf 132507192090855) (lf 1008926172627337306)))) (node (node (node (node (lf 1597603) (lf 8264898033328603856920) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 5682227753418909384712) (lf 58827831877675) (lf 58827831877675)) (lf 5436465223) (lf 9372026984762097385646)) (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 7305604284502109274124) (lf 132503030849709) (lf 132503030849709)) (lf 117112082825364) (lf 140204310257855)) (node (node (lf 14563942553) (lf 119858847760436) (lf 14563942553) (lf 14563942553)) (node (lf 1532085) (lf 7969885237237047148570) (lf 1532085) (lf 1532085)) (lf 69825498701911) (lf 3473723)) (node (node (lf 123156108083344) (lf 119860995244116) (lf 123156108083344) (lf 123156108083344)) (lf 117661570228418) (lf 135805726941351) (lf 3506547))) (node (node (node (lf 10201727113) (lf 112160387203096) (lf 10201727113) (lf 10201727113)) (node (lf 1417261) (lf 7010501413119470108680) (lf 1417261) (lf 1417261)) (lf 14966972615) (lf 958515)) (node (node (lf 10403094675) (lf 9371783751342576058408) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 7305676342096147333132) (lf 12148170915) (lf 12148170915)) (lf 122609976631495) (lf 3178765)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866551) (lf 8191327234213792120864) (lf 140200551866551) (lf 140200551866551)) (lf 140202699612375) (lf 3244363)) (node (node (lf 55528357437477) (lf 128657222615126) (lf 55528357437477) (lf 55528357437477)) (lf 663621) (lf 925737) (lf 3441023))) (node (node (node (lf 81000834017446539126980612) (lf 9371999915328597213208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 7674701293364533772296) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008921229322190992) (lf 1728691)) (node (node (lf 29139004465157) (lf 8633895976193365557292) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517749035156) (lf 7010483405318030360596) (lf 99517749035156) (lf 99517749035156)) (lf 5973385241) (lf 3375389)) (node (node (lf 88521223397525) (lf 139650191573046) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 7305793452179133595690) (lf 5570601027) (lf 5570601027)) (lf 1585320401054597152) (lf 3490135)) (node (node (lf 100617059377319) (lf 128657893703776) (lf 100617059377319) (lf 100617059377319)) (lf 120410416455883) (lf 1957999) (lf 954862086377865268))) (node (node (node (lf 1187979) (lf 7527091322972686172188) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 5682263784414951669772) (lf 11745452199) (lf 11745452199)) (lf 14430134419) (lf 16577781943)) (node (node (lf 14429905049) (lf 131952938975276) (lf 14429905049) (lf 14429905049)) (node (lf 434217) (lf 6125039693076896153626) (lf 434217) (lf 434217)) (lf 12765696389844702937114) (lf 3309867)) (node (node (lf 18143888220177) (lf 9371999934020294885434) (lf 18143888220177) (lf 18143888220177)) (node (lf 6778691653) (lf 7969903271426765963326) (lf 6778691653) (lf 6778691653)) (lf 15772442819) (lf 3424613)) (node (node (lf 3288670245) (lf 666609718516678668) (lf 3288670245) (lf 3288670245)) (lf 42336231399437) (lf 140203907735783) (lf 1144037459983581280)))) (node (node (node (node (lf 4630585349) (lf 7822230218754297856024) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664867) (lf 5903651732698609958920) (lf 96218878664867) (lf 96218878664867)) (lf 6375989323) (lf 7584210993)) (node (node (lf 11879456909) (lf 128653330300956) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 7010483400919983849484) (lf 132503030833297) (lf 132503030833297)) (lf 52232775721031) (lf 140204243140798)) (node (node (lf 119307280490633) (lf 1053941275965554740) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482909) (lf 8191093047033168429088) (lf 1482909) (lf 1482909)) (lf 69825364451407) (lf 3244351)) (node (node (lf 6644129827) (lf 1144030862041186388) (lf 6644129827) (lf 6644129827)) (lf 1035945575865442498) (lf 1108016365720846502) (lf 3187075))) (node (node (node (lf 221195) (lf 116558433779736) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8191102041038283653128) (lf 26941055082509) (lf 26941055082509)) (lf 6510223437) (lf 1007715)) (node (node (lf 1466515) (lf 117659019165736) (lf 1466515) (lf 1466515)) (node (lf 12282388627) (lf 7969786150348663422988) (lf 12282388627) (lf 12282388627)) (lf 16577716439) (lf 3162383)) (node (node (lf 981886983818403978) (lf 8486457137089800208438) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 139650796044470) (lf 7010555471708161441828) (lf 139650796044470) (lf 139650796044470)) (lf 1144037465621479638) (lf 3490125)) (node (node (lf 95119098552483) (lf 123159932829786) (lf 95119098552483) (lf 95119098552483)) (lf 565257) (lf 13355992209000575549482) (lf 702645114081869848))) (node (node (node (lf 774704907479523466) (lf 92369446043676) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 7674728314962298044424) (lf 4228259887) (lf 4228259887)) (lf 1080987069898653840) (lf 958517)) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986470967) (lf 8191075026037589147668) (lf 7986470967) (lf 7986470967)) (lf 123709622509721) (lf 3211553)) (node (node (lf 10805813389) (lf 116560715481146) (lf 10805813389) (lf 10805813389)) (node (lf 14161584323) (lf 7305793455477668479024) (lf 14161584323) (lf 14161584323)) (lf 123709958062288) (lf 3473755)) (node (node (lf 819750800968704162) (lf 139653010145376) (lf 819750800968704162) (lf 819750800968704162)) (lf 129207314784459) (lf 69826572574799) (lf 12214255623))) (node (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 6272559594774731063308) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 1007723)) (node (node (lf 117659959230610) (lf 102266661453876) (lf 117659959230610) (lf 117659959230610)) (node (lf 1531963) (lf 7305631313796454940698) (lf 1531963) (lf 1531963)) (lf 122610245066907) (lf 3178801)) (node (node (lf 6509830173) (lf 116561923440716) (lf 6509830173) (lf 6509830173)) (node (lf 116561924366530) (lf 8191327250706466537534) (lf 116561924366530) (lf 116561924366530)) (lf 6778806309) (lf 3359083)) (node (node (lf 335881) (lf 738667312957390860) (lf 335881) (lf 335881)) (lf 1495237412451287052) (lf 140203907735727) (lf 15435874315))))) (node (node (node (node (node (lf 548899) (lf 17046790270) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 855771897982861344) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912724033677) (lf 140203773485231)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 3288703017) (lf 7453151215494289850380) (lf 3288703017) (lf 3288703017)) (lf 12544308434414017740820) (lf 69826438225983)) (node (node (lf 1677893641) (lf 8043735278220454035508) (lf 1677893641) (lf 1677893641)) (node (lf 11585104749883086422042) (lf 6494019610548032061466) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 120410617757850) (lf 3506485)) (node (node (lf 123705863938201) (lf 123158993305676) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 8191327254005001420868) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3309935))) (node (node (node (lf 4630814725) (lf 6863008534118911098904) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 7305604282303086018568) (lf 129205167055019) (lf 129205167055019)) (lf 14027448523) (lf 16175186096)) (node (node (lf 11879587985) (lf 94569274638376) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8191075021639542636556) (lf 3691421747) (lf 3691421747)) (lf 119311441748167) (lf 3227907)) (node (node (lf 50029859676187) (lf 128654940913716) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 8191210140623480274976) (lf 8523341883) (lf 8523341883)) (lf 123710025195735) (lf 3522881)) (node (node (lf 11476983971) (lf 139652204838996) (lf 11476983971) (lf 11476983971)) (lf 5973352519) (lf 7584145509) (lf 3441021))) (node (node (node (lf 1400971) (lf 9371927857734559154200) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 7231916385199915925512) (lf 97318390292645) (lf 97318390292645)) (lf 132505178595533) (lf 679987)) (node (node (lf 15944596496403) (lf 128654135607336) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557187621) (lf 5903651739295679725588) (lf 3557187621) (lf 3557187621)) (lf 5973401685) (lf 3326223)) (node (node (lf 18143888236557) (lf 1053942375477182518) (lf 18143888236557) (lf 18143888236557)) (node (lf 516129) (lf 7010555475006696325162) (lf 516129) (lf 516129)) (lf 53332690018385) (lf 3424597)) (node (node (lf 98967590600869) (lf 9371999951612480929882) (lf 98967590600869) (lf 98967590600869)) (lf 1663051) (lf 131407411765419) (lf 810733704162213916))) (node (node (node (lf 647185) (lf 7527082315773431414812) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 7674737322161552801800) (lf 4228243495) (lf 4228243495)) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 810733705035423890) (lf 119858310889516) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819292327) (lf 7969849205141493235732) (lf 12819292327) (lf 12819292327)) (lf 123159866687640) (lf 3211559)) (node (node (lf 4228112411) (lf 123157785346106) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7305793463174249873470) (lf 14161633475) (lf 14161633475)) (lf 1859683) (lf 3375457)) (node (node (lf 2751782949) (lf 17046683748) (lf 2751782949) (lf 2751782949)) (lf 8043708269824413548682) (lf 110621361578709332567638062) (lf 13691347020)))) (node (node (node (node (lf 1597579) (lf 8486204919017992585240) (lf 1597579) (lf 1597579)) (node (lf 96768366002312) (lf 1071961172771455038) (lf 96768366002312) (lf 96768366002312)) (lf 114362968211596) (lf 9372026984762366017710)) (node (node (lf 3288473609) (lf 1008892085149630492) (lf 3288473609) (lf 3288473609)) (node (lf 7583703057) (lf 8781316788803793485836) (lf 7583703057) (lf 7583703057)) (lf 118761551708356) (lf 14093884496544365527102)) (node (node (lf 10268876937) (lf 963869283015376948) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276699) (lf 7231979445490303877146) (lf 105015911276699) (lf 105015911276699)) (lf 53332690034767) (lf 3359035)) (node (node (lf 1008894837687255184) (lf 131955086458956) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127007486173379) (lf 8191327257303536304202) (lf 127007486173379) (lf 127007486173379)) (lf 131407143526567) (lf 3482023))) (node (node (node (lf 1122313) (lf 7822257240352062128152) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 7674566185375712411656) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 13893198023) (lf 974965)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7453223273088327909388) (lf 3959873587) (lf 3959873587)) (lf 135804250415303) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 837769592960401462) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 7674737335355692335136) (lf 69823216705591) (lf 69823216705591)) (lf 140202833862871) (lf 3293511)) (node (node (lf 15235113123) (lf 14362116182) (lf 15235113123) (lf 15235113123)) (lf 5973270537) (lf 925797) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 10201366552) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7969786148149640167432) (lf 97318390243469) (lf 97318390243469)) (lf 132505178579089) (lf 2023603)) (node (node (lf 29139004497941) (lf 8633886968994110799916) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170917) (lf 7969687075554907602964) (lf 12148170917) (lf 12148170917)) (lf 5973401625) (lf 3277083)) (node (node (lf 1279039888305635340) (lf 9371981917422762115126) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 7674701312056231444522) (lf 1597507) (lf 1597507)) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 88859811120685952352403462) (lf 15033204832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 99740291233317385855918090) (lf 130857655943338) (lf 11274616843))) (node (node (node (lf 647199) (lf 8633886960198017777692) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 7674755336560062316552) (lf 11879702695) (lf 11879702695)) (lf 14295916691) (lf 17114783959)) (node (node (lf 954862087519273109) (lf 126455380754476) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 450613) (lf 7969903248337021779988) (lf 450613) (lf 450613)) (lf 50033349713947) (lf 3326247)) (node (node (lf 18144022470681) (lf 126456320278586) (lf 18144022470681) (lf 18144022470681)) (node (lf 5704818755) (lf 7674737351848366751806) (lf 5704818755) (lf 5704818755)) (lf 15772475619) (lf 3514795)) (node (node (lf 2751782921) (lf 131957099724906) (lf 2751782921) (lf 2751782921)) (lf 8634058124478159274122) (lf 140203907735787) (lf 14630871130)))) (node (node (node (node (lf 106663500726410) (lf 92369177608216) (lf 106663500726410) (lf 106663500726410)) (node (lf 90067113590792198824411146) (lf 7453115184498247565320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 5436219409) (lf 10469802012) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 7969687071156861091852) (lf 132503030849705) (lf 132503030849705)) (lf 118761551593620) (lf 140203773386943)) (node (node (lf 14563877001) (lf 9371927873127721943092) (lf 14563877001) (lf 14563877001)) (node (lf 1532077) (lf 7969903251635556663322) (lf 1532077) (lf 1532077)) (lf 69825498701903) (lf 3506491)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 126457663250626) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 11275468937) (lf 8043735262827291246616) (lf 11275468937) (lf 11275468937)) (node (lf 26941055131685) (lf 8191093033839028895752) (lf 26941055131685) (lf 26941055131685)) (lf 16040714439) (lf 974947)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7453250294686092181516) (lf 12148170899) (lf 12148170899)) (lf 14967038163) (lf 3195149)) (node (node (lf 120409073868947) (lf 918834386253217846) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 7010528450110397169700) (lf 140200551866543) (lf 140200551866543)) (lf 140202699612367) (lf 3260747)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 5436383241) (lf 1925227) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7969849198544423469064) (lf 1433647) (lf 1433647)) (lf 1080978823360118928) (lf 135255098540210)) (node (node (lf 46732801187861) (lf 100067101294636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7305631310497920057364) (lf 1499191) (lf 1499191)) (lf 6510288921) (lf 3440925)) (node (node (lf 10805813403) (lf 112162668904506) (lf 10805813403) (lf 10805813403)) (node (lf 5033746499) (lf 7969876238833885413418) (lf 5033746499) (lf 5033746499)) (lf 123710025179345) (lf 3359067)) (node (node (lf 127005338443943) (lf 9371999954911015813216) (lf 127005338443943) (lf 127005338443943)) (lf 129206509478091) (lf 62129856929895) (lf 12080021511))) (node (node (node (lf 1433745) (lf 8633895967397272535068) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 5903624713299868942348) (lf 12819226795) (lf 12819226795)) (lf 14698569923) (lf 16577650871)) (node (node (lf 14429905043) (lf 139649520484396) (lf 14429905043) (lf 14429905043)) (node (lf 434201) (lf 6272613645666841002010) (lf 434201) (lf 434201)) (lf 12765696388194831515674) (lf 3375405)) (node (node (lf 2214830105) (lf 131953878499386) (lf 2214830105) (lf 2214830105)) (node (lf 5704818693) (lf 7969930293024530235454) (lf 5704818693) (lf 5704818693)) (lf 15772442787) (lf 3457381)) (node (node (lf 335909) (lf 666609718919331852) (lf 335909) (lf 335909)) (lf 44535388872717) (lf 132507192058063) (lf 819207)))) (node (node (node (node (lf 1409392645) (lf 8043591147639215128600) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 6051225685288554807304) (lf 129204361732267) (lf 129204361732267)) (lf 7449731147) (lf 62129856716849)) (node (node (lf 14026940557) (lf 9371999917527620468764) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 7305631306099873546252) (lf 132503030800529) (lf 132503030800529)) (lf 65427317923927) (lf 140203706269886)) (node (node (lf 119307817394313) (lf 12080414772) (lf 119307817394313) (lf 119307817394313)) (node (lf 1417373) (lf 7969759139746015428640) (lf 1417373) (lf 1417373)) (lf 105784551419033653416149022) (lf 3277119)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 5436399685) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 352267) (lf 9371900836136794882072) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 7231889363602151653384) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 7583965261) (lf 1007699)) (node (node (lf 1728659) (lf 119858042454056) (lf 1728659) (lf 1728659)) (node (lf 12550824099) (lf 7231979437793722482700) (lf 12550824099) (lf 12550824099)) (lf 16577650887) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 116560447045686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139650796044462) (lf 7305703376888051138596) (lf 139650796044462) (lf 139650796044462)) (lf 1144037465621479630) (lf 3539277)) (node (node (lf 99517145063587) (lf 14630551642) (lf 99517145063587) (lf 99517145063587)) (lf 729169) (lf 13355992209000575352874) (lf 810731505138958360))) (node (node (node (lf 918820095555379338) (lf 7527046286976412385308) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7449485359) (lf 7969876220142187741192) (lf 7449485359) (lf 7449485359)) (lf 1728595) (lf 2023543)) (node (node (lf 117110136283283) (lf 954857685714108460) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 7969732111551181389844) (lf 34638307680295) (lf 34638307680295)) (lf 123709622493337) (lf 3277089)) (node (node (lf 720662262378037388) (lf 117660227125306) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 7674728336952530599984) (lf 15235326147) (lf 15235326147)) (lf 123709958062240) (lf 3490139)) (node (node (lf 1035923583082487970) (lf 15435874404) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 120410416439491) (lf 69826572574767) (lf 12214255627))) (node (node (node (lf 1695919) (lf 9371783744745506291740) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 6493920523659648335884) (lf 16040583343) (lf 16040583343)) (lf 48933972369477) (lf 1007707)) (node (node (lf 14362787992) (lf 9371783757939645825076) (lf 14362787992) (lf 14362787992)) (node (lf 34638576050203) (lf 7453205266386399789082) (lf 34638576050203) (lf 34638576050203)) (lf 122610245001371) (lf 3211569)) (node (node (lf 6509830169) (lf 117661435084876) (lf 6509830169) (lf 6509830169)) (node (lf 13691822274) (lf 7674737355146901635140) (lf 13691822274) (lf 13691822274)) (lf 6778560549) (lf 3391851)) (node (node (lf 97318121824421) (lf 792710508485935116) (lf 97318121824421) (lf 97318121824421)) (lf 1495239061920055308) (lf 140203773485287) (lf 15436177510))))))
set_option maxRecDepth 524288 in
private def p29640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160632c8580839300ac0e440558076015210cc03f043104be01e812e826300f40984051807601421e6c04107990e2e016838a839f00ac0e741cb8056072a0e6c02b03990f2e02083ca879f01041e740538076014a3c2c44107f10b3632e82cc8913196c24444878cb6121a242c65b0909086e01f821a87a301041e846898cf61a22180c681060113de33f84f689e719fc27943078d020c1a182c68106090c0e34083028907196c241468b8cf61a2a347c67b0d1d1dd63cd87928ea71e6c3a9476f8f361dd2394c7a50f41119e3cc846680131e6400446c98f321b22351c79d0d451c9e39487268e331ca438c47098e521c2237dc7290df51b6e39486da8edb1dbc3b6475f8ede1d7a3aac76f0ea91d2e3b7874a8e7b1dbc39e46d98ede1b623c0c78f0f011cee3c7873a8eef1e3c3bb46a78f621a9a3bec7b10ef91c8639087888ecb1c843b247638ec61e1a386c7630e191d863c287608dbf1e1436f46a58f3e1a92371c79f0dc51a0e3d686828f471eac34147a18f461a0a3cbc7a10d051e563d486828f231e9c34146498f2e19223a0c7950c911a9e3c8864888cf1d0423340098d4e0022352c6a500111a8e351800898d300ac6344c518cfe3142346c67b0d192fc60238bf097e7011c5f94beb808e2faa5e2c0a917890f9e02483e680cb010c0324061808601821f4c04907d10fb602483ec8467011c119422b808e08aa116c047045908be023822e974f011c5d34231808e08c202fc04300bd018e02180628277011409d4139808a04e209fc045027d2f5e1b08bd6990705746184c8184fe310263fc10d184d31f62ba80168df31e3c37c4ad98136063202ec09b0086094c02e4aa19542051c0a28a8695432a840a48ad898f7004c1cb4c798a7e150460ec4710a0d1c762f7869e8ddb02a422b46d18da21bb2374c26702ce0bfc60e83310dd21e6438e47398e421ce263bc0b5002d31d60cf81c08de31bc410d4ba9808e2ea2277c4ef1755318e0158c628d87028401a40738d8601ca639c0ab08520202638c465176131be0558c6d8856020235ec6bd00a931ae1ab8c5a9837306c0394c6984c23072633c0ab18c9270e1c489c28e671e7c3994c65808e09b404043eb80920faa631c2db039d0a7614e808098c31a1c29243ef80920fba62fc26f01011b1e363807298bb1a1c1984c5b8b720f42610cc21039522ae19388aa9837306c0e6471f8f0a1c7a614c00900e630a435246f58ec61bd262cc4ad01f51cc639087308da31d8c36846bd8d7a01ca35fc6bf00e5315e139862498ab02741504c538d621ae210bc2ff042d3146232850d09e5313e138833e989b00fc10b4c4b8f661c463d287108d771bd43b186ba849f010c04e824f00b91e36137878c98931ecc3acc7a50eb11b1636280728e8b1e943a24c4783aa0bb2387c1d905d91ab6356870e988b112c315468d8cc614543464c43855e0cbc181415b8136056a620c42d010130fe04c8c308de301cc61486f0987b066c2c581ce98771e6437446b18f321ac261cc7b10e1d1bfe054855b03290a4637886ff05211ade3cf86b68dfb1bf41484bab8c921a0c5d58790986f1a343d7c68317561eba616c03f0056066c61682190dce30d63cf86f09837306c3744c33805630b235ec6bd0f3a1ad2618c04300b91b0636080728e571e643954c2f8862150a616c19b03951bfe3cf86fe984b0124213808098371e64360415b8086056c02e46af806201cc60d86ae8d9f1e1436746e5984a1b92365c79f0d9530ae03986cb18531e7c35f413d808a04f2613c0b301f130963ce86ae983f011c60f4bd580922f52611c2cb004a06ea354c6a90dd91dfe3d987a50efd308637680730d521b1260fc277045d05060228140983b066c0e441418176050237ec0730dfa306e3ce86bc8f1b067c0ee46ab8d561e3260cc43b0811305e0228140982b10d42ae4c138c5a10b430b41ab8bea1a6a0d4c1a90356195a608c12b0299303e33383890941301e3418553180e1e8a391c1a3002d1ab63568722981b154432d84610ed61d1c2424c0b8cca1a32604c54f0e8a301e3d28768980b11a426d8c0381c21242600c67b0d191e4e3c9864897ff113c3154bfd8dae1d1e3cd874697f71d7c3b7871697f31d0c3abc7b10ead2fde25087430e9f1ec43a747038f361c0a5fac011002615e25f9c27704552fc613a822c88bb0f74204445388a601e422e4bef8cb6131c230848297db004c1be4beb8342092c1154bbf86c22efa5f4c049085e0d841f74be7821a2f9605980e697c72f8c53983a914d12f8e1df83ad14cd2f8614886e50f3a1bf25efc079031d2f76050811900692f6e03e801697b31a0c3ba879b0f4d068e0d181a50cad2f5e217839497ab10c41f74bd391ea0c5c4bb4bd18142044c0c64bcf8c4a18b41398bcd887202025e5c0b908f52f26050811f00692f1e05980e8978b1564215845a9787028c10280369783029c1514bbf809210bc1f34bb580920d6c5da4bbd88522eee1ac8396977310a41cb4bb7814a00d25dac401084e0f9a5d9c42907292ec633f83c9175f13c45d6c6830eae2eae3d887a0975309e41174ba7834e08aa5d2c23f17471a0c37c878f0f512e8633f83c909ed2e7e3d887ae973b11b4237801697371a04157832506012e660d3827503c12e5e33f850d08ca13c25cac28b047d2e4e21f8443130d) (ReplayFast.packedGroup 6 0x1d763c0875c9ba7016c442ccf5081520ee6e9883b101a034c442483b819e035c41d4dd3904221b406889089b7b013c6de4dd18bea373e33686989b9b11a46e5c6770cad37262dd877f0d11120632184810b01371e39e87789b8b013c1ffc7950e760ffa6e1c6770981370628884f09b7f15b42dd4dbd82a62ff42434dbb89be34da65ac049008e32d20d5c66d035536e632d82af065e32923fac5690cb22eaa3f8c049008a14123f6c7f50fda14543f847f58a1a146c3fa4db786ae30a26dacd630aa136ce5cf868a9a230124021800f1a211d063a08db18e96120a6d7c37f092936b62ea868a9a230e0420647058eee1c1259ec4d91a552b266888682957308ec11b8ab895532aa411c8b3c95330124021844b08151f2610a87c88fab0124022852b0a091f260238ac90f92051c0a48ad08f932b24021804714fa051454c47c7879213c23e0c46309091efe02480451b511ef63de87c70f7e035c3e047c781a2033c3ea47bd8f7a1f1c06987c89b5715ac10a83c90b8136a623585069b4f11a426d84909b2700640184a059b4e364c3f2800b020201ec19d87e10f9a0abc0248045140a1c64181812b183a1fba502c7bb1b521fbc0958a049b53012402284711b361424403850b0f0d28160228a050d021a0a6d3c7e5064a1f826d2c7810e292b260218047008a2a4457b814b1591368e10a8af69b43340c2de4d9f8f5e1a2a355c7950d5618826cec4dd1b0d366e024804508e214d42844d858092011c6634ca58d02329254ec043008a2a4e54e8a9295f72b9c0a48ac0953b361456a814915392a4e5498afa9b33116c2054d978a2213ca6cac049008a30726c9c31d1b231f8417787da9b1f0124021840a9b1b118c68e4d8b9a36120a6c4c67f0e51361e297855e959717bc3154a939596052c5494d85828a051c5404d8382922a926c0c67b0bc21ca43d98d72994b085465241ad835a06bc32b4d7f8eb21da42a84d7d807e09643624d3b9a760c7c02f4459815611626bdc41f06ae162c1c54d799646051c5874d779a8a0fba6bac26702d61b022a3c5470a4535ce330868a9ae3029c0404d6f886e0e6a6b6c26d048e35ae0d0822a9ad315ac2c04c49989213ca6b3c4370d313596054809b1511314e2cb81e080a3314c0284d638eda1e8a6b0c04704ee02026afc199047631326aec5710cea195a6adc0bb020135662558d57886a0e6a69ec42f1a79355618882770675354e10a85d916a5354623084c50909351e2308d469a9f14546a6c68d1a9715446a4c76d0f71351e262868d090a1d1c3da4d4588e2140a6a1c0b5027135062ec868a9a7f11ac2474d3d86c20e5a69dc09f00c134e628885509a6f11ac2484d3587ba338a27cc51b09f134ce23584949a630c9c18245bf8f2e1df42df4d2f88d2124a696c7950f021702695c469092134a615882d49a4f1df437b4d2587ba141a691c44b0ac9348628585029a3f130c2ae4d1d890a346e3a587a29a330f742804d178db21e8a68ac7690a9d344e1b6848e9a231b6c0a84d0f84ee0cfa686c43b0a9d342e2358500853b0a5414e418983121582684c5fd0bf602040c484510ac1341e2fe8080831306240404d058516090239fc73f0df6090a681c7810f29340661c86d499ff05f40a74cfd8866184267dc46309ed33e6015872f0e561aa43608003039533de021809b01010cc617f833099eb0fac1f7835b081d32ee0548cba99e702a46364cf18ade172a677c53319db11c42804ceb817604e2674c56f0c25339e337869a8dbb014436e818299cb0304159813899c711c4293850099c303e408084ad0241055605a81550271337e09c813d0186140210cc2370332086263ec57718f9164e2c685930cad33762bc865699b709c41514cd98ce21a6266bc36506c6195a378c03f04c60bfc3784cd588d2123a669c5fb0d31334621b8396999f10d41ce4ccd8cde14bc34e4ccb8c0a1a62537c62314dd332618f82a0998f17bc2e74cc586320cfa610c261033600fc01586c10d8a30ec37a8c2099870b6c6344cc18ad2160265fc2650d8132f62758130997715640c94cb984e231ba65bc6150c2632d62b785d0996717c40404cb1814600d2657c0b3020132b62c18396995703ec00983949953060c02986dd8d6e1b72653cc0b07013296648830099470d641ca4ca185d20b8c32b4c9b84b6161c30e85e4979b09fc5e646c9886a326a35cc6c90d71327e2b785a0993b043c01a4c9b89760e6a64cc4350729325e1548300992b0fdc0294c9389760e52648cc390f2d323e1ac84ab0729323600a837e9917068c0e04be184b6161c30e8be10395322616b833a98d731ac19d4c218392308410d4c8783460712642c33d067619bc635c27f0d31318613f808098b719bc34c4c438e4e1a0a61ec27f052310dc040421984b20a4410c4c3797b21602616c7550e81308616b82fd0675306e1ac837e98170d7c1ae86568f6319bc29786988f5b1ebc34447ab8f461ea63b6854e82bb02a422a405d82ba01723d3c0fb0cee0bb235ec03b0d791e960158c208f4300ac60d479f8cf630da374c02b0dd1085e01f82168f3b010462d479b808231aa3ccc42518c11e4e0168c3c8f1f098461647898d02310a3c3c67b181500c601480308b7f19f42df45c18cfa17022dec67d0b7916ee33e85ba89f319fc27c44f58cfe13d2278c67f09e1)) (q (ReplayFast.packedGroup 6 0x3c961bc8f1c9e47109c7884f218ada17842dd4f1d8cfa1e8c6eb873d0baa3c72466c31711993c7e02783fc919b19f41e388cd0cfa196c3d18dd70e7a175448283791e3b3be41fc490181560a82466c65b078e24044668f1b809e3c663d1873d1e2f0dc41fe4f158efe16ea789c0ab18bd3c4621986249cd30a0c7344f0f8ede360a786c43b0c593c2e21980809e1319d471d4f07809e1e8c39e83fc9e0b3b4448547058e0a0b32781c7790ef61c243a58efd9dfa0b32780cecd10e13bfe17789449dfb191c2434efb813e017a77cc43b0c493bc633a8ef109813bde1b485789deb0bbc49d4ef39b863bc607a84e89ddf0bd445b4eed82463512739c4271ce53bae23c81370a053ba621383e89dcf1c1c384874b0d0618fc2434ee5866a3b8e338869c981b14546064ee19a36122276fc0d71a393b76339859a9db70ae46ae4ed98a2a36d276bc361085e0fa25bbcb7716e20e7c5b64ed5923e39644934ed38866185a768c2ef127d3b3e17a88c09d9b0bbc43c4ecb85de250a764c8a905e223e2763c5d51bad3b16331879e9d870bd442e4ec190e224540be85111b693afe13f862a9baf19f42b58dd69d7b19bc32b4ebb822e081a424c17d02ee212275cc50d1b693ade3b78d689d6b198c28d879e9d670fbc213840e9d6305e46b14e478092005c0738e469d5f0bdc4274ead8c72300263bc049091e12441ad8c769d57196448f415582aa157a5fdcbfb060d34563ac8d149d530bd44644ea785ee2162752c2f710a53a8e23980169d43122424182cb09013a7e33283290d153a760ec859e9d370da41f74e93866a3a4a74cc43b0ac13a4e33886a09c8710cc13c8e929a5b34b431886330b821d7427b4d2d8f2e34b43ab8e429d2f19b42d24e958cea0bb2749c233002a0fba748c6510c961302747c0bb02753a3632384849d1727c44e2867b17593a266ee83ee9d0f15a470c4e8582fa054a741cd1702a53a0668d8486975b2eb473e4e7f82fa301a42ac2f710a9204e06b80d3102539f62318dc09cf7120c250839f0a9d2f2e5e586569cf3005c1608cfb88ea195a5fcc46319f62fe42414e7793aa14444e24e7585ea231a3b3c7570ecd39ce219862a9887310c1a64e718ada199c3534e6f864e25aa6a6c515098a0c9c0be8d4c9cdb0dd45f74e6b872a1692734c43b0c55385626280d702fa38546a84e6785de2522732c2ef12a1398e45080d71349398632d890a9cbf176c6b94d2d8cfa34b272ec17d1ac5396e1ba8d689cb319647294e5782fa053272ac1a704ea08ca56acad3068a2b52729c67d0ad634b2564c65b01ae2b22728c4c5122116fe33e85be957319ec33e89288dbb021c36e46f182ce1bc2517c087145d2aa655c8aa89aeb00ac6ba4e4f885615022a3c4170a8d0cc6131833097c307b45f045a38762168a703c3b11c0d377e0b48dde992b022c64a4e4d84e235c227cc46509f1085e13182168f3b107c3ce479b88361e6a3ccc16b0f311e4e132879280a7007c029458d8cde1632629c27d18a5392e19487869a77027c69d4e1384ee384a5d3c275174d39261f583e908d6391e1ad84949c8b0dfc2474bdf822a2f7a721c64309ed390621c82790101323e21a8c8e9c7f19743408794848706e41214e3d826a38a2120cba3048138ee15c82ec9907026c64146e58ca616820e6c1cd0dca00c23c6c1ff0f1932be07f8caf024138e604f80629c6f10cc13c85c70c2138d60cb81e70391073e0cd81ce9c6714d46a24d8386f235a257dcafb16212a5e54b8d83160138c6333866313d938be05580a70ac531c628d8c709c0b16bc5f1c5ab13bd13f65f183b11c09014600c80508187030c27e4e2d8132017a715c0b3021e03a2430c85f10c60de44304e2988d6140a713c657181638962b980169c470d645d94bf1834e2fc2710c26705b61e82028c08500a200c266cc33f19b20cea70fc57507b6172a664c0a71992063270ec59f0b360bac33981008c1f067c0f0460d8c1a01fc3074e1b899213344cb4e19854e2eaa6f5c58b1bd5385e23184829c2b1d143b48554945f007c51741e5832e07926b1cd630aa9384e1858bea989b313437a8d7c952f052c0a28a969c23137c0c64ca9877a0f0c5bf40538296021c0294a2f829632a206cc01f010e0362516c469092928ae5158a2f073e28b22d1c3a90b45383e10a8b9a9c1b176c1948d729c170c6409d4e09875a0ee452c4e07877a0f145c04df383361e92619c26118652cae1098b9a83cb07946f94b2996520eac5954e0587860f145c545a3874629722cfc5a30c96167a54fc0190d5d03660a580d8952b2a5457e8149153d2a560a581451529380e323863b09411ae61ee85ca81b3014c35c80d89c0311846074dff88c2120a674c5a119d2168a075c0e9063a03aa3d4cc010f521ee26fec7270f7537ee60484829bf3070c6fbc31b038130b63338c2d181d37d62e385c90b3537ce12d87a49be3194432a81b09bdf08cc18b822c9bdb065c6f5c269039537a65ed83969bcf15bc2e94de586b60f9a6f1c6710d3513f627e8c169bc30c646184ddf89da04c262ec16b04d631726eec4731bb70da432b41cf84c2073a677c3d519dd376617c82f7115105660ac8d429b0f10cc2e1836907d1163629787b1199a136459e8d870aba31fc17184690982123c5de858d0cad375e3ca87810b75375638b875f09e5) (ReplayFast.packedGroup 6 0x153432e867d17d20f1c4ca89a7132e144442a87a30f2e267c3af8b9f172e3704725899308be3bc449f492985720c4a48ec6411335244e320890a90ab3c843bf8e688c8315343208dd11dca2154493865b13c227a44a889c50ad219a433f84631c3123ce4ea89b5172e271244fcdb10ef121ae23184611351215642a854d0c82244c7738ee50cb60f1c19b85d51ca50cde1f7835b00921a7c19b8081089e18ac04e840e90ab247c32d83c710aa3b1c320891300920f1c34f83370102113c48e485592260f1c223891c8c83190443588f30a9a20ec42a883b138a118c33d865b124e22742b081870f461574429874b0986034c24248559252227c2b0818710a923ce435854d11e53b9e2238f1091e70f1c4f889c511e627522bdc57b175523ce33d88f29da70de46934ed189a20dd4241486b8a9a21ac41d83171da120ee213883a9da315847888e8b990633d2734c5e10cc21a2255cc4631a4d271e0ec8f0890d719042a683c7138e21ac7348ab89cf70b245d54e698cfa196c3cb87571cfa0c6444a4bad8f221dbc164848117552ae65f483c70cb639a46eb88d50baa17844e082ef0b3e07644a1486b922a19f4479831910d5271e18c88a491e7196c5d648d585ea22fa41dc44b07d5190641d854d062e249c06b88f30cf6196c1e388f113c2271432084630f223a2c4c6874713aa235424248f38cb6271c4f188f30cfe06e449ec7910e061d1c1ba8efc9273013c0a9483b92260c5c41d80d70cfa196c2a683c7157224f4225855d098639ec6eb87910baa1dbc3a38937127139ee33e865b1b1a26fa49ec0d70cfa196c1e38e7b1bae1e442ea8747127a24e273dc3c71cd319f432d89cf175a26fa55cc913062e20ec4f3867d0cb60f1c55c493d83720dd449e4919813630c2489c54d121f3c8c1f5486181a2209241dc54d10762182437cc571da520ee33e865b078e1e443cb87470eae20ec6eb85d50c4a112c33e886e9077050c489892108c639f427889190a36112c487855d0986137441d84848c83035c320493d81ae3c0c6b448ad8cfa233a43ac5150d1115362a683d510ea376c2fe8e691cf6374477282ef009224f4040844f0b5a18b414f88ac9d1b193434e4e7b921639a643a8e7b1cd2249a73dce7b1bb617547728dd1078e19f432d87950f020bbc2dd856d129939ee6e88ddb0baa0f1c33e865b0f2a1e042dd856d124939a67728e64926f06e449b4e539bae399a6edc69f0d321934186850293470a7c316491d8cb6247c48e8dd691c716a4492487590ea238c18c888691c721d42a6831711c6112c1e3890b134223844cd81b90ad624dc3b9877d123a16ea4ccc43b1ac5238e1e383170a9a21d447189991215217e2ea885e9333268432e899911c219ec3ca8777133606e41dc8d6893332684470865d0cf61e543bb899b132e06e40be8d69076a358a471c90d1346238c4ce89990cba19f40dc87950eee35a449b843b0772397262bcc570c59371e0bf8d629b171db43aa874b0cc6118428a8e7a9b07029c3164d278cb6362a43ac8751a4e0c6444e4d2790ea0c5c693831910e221940dc867d0cb61e543bb8e5a9a4f0c6444b49378ad635a41b6840f0c4a18b402585d5050616ec693824490eb153443a89371b06112c2ae89e105ee196c4f888530cf613743c889b50e8e39b26c1c0d70cb627c44ea867b02fa1e4434187470db635440a68eed1369347e74682cc926f19f418b854d10ea196c1e38ab9126e399a564c44b0ac124de1e389370cfa196c55cc7910e8e1dbc6eb85d501ae24e40dc8e5a928f0dd4243493986ea12242688625089623aa49bc0d70cfa196c1ea8049078e1e4434187950e8e1b6c3c082f513ce3c8446189df126e076433a844b0c5a38ec7268560926f273c6a88e571dda26ba46ac44b1a3d21d643a892691a7112c2ae486f8baa3be44374877853e0a5c040487595720f1c48f865b1bae1754312843b089621be32d891b02fa13446b1486788961892431c17d19fe08e41a6454d8a9a218c433886d9dca3b42433c90b10c7153418c8ee510c6219c43682ef10ed21b61e38ee50632225c79382ef10e9219e32d8319078e219c4378f2510d9218e2a68ee5062e218c46988d492470ff46e3858091ab035c1e38923126e0bbc46a8641809e190249bc2ef1271248e177894691a70c5c2a688631dca0f1c469491d8baa1892469c67d0cb61e8c39e88d31e4e3bd2469c91d11a6013c78b48d385de234a48ec2ef126d218e6e88861123a16a44914861878e2414793891e8a9b0c642a688870a9a26842a68317121619741e3867d11c21e8c39e86830df6266c0dc8dd70baa25f402783fb1cd2091242fc2830c51153618c854d113a0c5c18c854d10be19f41e38881119e225a42fc65b078e217c43188611e39233e1bc865b0f461e44729873d0ede0ff411d8d828a9b0c5c2a688cf01ae196c1e388f1131a013c32089e30cf63c62320c65b03720de477383fd059a1cec320879492070d9c6ed48cf8cb60f1c55c89031e36233a466c8f71e4223ba2a6c8cd062e3ca432d867d0f461d2c39e86830db6035c1e38f2b009e3c9c56483fb02a6048c21d816d0a06158422f84850a9a273a795c65b0cfa1e543c086830e123b5c1e389911e4226240dc8dd7059a17541538625084e0fa41b4898b127619d42cd4f29878e23744768f278cb6))) (q (q (ReplayFast.packedGroup 6 0x119428d8c4918013cee32d879e9e73142c3cf4d4b9a963002467c3c9119d3cde2208d629e6b0db42c04dfd9bfa0d324dcc9cb18a226e2799c6630f59128e17b884682a305442514f318866240c1f74da9826a36a2797c3c907f13c3e78787909e5b01e42a04f2b8cfa1e8a22cc459015601fc1514ebd88e63af260cc3c718311aae14586aa9b6736cc3a14f2988e6195a793c42707d53c961a3879e9e471d5c2794c0986e210f42688c091c2d3c8621e89fc9e3b0dc46934f198bb23a7a78bc67b0cfa27c2788c7290f661a3a784c43107d13be61b88bee9de319f43944eed8876142c2a74749868e36d2241c463079213441b8843d09060fe439d87489dd7118c2794d9788c6365a773c4d51d813b56332868a9d8f246c268890a9b830bbc6e04ec1909a134441e4eb385ea205a74ec4310a813666021804900ea01f46cc4e8788c2349a732ce8709a2399270dce8709a220f470d89929d0f3a1c4cb4e8b872a167a743c4c71359399626589929a2b31442868d149c8f208c17988f89b7f123c6df84949c7b16ac4924dc78b42166c0eb861285830afc16080169b870bbc17b882a9b830bd44574d839d66103263bc07f0a7530361ad83e89573132c6da49fd89ae371a387c6750e1d275e0ed89858b421674479c437072923a62ec85bb0c6e1a2a41dc67f15711d6e220804f07f515362628c0c87db013c4fe430986b60fb20a8c7530eb503562a681511076035449380d502a219744748dd11dca0c244da89c513c227a44a884650cd619fc74343098cde334c18448e981aa15340a8831913e219745f483c70cf6271444e89d50a2205f46da82ef0f2e130c4a8875711e611a46e1489382fa15420a8c54d02a211ac2818eeb1c7a360c63b415181aa249c2a68e3d01aa37040a88ee5062e37442358503024627844c6889d13aa23c44f48951037221542b482a712261b5a0a8c3170a9a035471e846b0a06048c6e0865d078e05444c689f1113a23c433d8e4682a3275c4c2889311d219ec0a84dc181aa15341ec8eeb0092005c15f892708d637044668e649b8327842d489e8972f0a5c103490f88ca13c219bc1b91abd03562a680d510760cda320c2f710890cde06a890f01aa19f41e38337122a246c3208eab123e1e5c6eb87570baa2e5c34c866f1221190619b891b01aa19f418c8915125a14445f483c71d563b04394879709861ecc3ab8e4b172e13c447c891108be370a19bc0d50c820f1c7728e670cba0cda320c3190c8136fe07084e6919b19d42b986568c83153406a8dc1062e19741e38dd70baa19042368dbf07dd19061e3865d1bae175433e87970eae1ca43b48641119a100431248cd878e123c24a8ecb1dfe2e5c74584c30876109c1f7801301ce136c2a78511137519061e3865d1bae175433e87950f021e443b78be90c820db46b481b9036e233474e88a68c830ae424784c30c823a2e207862b1ca7027461846418cfa1e5c3ab87950f020f1c21d842707de0da46ae8dcd0c8239744468b971111377628d85111359370632e80d517d219f41e389bf13ce273c44b851102fa1ca43cb8db50f661d5c2618e4b1b822e5c4a4845f1b8626ba19bcdd70baa0cdc6dfc4470c4936c6194879e96ff10f42a7483b86320c5c41d4937877e0ee41d68b7e86130fbc34e83091bb920ee41d8561126e3a2a6afc79112271c0c3b782cd12261602491c46b1b6121560278cfe8d77345c72b40d58a9a38f418b846b1dd6140c729865d0cfa0f1c6df88551b06035444a886503721e446eb85a90b661dbc2ea889b10ba0bbc6b4887906da0ee41da81d9091e358c2cf817f17ae136c40840d5878e38f423585031b060fc432e81230cfa0bf406a88eb03721e4435d876f1d8e123a35dc65d078e375c2ea85a90b660bbc4e988c1128a07642cf84b117ad035632e867d0f221e8c6eb8e590ede1b641328cff1cae031406a8491092a130c1b68e5d1ad2022c0dc8d5f0d76015242acdbf0a9a38f418b846b1dd6140c729865d0cfa2154440886503721e443b783731ad1218e0bf881090ab15342358e3d1dd6140c63b8dbf0ad60c5c72983c710aa23ac4c381b9009e0dcc49148558cba11ac28181230cfa21543d187291bae396477286d90e4a175434f832310c6376e17788d69b7f153471e831708d63bac2818e530cba19f41e388ed1daa36fc225855d09be3aba6dfce3d112e19742358503024619f44e787a30f2e05f436c877d1cae0314067849110da130c6da851513ce37446ed89df0baa36fa76ac897024631dc4c48e47139d394e091867d078e3aac4688e531daa360e22585611b06157276ac871123e3aac33e891b0f221e8c76a817d0ede1b640a6814f018a08ec24a8ec786da35a2729c871024631dc482891b1c8f013c3d186d919fd386633986569b07137c6c1818c9b63123c1ad837e82a31e8c02786d90e7a054263bc93707d2005472384df18ed24de03c8427123b1584708855c82a30ff40a8891386da031424a48558cfa19743d1876d0db21e443b7817d1cae03140678491092a130c1b68e5d0aa2215428a886d059635a2436c84f09b626ba42ac43d132119064ee8f2113a51536320854d13411dfe2f08f210efe35ca2a6c9130a9a1904436454d923a153442a883b122636c432e867d0c820f1c3ca83170eee24dc4704db19e220faa42ac6411226) (ReplayFast.packedGroup 6 0x37fc2308bf6a12f0cbc15783008f8f11943e34fef8ade3fba84ac44b0811424e2f68cf0a12326cc42884c9133d32760528c9c9f3b19347ce47b784f208ca318c67d0f6e1e042dd88e90c621eba3dbc7b70f2a18bc345508f88520e6a696c67d1a59423628183e6a1171574054855ea113196c3944acd959a2a1264fc613193e185256bca8b159e051c56d4acd95ae051c5665087a10e230c2d788c8a10f16d42d989e4a10b1fec3e981b90fb5420e007837ea103180c11285cca0ff06b4115507d8622337a83dca6b09da299283cc4311bc941de1af837ea0eb06b45f95073817e0402606c427181941c64488138a0df0abc181489180260dfa161c01500260b0c605480f912205fc4074275834e09d40ee506d817603ea835c42f06c20e72834c203006d419e1ad8f08a0cb109420c854ea0c710942f550618a56140a82fc0b301f941760eb8080a0b715c41c885a086d31944281850706d23c2282cc43107cd415e33d8d9ea0ab15bc2ce5053881e116c1eb840ca0a30abc67f83250daa413e61c830299db14d46764eb18d023ac2826c94d05de2492636c0a518d9412e0588161025d06be117822b035e172a201c09f0806017a824c5ef0c4d411e2f785cca08b0f1c2e5504382563142820c2a9060540fe3888302a07b1c44180503b8d020aa4353433182ce0cc2721c5c71c85259633d896492eb19ec4ba4eab8cba3aaa277c67f09dd40e632c8728a06f1a0477050358a5e1582819c17717f940c6336860b0d3540be0719028a05b00cc040502b81523102814c4df0921409e3408728a04b0a0c313502385160d32683c5fb1a0d0f561ea850097fb118c068848517fa3042810c2731ae1407e2958560a03b14443c3501b8b9a2e9c2d25019808601242065017808a01242834a699c0e29a452f50159f5a3eda3f8c045009231e43f8501385de1f8276ec3930bee3b72808c27d0c4d403e3e282f70fb5403633a81d91309026604c8060a01726ec26389a69f233e445ad834b164940260e881b08b2b165432b500788c6121a802c50b0abd400e08e820e904f0c9c41350018cea16827ffc033041d3ff6235846f182d3b9e6ee8ee713793ca633b8f289ff710f47fcc5150f553fde070818709be157c0af80c309213fd665289b49ddf3bbc4824ff385623572698c2151a6108fe10a823e9fe3149c6a2477f87921dfa4bac6810cfa25d24b2c67f0d0225927f7c5ed0b993fb631d8c009fd71a344884cfb8ce633ea5a3cba71ef52ace21e8d6295532aa45a38ab3047a2cda7eac0491fa93fa619383029fcf30747278504854301d403d82a09ef7167c7bd8bd69f0b04cc7c24fe584da08ba6e5c4711b953a2e7bd8e8a9fc709b413985cc9fc309b41154fdf842a0c027eecfbd04e20a8264ac02319293f6e0d082309fb302ec07c4fd78baa189a7eac35b002d39ce73983e69fa701fc1154fd19f7623427e7c36707cd3e5e60087871f2d3f3632885069cc319747304f739c623dca74ec5031d3a141a7dcc27f0c2d2d867dc88f696bf25ec1928954949b29345af83a516c129a61d18a689f973c242834faf8c5a3ebc3134fc98cea3eb432b4fc79f66195a45ac77d0b7922c64588325116922ae19488aa9f8b0c9c1548ca49f870bd445e4fc1864e25727dfc0bf0cad3ef603b833e9dc3196c7704fbb91fa08544934fb993e208544bd4fb78cee33ea7dac5d10be608aa7d9c2b5056e005a7d6c2bb1f5912ce47584d111c112a625984a90cad3ec603b80790c2d3ebe21684549f5b0af400b4fab885611527d4c42b0c513e9e68782ec9f4b10f42aa4ee78a2a26a2760cee71d82135c4cb4fa392e617844b74ecf9d9e246a7d0c92d05ea232a23ac67708ea0af432b4d738d1e35cc4e0851113a53e7e17789349f3b19541764f9b934e13444ee4f99830e158a7cbc66112993e564b18b9b12853e4e01a82069f230d141a38b209ee30c9c1804eb3864a20ca6eccf711bb23aca7c7cf8f05e20bcc40b4f8f90560be44574f8d91720bd44854f8b86520c9c49a40b7816e02e432b4f89857a0bb20c2c18501013e1e45c84c711791bc60cd86f09f0710f47c14f8588f2140a7c1c37109a22e12764cdc11d913e0623b83e89ef30f1c2054f779ef213547bb4f7f934a215c26489b699eb102c67a83d317a93df62318f229ef719cc2ce4f799326133c41e4f77898e21027bac4490a853dce33089b29ee337644114f6f91de06e44924e759cea249a753cea712593db60dc81b7114d3dae2d7892a9ed300d41074f678b5227aa7b2c52f1ba13d8e47a81b912553d8617b890a9ebf1ed46004f239e461e5a624c6630cca25020a8c46502a11a26331851b08ca31243444f5d80f2150a72fc3290f5e397a684cd090d312e86231846513251116226844501011d763ae8ba08e0b06e43828d68866f196419b44f58b761d7427a4f5b8ca211b44c24f5985ee21327abc6730cae38962b88e249eab233400b4f5386f612527a8c37f1e9f00540e04e478c8e13ca6e1cdc31c8d190632089149e9b06fc00b4f4b925a0bbc4aa4f4988e6357216eceff12350b663948725069a0b6416e8baa9e8f17d46e88627197218927a2cef512093d0e7658914989b09646264097812e187c12f86fc9e8306e44724f0f8cb219f478741518cd6054279fc7771ad105460a884f2919f19f44674f3d8cc6)) (q (ReplayFast.packedGroup 6 0x289c4038511072a136c69580f501c61f8475586651b610ff6045802f0fd20ff43e887f11446289e045802f00fa003c1cb8dd11b31288e40087e70fe601f400784830fde366c1ca47f1a1a60ff43e8880101161fcc01787fb0fe2288c3fd87e90092003c02384ab070213441ba8b8916ae16e45c14a2380fa003c1ca47f1a0f60ff23e8cd850ff620142d387ff0bfe00e21fec02f07fa003c005800d038615bc6f443fd81160ff437bc07d0fe10ff640087e90fde118c3f988070a22196c024804317621f9c205901908760db42688dfa811700bc03e800f008a022c37b87ee811700bc8698a6501161f4c3e88a990fce011c7f7880107920ff23e8ca990fce011c7f788010fca085451187ef07921f443f2807b0092011c403833f064e2d32511c049008a1efc3ea8ff10a0a1fa440387eb0a16196c1938ec48def3fc41ca43fd862a0c643ed87cd0cba013c795873d07f60ed41fe408b94ca2a643f3804721a63fbc400867d005e012402287d1100e022c2ea86f70f7e3fc428287e90fd6142c32d8f328def1fbc1e486f681172994313829b01151f4603e800f0bea1ec41ca46f78baa1fec2d8c6591bad00be01790d2807301240238de6805f00e401787d10b621bdc18a8a04916b085484b8c4b1d3d1bde18a87e503b20c6c2cf9001041e08343e985d50ace15bc14181b3100208fc10a88b50ded16c66c880390fa200bc5328a2305361fec2d88a2583b2083a511cd9100721f44017800d21a607640e2820c944330e45cd4a1f876232a250cc17715a6285e54d814915f11fb620d8db68fa300e40fe87d08f5f04940948c288e5f1cbc3e841f1952a2b320dbc043008e2aa201cc039036e07c2372c07b067507c63fd85a90ffe07c42d788050dca1ebc2fa859f0406189a3d7c07b06811b960238fef0fc2010c0d5880706521b94101820104aa2aa43e946e5900219f432c859f0baa1ebc74f41f183e21f421e5c64f0dc907c617887e0836f00e41e587fb03e21fb440285a70ffe19d40ec81b68fdb1fec02387ed1fde16c250ac4d30fd11fb601c83cb03e2201c03e807b008e011440087ed12521f941938a1506361f4c10a8a1703b21ffc30b85e116a5285e15880430016011418e87a70f9a2f440878a92942b011402389290fca010c0068a15038a081418f862d0f9a2f4464e8a92942b010c0238a150536095250ac0470fa6421410a8b368fdb201c3fd807d00f60124021800d008a0cfc66283150f9a0c5c3e99085038a1fb450a87e71532102c3f98c791fce2edc0be8b1d01ea3b9a50ac0490086013c5578f0f079229ac3f447ed8f9a1fec03a8043001e064c54c87e706fe013c1b98aaa8e5f0bd43ed45b18b521ffa1e5c7fb21a21ffc0f881d920f6167a0f8c075006d00e601c90d28387012402385d0836f01f403d8ce8811729b43fd4039807206dc2d8807d001e022c25b84ad1b2a14fc3fd81f11c8a070a0c1c147030507c654c8cb683871fa43fd8a27001e0e0c3f38379075a297a045c07d0092002c02281010a860b9c7e69000807306dc2d88049008e011401c8a231486291427683ca807306dc2d88049008601141e58039142e28542768a18807316c40db8a2700f6012402281c3145229c421081690682160c03e807b009200e416b867505ce167c64f8a3b03e209843d08089011629bc52541c38b6206dc1e58a270016070c1e4872f02020b9c800856f10011cbe39783cb80f60d04024804505ce400432885090fdd070e5138357083606dc2c1800b03861fb41e587350e5630ec1c584990746040416b82e7039e28e23f6c045074628942768a608e5f0d5c20d858300f6011424c872f0715070e0e184eb036e16c42c18a2700f6003c022837f0fda1cbe39786a9143e0d023f6c3570836160c03e807b0092010c005838b0932040433a82e70b3e327c54c87ed081628f431181f1041e1f4250fc2d705ce073c51084ed1479070e0078a6b070106de0db87db062a28143fd867521aa29b20dbc7fb008e003402282c5202619d449490d50fca1f440e181b7146a287c17f8a328b6316c485150d583b2168432982eca14706ac532ccb70ff516c603d8a650fb60c5419d87fb0b6217d42cf81d914db16cc3e845b180f601d440285b10fa2076418d82a3041d29963fd82ef0fc241ec2cf81d905ea1f42520c66d0ade428a513d0d30ff6011c520804914ca32d440085b914da289c83dc5f5196f16bc4024a27808e29040248a650b7229b43fd807d00f6289c65b8a990fce41ec1b98a58a1a71ffc868c5a90ff541ee00787e707060f24535c7bf0fdd289e403807d009201143f98c79008a289c0248a6b20f614543f787eb08e2142279ac45f0c863cd424a50cf802611dc866c1390a0d432e1bd83d90819316e29a8c5aa19316945eb85caa18f13fc29d405f880e017a862cd070f61430e29c8cd2a177114485d50c1910e034c43850bf8bfa189a810d0210c4942f62fc8626a177062c2b244f5879213d2183c2a9042a0c1a85cc6650cf60cbc6cf50b78ade173285ac56f0bfe1732859c4ab17ad42c61b384fb07dd42be7df8dcd01f542b619a89c6a15711ac24890a99a86141a853c323060142960d6822ca14717fc2cd50a1818a34aa80ad015002d408621c9020a13f10e42188cf0a13b19b42ff859ca13700a4047825900e5426626f849697ef) (ReplayFast.packedGroup 6 0x2a047098a8904c229f41348a8f0026004411985c50676343c15e8fb70bfe33a464f400994f6099c540825700120cfc1308a7d04ce006e1858a80801309a45478433150e10dc542835708722a347098a8904c229f412d8a7f04ce2a04038806d00d601a412b80af00221a14302822d0466091c17e831114f229d40cb84ed1bbe1b3436980090eca006c2908a130a96375a709c269151e10b430e4dfb8d32192c2e54df98866170c6bb4df387822a2a6f4c43704e600bc5a64a6594ca2a126f3c3a7150931061398c408dff045437f4db18406167a1d6c6c314ee00bc1d68de714fd0eb66d8842b014a0eb45458557204a116a6d8c42b014a00bc1d68a8b0aae116c68384ad0a810eb66d883ac9bcf32e459b4db19b620d8c00986c314ee1b2425d81011aba0d1c1718a809b6310d4649409587862a22048c091012a36c26ebc6c314ed31e654483ab18f2284a6dbc62308b532f611983ef05fa32f2047c093011e36c653b86c3142536465418bbd1509363e3618a6099e70f14545472d8ec21cb264dc423084a107c5428a8d21662a1a1a4c34914ed30f67db839486930d2453f4523805e02046b0825704f609c453e8a7b14fe066c61e81cb0dde1c841e18c9b151216e42918a8699d310dc1ce4cc5805e095c6398a85195232de1d88a129953028c8344c9f87562a1264ec6c3149531e63618afe875b0eb454246c382261b0a633c3bd072e0d645414c3d805e16242c38a85187a2a3a62cc2ff026117a6547861f00fe0e442f44c4b83c607ac01b8a12981b0f045094be18b2e2e0a5e4c2e702022e2e05e8fbe97132aac53b4b8387622a125afc5070a852d4e2db8232969b028c0404b37868e2a0220bc0ab15ba2a22050c4171426104407a80a1151210545428b1d99462b761db8a828143105c509806700e2104407a8103039a2a1421080a11519073616b8ca3211e0e5454185830cea335c00e82e514f607bc0e640a181e202845408aff15ba2c0e1d78a8a8c3b096c1308a7f18ce29f2050c0f50822106c2108423150e2a3454780490d2e2f342a085570141105e07a8113082e2a2457f8a8105c60ba45818a850846187413f8a8e9607335c5d9441781ea105a050c0f5014204840528a89082f10542098a8517ae2a1a050cd65014e105420b841914fe2a1454680a1151d2bfe1a38a7695bb045462c4ad79816005a569c16114ea045c256906c95572aac6b24a6194c229da30ec4210c3a2a32566caab15112b1e17e8342956f09745404aaf833e37e2555c3ab074e284c5e48a8a955310c48584aa780561b1c3d28739000e0f42550c42f0b3d2a6e01f8df2952f02941d68a95806a045c5454a718802303230ec41b082a2a1c544804918d9000e30e858703da096c0f2803f007a000c53e8a7517c2072c1888277046a1bbc11787210b6e17920f2c25b0f4a07940cd8a791c2629f2291c361085e18742c385d503da096c6b08a7d18661bbc39085e50b6e3b5c2008a83077a148c50940a1886a00bc5388cf301022a240508a918786284a538c27f14df0d145404a6d8632305a535ca6b01fe12b454583a7075e2a245db8a1294d70ec45098a65822e0eb45454a61869629fa0f3cbc303ce29e2525c34b14ed17a61358419072a0e5c24c84bb0962160c5468a8b0d0e05ac2f485470ec21e0a291ca8f17662ee424c84bb0962160c5468a8b084a292c540826b0d0e05ac2f487830ec2148c2a2854914ee34ac0898ec094972a3c05284291ac229f41328bb309762a3421284b115162ee42c1802f010209ec1388a7b1d1629fc0cd856f03da072c37787210bca16e45438ed708020ee45414a45805e186c30e8a8914fe09c46394a438922300c6a14a3d8102341c7d48cd294770a7c3168a39814a08424b0c67d12c128d641a82f7120925c61578ca4929f25c4192894e9297252c192896c925f0ca4193892e92630ca41938930946712bc2538656905b3acc413c827105920fe7c58b5e9027204c41f4a29897e195a4b0c67f0d022582439c53119a5218607a84e090b70d6c1c048158bda4152409c81310c221ca404c80902fe05dc42d4809902a05f4404453f8a7e1bdc04040c1818204e2513cfe30be6189a344c12b0d11288e1c0835b081528561da8b8a8fe305f460847e388d238623e8c17d1f4912ae157832519490ff603a8192832b013c06b8152831f070c328901681cf08540248043008e01140278ab715220f2409587e281172a5c56b402f805e022c1fe80e70fde063c075c7c50fe61efc3f484d300ea002c0ca817f01d6010c022815f15b603443e6418f8f7e012402284e3094e12ac28440e781ce1f3418e83fd201d039e27583fd0f8a022c3f9807d00ea010c0058045028605e40c780e710021f44403853f0a222a9c581814902561fc456e40e787fa1f1404587f302f201d40a1818f005e011c0228a1515ee039c18a87e5042a0c6c3e940e782861f1400580450fb6039c0678ac6942b1f143f9817900ea050c0c78a2309d601f400584ed02561f9418a87db01ce033c56e853b095634ac50a8ada9447050c02480430016011457f812b15421fc63f2831501cd0ff63f883fd005e01f4007839508d2136c72247f181161fcc1fe87bf0fde19fc017807d1b1e10ec3f8850b0a7612ac6028d2b0f9a038c7558e7e8fe30ff404587f30f7e1fbc017807d001e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1e883cf06a60fc41bf8a82825f10440578011086e10e42198a85151a2a1c2768ddf06ae091a033c06d14f600ac05d8a75007a0024057801102ce019c0bd81dd0d9e0b7c2088437087210cc3638a85151a2a1c39c84ed1bbe0d5c17f812f07a10b7e0ee86cf00ce05ec05d8a7502ce01b453d803d017e02f4004800b00220b7c2c18593150a0cc41a48a7d1bde0b842db85c7151a2a1c21084ed154d0d260b38009015e004c0cd82ff153630cc098841b0dce13ac5438c3507de16dc10d433183da07cc53f8b4d14250b866f785c50b8e195c283852085bf002c04081dd0d9e019c0bd80bb14ea059c0368a7b017e02f405780130022085c25f82df150e0e1c6f78bd514fa13ac62c42df8026019c25f825f150a05ec05d8a75007a00240b3806d14f600ac05e80bf0016020410b86c70e72077438f86cf015e00444fa8357069237bc30b8a7d0d0a1a4417f83310cae04c417082df0ace13ba1a4c02b0b6e0f4427585210cae17141a445218d2212f42a144bf80ce05ec05d8a75007a00240b3806d14f600ac00980bd017e002c04082170d8e1ce40ee86cf015e00445468521150e13b46ef82ff14fa37bc2e285b70cae0f441ab8a85097e33a2290ca75070e127628183ee870f00ac2db85c706931bc453e4217842e2a34210841d150a2a1c133cce91bf228a210bc25f150a1054544821708362a1a10bc217089e11447848d870bde195c25e854084bf12ec67441dd80ce05ec05d8a7502ce01b453d802b007a02fc05e8009002601cc0ee8a8d04be10542098a85150e12ec2c9906a84bf004c05e80bf00ce02ec53a8167007a00240368a7b005605ec039800b082202040ee8a8d151235946378348842f184430a85c30d22195a0eec421150a164c668417b8016020c0488081085a2a22033c0bb14ea059c0368a7b001202bc0058011151e0774041809101022a24214842b084e2a145468a870b161a1c2768217093a2a2c03387830e6e418c3cd812f8b6e37bc53e406781222a242158a8d084e2a1c27680670d9e1d840978521028615140bd8bdf14ed085e6bd872d0f31077654780bb14ea059c0368a7b005600f4004821704be1b1403986c10d521d8439581dd0932099c542858b0716001c6314267893202ec53a8167002612ec2588a8d15161a1c2a38bb91511077605d8a75007a00240b3806d14f600ac12f86c50ec61aa40098267151a07742c5839915090776343806d14f6002400890630b6e37bc53e81cf05ae0772133c06d14f600ac05d8a75007a00240b3825f0d8a1aa40098ccf150a162c16d8e211c6a07b40f78a7914fe2f0c509425f884a108c20f8a8d150a2a1c25d906a842f2a3c0368a7b005602ec0098583042e19cc336867503ba097c20c842315122ecc542425f8b6e160c5478a7502ce00f400486c500e61d8c36785eb0d0e2a3484f8167015e150c27583270261077605d8a7500da29ec05e8009002237bc53e82db03b9085e2c18a8f017629d40b3832300da29ec015803d017e02f400480af0026004432b856f1bde29f4189819b05fe097c10b821b046a16e4543826300e62a6c36781e3026207042758a7917aa06d454686a10d0e25b2131c013084a10642118a8d04c32a2454284bb1765097e01e8009015e1bcc61a86cf0d7e04c4211841f09d62a145f48a8683bb059c191802b007a084c17f81cf062624cc3758c3b0e3e1b042f1833080db01b407882e7150207740ec8345068e29fc6648a7683bb0774542806d05ce2a0407b82eb017629d405f800b04be020c04880811512109c216842b150e14245478a8d0d4213b434389c31355097e0ee8a8500da0b9c5408c79017629d403682e715020774542825f151e002c8158afe84bf00b40b3803d0012002c21180730d9e1d841d48a8904be02046b280ab14c1097e544842302ce02bc4fa89f7084e10ac5438a8d09da1a1c09787990a42127472e41dd817629d403682e7150202f405f82eb0cae03dc009859119d241ac1ce8a8f150e10d454685090d4213b434389cc80db02fc05e801103c201b454285910b32195a036c0bf017a00440f0806d03b9091e1e881df85fa2d4a036c06b196e0e1c3618db114c1006e1d48a888013002c12b801b048e2a3c008800903be0784300808100da2a141d48a89014a32da0efc247151e002415e81df017e01aa0efc00904ae00440ef825f14fe0974131425f8406284c1e18cc51511091e1358a8100da006c00482570022091c0f08a410681091e1358a8105ce0022036c01b001201b45438247151e09ac12f8a80848f004c0088c530b2e170c15e824684bf002c12b806d150e10bc040801b0012004c008826504be29f453f85c904c207840ee8599053208ac73c8bc884c301b4543842f0036099453e85c900260af461e406d801201b4130826385ce2a02130c2bd00360024009826b04c62a3c53e85970b8a091e7db8ce880db0f1c00d800904ae00440f08c5319e1006e004806d151e099453e8e5504d6006a036c06d085a10dc0cbca8900e30ea4542406d8012095c0058011010201b41198a7d04b229fc5a68a1317c2184414f81de80db002c12b80810012004c00882c1017e01ac0f0861103be185c14f8335156e29fa035c58f0b2901a618b8bf10625002653d826704c22a0453e830b14f6096c53f800b04ae00245a68a1304ce) (ReplayFast.packedGroup 6 0x9bc53d81f304e62a3c2c3826d14fa30cc37587610e3e09c4540808d14ee05d408a8cf282eb000c07d80f9093212ec16b8a8d0d0e31743cc86e905fa13ac05d412f84de32a40178a13017b31cc04a40bb982e29d2036c0ab1881019e21890c68037155c29d400988522a22003c435085e2a342768a86800700240578013017602f405f8a75007a006c0338003151e09cc13f827904fa29fc5408a7d14f6023c17f802b00da001c542825f151a099c5438ddf083a30aa003c01b00062a3c1398a7f04fa29ec0f4827f150209e453e8cc30036000c547827d14f600ac05d8a7504fe2a0413c8a7d05fe066c1398a7f011e019c03f803d001202bc00986e7187630d436586c1043604c420d85b7000d01b600d8003151e09f453d827914fa066c1398a7f011e09fc540807f017629d405f80bd0012160c2c98a8503da0d2436881ca8007006c0018a7f04e209b41378a8114fa29ec03686e7025e160c16d81ce825f01b4373801b000629fc1378a7b04e22a041368a7d025e2a1416d8792825f006c03f8c7a80db02ec53a801b000629fc1388a8104da29f417f826f14f6066c033807f001202bc0098c350d96086c09885b70b72001e27583ef150d000e00d800314f609ec5374003803601dc625808f00ce006c03f80bb14ea00f4004801300062a342128007142601b45428cad011e2a6c53e82771c422a02036c3a9152e2a22003c067005602ec53a803d00121b0439586c50d5201b4542858b1bd61e84003800105ae0e2c3578499020603fa036c01b00fe01b4655806f896233ca036c01301e60e52001c0130006106421182608007023c03380031502019c05d8a75007a006c03f801319262a142c58e208007023c0014067803601fc03b80bb14ea002c037816902c2059c5468a7715022f343618e4d04f62a3c5098a7f14f607ac2918a8507560ebc54486ff1515006e05d8a75002604bc0bd8a85003605a46498a8c8037002c097808102ea29dc6b2801b151e35c453f841903ba020c0338a8100da29ec05d8a75007a079c0f2417580362a3c13180bb14ea05840f38175150e006c54781dd001604bc040808300da29ec015803d001202bc009801100e61b14367876303be2a6c2f58a7d0b6e32f20f3c17b150a04bc0098cac83bf02ec53a8161025e05ec54280130d0a32b40368a7b005602ec53a803d0012002c097808101061b143b180730d9e05ec5428175150e006c54781dd00ce2a0405780130f420b5c1a182fd026213ac1f785b7148a17920bdc175150e006c54781dd001604bc040808300ce2a040368a7b005602ec53a803d017e002405780130b16108c5558a7702c201cc36282470f4233e43d286cf0ec62a3424e82d7000e16dc1c585eb0a361a14563813082eb006c54781dd001604bc040808300da29ec01580bb14ea00f400480af0022107c0ba868502f62a142c58aab14ee058403986c5048e2a6c3678763151a29f46ef81df0bd505ee0978013072a05d4342801b151e107c005812f0102020c0368a7b005602ec53a803d0012126425d8a8d02d213b403987610a4905d600d8a8f083e002c09780810106019c540806d14f600ac05d8a75007a00240578175150a05ec07b84bb06862a3417e81691856377a0bdc175150a006c547841f078e0774005812f0102020c0338a8100da29ec05d8a75017e00240578013073a160c0f78b5f151905d600d8a8f00da29ec2c582de80370774005812f0102020c0338a8100da29ec01580bb14ea00f405f80bd0012004c0bd801b0b6e0b8454382e902ea085c32b85c5068229f416b80f7033631a43738c3b186a1ccc360821b025a079a0bac06702ea2a02174c0bd017e019c540801b05c22a1c0bd85830b260b7c54242e18b8605d432b401b82f6002c097808100ce2a0405f80bd00263ee430985830b262a1416f8a8707d2113c00d42df83ba002c09780810106019c540806d14f602ec53a8009015e106c0f78a8d048e05845c44247807a1e8416b8a6a83df00ac01e81690f4201cc16b86cf06860bf46ef417b83ba002c09780810106019c540806d14f600ac05d8a75007a02fc05e8009015e004c00886850d261a5c32b8a8d02d205ec543841d09da01cc36286c70d9e1d8435487391bbe149417e849903ce08cc53e8c8918d1079e2db856f07a233a41ab8a8483bb002c097806d066229ea0bdc5c3093905d634982e9068104be0368a7b03ba01b453d8175025e29f42088067150202ec53a817b150a10d42178437151a2a1c54781690b7230820bdc01b02ea04bc53e841100f2019c540806d14f602ec53a8009001610a4640842b150a2a3c546858b02d22a6a0bac06d017602fc048817b151210a42158427150a14240ba8a13011a29dc37f8b0282eb29d40488a89084e2a1c2158a8d09da10a454786c302be167c3618a7714f602445448429150a162c445817514ca210a0eec1ed14fe07bc0f38a12825f02ec53a812f02d205845468a77086a10ac5668a84825f04bc2178427150a2a2403c83ab074e2a54509412f817629d401e8009082201b453d802b00e61b3c3638739025e01e40578011150e077411982fd1bbe2a3421a842b150a2a241d58a1314d603c401a41dd950e2a3c208803d001200ac36387390d8a1d8c2db81dd09da2a3421a842b150a2a242c583570bca10fc1e641dd8822)) (q (ReplayFast.packedGroup 6 0xe2e2b386371b5a17321c3c3751dc10d3e015859c86930c9c346434398fa17421a0c4ad01fd0cc62b486670c910c1e265850d0f550bfe23583dd21521252174c66d0a620b86304869885bf1ecc16dc7110eb2391c1814131886204c2136ccd7072909a600880e884cf01dc0c642638136018a130c66d0d39097e635869c84b709ec19d4247884e0f9a020c0410fd902e605c8ea28437038c24882178caa11b42378f4d05a907f62de8da5060107ce1588ff31ea907be6a18c1c83db345c60840b5816a04ea0f5ccd7073107a62f78ce683cf3e2c4aa41e58a2235fc27941df864a2e6c356834c83bb3b9c4ee41cf9c0a27947028f66839b0054115823104f2387a0e5c3dd198d072608e8bb6838300440e0419f8bde1a6a0cdc46908da40320cbc297217d05ee2f98cb282eb084c18041658ae20e442cd4163862a0cfa0abc3151f7904c61ad83ee825f034468e412d825a220c0678906825b03440698868822b012413e8f0a81f301242188080817b27e44fd8e82817741dc2e540a390e642ec04040a1855206e4183821504860524166409587ba1742048c017173a3d4a047c409011b1034037c09f186100de33f80318cb63df2015c6530c960bb200ec827065220b2004c2730c460a8a003c60d0c2a10cc2e8400587ae33c2001c19f15ad000600080030156023454440038006001454284b1151600ac50983c1151229fc00080a9149500160158a1300020eac0ba40038056284c5c18003000201e40158a13000a03e46518007082e02b2003c00301f6040c0808001010601e40158a130156073453f8bb3211e187412e85710cea00dc53d4005800603ec000802b000a35940904005951600ac60640018056284c0018091150a00745448001000e10d4546816514ee001407c8df2800f001400e8a8901222a140158b1d1425001600e8a8901222a140158a13096237ca000c01d151200ac5098add006229f4023801d151202840488a850012025453d825b0056284c047802906b200043608041150e10bc6b08081150209e400285e917ad00160488a8500822a1c2178bba800300c453e8047003a2a240488a85001200041cb8d6101020e5454082790bd1000661d8091150a10bc5438041000a0e642c18000800b00ac50980290012023c050809514f6096c0488a85085e2a1c02086bf0d9607ac03f803114fa028c540806f0d0a0d0468782d705fa0c440e48a75000a001c098406f8932002404a8a7b04b6023c0158a13005202840488a85085e2a1c02086c70e421d940f5801d151210dc547861f0dfa08d421a8a8d00fe00c453e85470bce2a2c2db84a7095e4292018c01d151202840488a850012025453d825b0056284c0f5808f0052066c54d8d7d0b061bd43b183b715060d6469e8cd1072e2a1c547807f0b72187c10d85e7064e3084540401d814202445428009012a29ec12d802b142607ac0478429003a00bc040827914fa00c405e8a9a806300740488a85085200bc040827f02c500760488a85085200ac5098009012a29ec0f5808f025e058c6b08a7d0176160c5de8a83003a01bc39a86b1187600c408a8c6880df024454284290176160c1cb834f211e01bc5438a8f025e058c6b08a7d00061e7427584bb151a05940b48a7714ea055c09d40bb80de2a1c5478091150a10a409781631ac229f42dc809514f6066c050800904b600ac50981eb000630cc37386ef186a1ccc390821b0bca0bf430c845707e20f3c275812d017504be0378a87008200040158a1301222a1405ec583211e05ec09740018142002404a8a7b04b600ac50981eb011e00a400187a50f42000416b80bd0d5d058e540842902d6058c5468a770d9212ec5e2855903561502037c091150a00ac509806f17ad04be2588a8a81430244542802b1426000c050806f01f502860488a850056284c00180a100de040208ac2d7000602f207cc11501f5025604a827b1502028e1a28008812b02540488a84812b02345448429005e0202048c02b196d02360158a908013002453f40718102003c1cb40098056284c0178071011a29ec0e58009150a1614547806d012900260158a1307860022046c071005e161c2c48a8f150a09cc14840718056284c0fe8071151e00bc01580a301f229ec2cf809118ca020453e808d04e200fc6198a81187600ac50983bd078a2a0c5458c8f193635d454640f98056284c0978b82817b040c07c40a38056284c0488b830056319c5094091805e00ac509807f076202f45424071805e00ac509806d04e62a240408437193d00de5e48a808057363c0518037005e1b0c53b8c9d14fe00ac0488a8900e2065c6394071993a29fc01786c314ee01c45a6819784e22cda038ca8503c6327453f820514f2080c53d802f00560244544806d151e161c6f686ef0e62000c2138a871af6126453280fa8057327453f820314f600ac709826915122a3c6f48070805700bc64e8a7f00562a3c0368de9032d00ae0178c9d14fe073c5a68411040629ec015820514f2078c3618a770b0e37b461d81dd0d820594546842b15a610d45448de71515077653d85870baa01043fe8aa1150d073e64e8a7f040629ec0f186c314ee095c139827104da2a3c5408a7d0b0e058c54d8419084a2a241d68a8c8397317c055809482f70ebc1dd8d9082eb3594530408d94262e0c509808f14fe) (ReplayFast.packedGroup 6 0x5dc423812b0e7233540778125159d1ce602f8be50115128e39b85330d9e0c5c039831f027a14bc34385e709462c0239bc3170a5e1cdc34346cf80e60c5c297831f0d0e179c299818d014e1b3c39bc2f71065104e20986bc8d9f14bc133833f027a1b3c58884a38256128a367c4a302560d1458646878bce14cc039831f06360c5c0f7852f027a245c41288ff02ee2ff4095890d16022f9c59e41ef8a6607ba317c5af114118160b690048a670c7c18d87a10a660c6c26c8e6100e60c7c18b86050d0e207c40e862f1c2e0dd44104687921623f40bb8bfd1229181617b8097107a211441887c1055204ac3a18c391fd114ce26c807306360c5c2f386050d0e035c367866f0a5e1a7419182f7108a14cc41846cf90b225ec81989cc8d0f0bdc41e46058c0a242a317c67f1a35181647e89152066208a2f3c31f06361e82299c7c1055204ac827874283df0c7c0aad08b031a157a039c31f062e1cac0394097812e430406880cf1215025e41e881101ae208a039c09708fa0c5c18f80730cee11c418d8dc309b6369c24781ef06b605541bf409780e619dc32f8317063e069c18d8e611e9619ec04b8f050a661e7c2858d450246179c3d186d9108605f42a545e786360c5c18f8f4b0cf6398476688428a670c6c18b81819f163d2a04bc31b00e619dc16e4073862e0c7c0d384710636202c281850b00e6025c73088a513ba25ec0be86811f3636d2092c0cf1025025e0398317063e069c18d8ea7062e0c6c18f8073034e136c3a08f4a80e711c440585030a66142c60e8317063e069c80b831b046a01cc0c084c31a6e123c062835b0bce181406e87370e821c8c0d48f8b1e02049447c8097126904960be8317067a142c18d86650f3e3b2450387390232081a04bc17d0cf61974177871f0832301c78887dd0fbe0bd409280968c0b130c69b80c50f42181430fc8fd05ee20c2302c60509ae208a302c32702fa19ec32e871f05ee10647888c0705ea00f409287c3012d179e48d82ef0e8225120c0c0730cf611c4281850b183a0c5c18f831b0ffa0c9c2f3861f091e0d6c0c087290f3e1cdc3b486650cc218bc44989450c0a274a317c8790c0a226a30fc4710a06142c19385e709b606022f3c62f0cba300448d85e710e1060633d818104cb3d6448d41818e521da46da889310c501ce238850306360c5c18f82350a16398433d87971872060403988871f8225744858f1104ca4102039c31706360c7c28584eb00e613440c042658baa00f4730817d024a301c2f5843b0506187c31587a51006078c04b41819cc219ec39487b31c96251448d817385ee03d442640739cc219ec3cb8c390ffa21ec1938f110f3e18e431d830104ca01cc4cb891b1dbe2252039c03d0e521da46da889320ca05cc0c087cb110e01cc68e86cf0d0d21ee193867b0f2e1e7c61c863b1fd121d643188948ffb259c43e88fd02fa1ff2434cfed1fd1210e47c892d11fa20b66488788904f0c94837480b863e0c5c675415586363c146e181551d911ff632e8db48fdb3c5434747a982fa36d23d2cea912551e8643882f710211e76461879b85ea247a3ccc9d313aa39a44ee4793889618b23c1cf9f11f9034e3c1887b01a6202a3c1c0d7019e20ba395c5270e55101629388d2843b0bbc47e41a799d638ca0aaccef063e0c5c3638471202e136c6d38737091e055439581bd080a14d439c8255034e08743b2d02d040d1d8e44890cc8e8334dc07a8be48e730a4c14c853e8e6f11c480b87358d9a369a398c9d902fa2282396c1391fe11cae6758d448e4324bc4a5471f9cae1bfe68086f082ab3fc429381548deb048c69046f38bde316a378c32720811bbe42782f7123d1bae29c8d668dd3194c3278655035a39543db859c8943119428d84a08dcf14545bf46d3989219ac4aa46d19dce2732366c0dd002d021e0b08086815302a464046cb898e362a364c66310e91b1e1ec90ce8d8700fc84d46c19e8e06aa277c0ab09dd05963398164801302ac00446b1821e2f92357c56f21391ab62b990808d5306940e246938ce6416a343c145209519263428f728c3b19bc861405f813e017a308c65b0e81106632e8c42857b0af47df40978832025a302c2bb1199060e5eb8e230815021e043818289ff13fc5ea425b84b606aa2f5c6811885153e0718da689e3153c60c84f08bd314543d445e79a92224a2f2c4430aa9166e28a859a8bc714dc66945d783b606c22e4c0d115d5171e32d8d1c8b7b196c6c6459b865e1e7a2cbc4df180516561768e8f00d1164e0958f228b232f5c204412f8cb604ba210c4df0841162e0c38560884303d42108b3c81372b24225818b1a0e1a6434f862b0ce209c419d8ac908960c5c06a840b013637822c4c37908c203446de458788d6322a2c2c2d301dd152e06b814c8a8f272c09588a28a4b24ac291c2ef12a5148629089eb0bc227ba290c5d90bb627a201dc9ed13e6175c4f84029807600a40428a9e89df10b46db44bf810214dc30285050a02337c32686511d261a846aa85d2895f013c5d18244894f17fc678443787ba42a423c80e8886b17442e582790c2910be810862c884b16bc44b442198fe157a20fc2a9059909ee13d81e0882f04ac0bb8325182234048374411825641ba1e8c5ef208905d61918174879f11c468c43c18cf6397a1d6c4c51a9d0e7626883751d41))) (q (q (ReplayFast.packedGroup 6 0x21c448d817d01121da42218552811323f44388915025602163ac84f30c66409a018c31b003e00c402ace3d125500c618d80010a1601cc48a891b0a2224b4337869d06460c7c438817d003e24940188725069a1a642ea85130a1e0c5c47e812b0cfe1f643eb82350c3217bc493856d00aa078c75587a31b421b6412c8cff01121bf202ac1fb115100c618d831711fa0c7c438812b0e220c0c31a9026803f0004039831b062e19cc0ba80851236245447e817d025600c4285850f0a261444496869d1ba21a6419185d50bfe249c00f85eb069a18d481f8724803f0c6c495831711fa04ac33f817d0fb21f5c11a828f050a1afc755891f0d6e1e8c0f685b10db20f2467f801f00a900c618d8317010a23f40ba8073122a04ac000891b063e00c4049882305b61da426b889281272454095891b02fa024c4858ec702d1024e6d380f5018a23e40498d01104d00c647e8915025619fc48d817d064a23e409e8031121603d40c88a031b6a07b426190a0806f118c0958681006e34742a481ec810b0c5c04b8f9f062e025c18d8084812f01cc04b82f71d9603d4422409782ea000404b80cf02e70bbc0b98944819f05f4340865d03d9025e18f81750636031406b80cf012e0c6c07a8018819f05d400080c501ae033c0c0817d0cba0c7c039858306360c5c11a84691b4e064442288310cfe0aa40958dc305ea0b2c6ec813d15e60764125884f15ea2bdc3c7856b1abd06064cb8da7109905d618d831f02ea03d43d0417586360c7c438831f1d9905c633783590dd60e5a0b7c359091d05ae1ad8d7682d33bac3b38892825b1b8c0dd40ef8bfe378c0ba90b681a7110c72e40199b86369c782400180e60c7c18d83170032034c0778001018a2cf473080ed12ca0bbc496891510e20496095882c8003034c07783170002130c00c80ed00e60c7c18d82ef125a2454438812b0f121c5c38c86d90f76024c3028e4a81df034c18b831b0439034e18d8019062e0c7c0398001126a03b47a5832701de142c47c8879128604ac06986f081df130c2af816d01de031459e811391f221e406b8f0481df23e47a1887902561bfc60840ed8cde14bc12f40d38e2e1c643af87bb1d5a13ca065c33f04e23afa064c27f067d031e2148c1481632a743e6401981ea0062049c915182221c200cc00109860c7c18d801902aa14bc753401986360c7c00c809701260c6c18f80730002006426180b10a160552058c0b105ee20f440888450256118c6ea86f08163208c3d08177122a0c9c0958c110daa2e7c61c886881270c6c18b808581ea187a041c60319e101060958463004f37548374001800203d4039831f06360c5c7a180270f0604ac780402985de21c2013c00109ba01cc18d80271e8615742858565006e3c140868b3c804f0c5c039831f000204f418d8027005213740208cbb01ea321466681811621010626e8d9d1602313c0414029800203d400084dd004e0c5c039831f027a2c341a2834b16222c0465d8c84804f000426e810300e60c7c18d80272116157c04980b1199a03d40898041010a2d945ad8b63149e05ac2018c251d923d0c7a58abd04ae078c01440418002137401380f5012601cc18d808500822d92042c00109ba009c07a8317140a03cc845806d018e3a440428081089238740e7408586360212063c31b010a31ca058c00109ba009c84583170161024e00084dd004e422c18b8093016303d45028c810f620cf2049c00109ba009c2af854509320c7c0498403049a0d145be8b7516a205a4276841d0a3e1d843618bd114ad024e00084dd004e157c0918235068a2b0408180f518fe044c57d8a5703f20142020c4ed1e8500f60de80168053147401440278126000426e852f0ab2031c013803d00820d2c55e4041862e313c020403d800213742ac852f062e094407a833d1f21009e18f831b046a2a94201824d04a6094402f8b33163e2c6c5908b2d033207d4013835301921ac401e8adb097602c46118b310dc200b435140c9824203cc07640c78ab214b42978093000213742a2831b1cc201cc18b8965020608d407a833d140a3c147648f4308c6031c06481491a3903260f1823500a228c4052808105263e42063c463028e058436e801f1a39024e00084dd063e0c6c18b8469167a108466a80dd00be03d425e8a0505861b3439181ad04aa31bc042c2931d91020e1a38b1080830d1c5604025810a364a000c31f0636000400ccbe51679000609286850bce14cc039831f06360c5c11a80ef03de14b409e84bb004a2b3c576803d005a00042b2808b15b6100c126825304a2017c0b08aef15c22b7c5718aeb08360d5c12c8199004e024c3d78c4c800300b418b831f027a2b3c11a82670ab206345e88cf7067e2bc404180a714362bec000841515c600640b3825d08261af41fb8aee804b0c5c18f813d063603bc34280d3025a04ac58a802504ce33dc251833f15f50096016831706360c7c069812d02561ef409e80ef0aca022c201824d04a6094404f808104ae2c0458b8b0d16162c140498025033203240b780c70081032601680c9103a05c40658040819300b40648171008104b6096883701ae207a251c32701a7128c069881a87ef0fc41fb8de515d5104e1f984128947033c06888fa824b14cc18f81550d0e179c2998073063e0c6c18b852f027a1b3c2b287370946) (ReplayFast.packedGroup 6 0x104a35bc193195d1a9e1f184be8d0f15d482c46358bfe373a319c52b0abd18c633f8bae8c0b0dec24745e7971603ea2ddc4610b8d16b6231812e8b070e94597457b8caa12522acc3251525155669d815e8aa715ec693454b8c46083a2a4c56f0bfe3a5a299c12b1a29148629b8e288a3b14742d6851f8b66277a28ec8c30b522312289c5cb0ba209e483f450f888e113c29f44fb8b5e25da27ac9e10b5e27ba279c045010112f637d823e89770e8c50a44a384962a4a100c201155d127e27d84311f9d02d602284130169126e0958f3c88531764318428d850e0a3447a44258cb2196c4cd4421973a125220ecf29202910564a082f11179104e32b840388f211dc00b43f792920bc4461435392a60c944bb430f90ba0bc443c430386ce3fca16dc69b0a850b0e464828b114d0a3e05980fa81531a742af80a90ab902b6019818b01590a16228862a84cf336434f425d90ae0bdc49542598cf61a044bd41f1871207c212bc4e7124509360e8820684970d1c1918345142e2b52124ce0b0625088e5d38c1f05d908760238e4083f30c3c06041e98aea15dc366417588ba3bb468c417381aa342a0b8c4c7137500ee290803a82d3112c316840b013a03be618840a80630a6c313401f863e007c44380011112131c230831710fa1a04693831f003e221c1ba88968053131c743401f863e00a400f831b0062123c26f87a080630c7c01888a102e20c6c438831710fa0004444846b08da225c077817302d103be440888d05521a0432e889d01de1e5a0b9cfef212609247394029863e0c6c43880291d8503be23287570f8e142c28d88a51ba239c444d4029863e0c5c43e8681063621c432e8797063e0004444817508ca05cc18d8871062e21f415486810cba30e401485670ade1a9c333889a80530c7c00f817102ea13ac0f4802910f20004444846502e60c6c438831710fa0aa434085d104260c0419388a501de226c33387f5112d07a683c8bb51bca15742b080791c2100a618f831b005105d618d831f003e22340ba8dbb0f4105d618f888d08d605cc00f87cd062e21f418d88710002222406282ef10f207a40ba8701083e1e840d980dd219a0d6c7ea81f59f5a07be1118577201107a61918327114a0606338852b0d3905d661c8b9f08d6410409190611c5222942858663180105ce18f831b10e23b3418f889d02e60c6c438831710fa0aa4340865d000222240c0801308da0d6c866888d08ca05d44528663175505d618f8171110205cc1e4831b0002222423281e90b761754438865d0ce205d434c41e986360c7c438831710fa1a0432e8d02830305c41bf41758a162ec20b9c56b112d05c618f801f063621c417a885d02d61094450416b85361e4a042c26d0b49007e18f831b10e20c5c43e86810cba1a0c18f8897003e228404281698b52226a09fc4cb08ca1434616401f863e007c44b407383a2083200fc01f063e225418d8871062e21f4154868100022224039813f1136199c3fa407390e219742218072827f1c6418f800111120c5c43e8895063621c432e86810e521ecc1a488a5027e1e4400f82a90eea110c6b1849f180d04fe18d831f10e20c5c43e82a90ace15ac44e80ef0bfe1734595887880e7358c24d8c06803f01cc00f4085863e0c6c4388ec3063e22543e6831710fa0004444829b0d8218b4452843b0996198c19385e880e70c7c44a831710fa1a0418d88710cba00044448797173e00c445087cd068e1a3436088a480630c7c212401f863e226c18f85a9112d00662bb81b080030c7c18d803100020bbc3d080f510f10006000803102e601cc00c801f138216a44df4019827e048c018801901ae05f418b8235025602143a687450db61da40a982ef009624d433b84d10aa23e942aa8d3902ea142c4ab843b088625ec19c8cd90816103c5e985ef0c3a05aa042c0190062035c042413f80620bdc18b8073006205f400c80d70a961b5c3a386d50eae30e4177813f02d2079c0b88d9701ea21620b8c9630e3e27320b4c31700e600c40be801901ae152c36d86d70e8e1b5461c813f06461dc4337869d0a161344449413fa082258c042c4d10f810066018831b00320bdc78280f5107900660b4831f00e600c400f831b062e06040f482f7003204ac7a1401988d205f400c80c50e3e0bbc4aa882b09b60374247813f02e231fc358808483d30604000831f00e600c400f83170cee03d40c8813d05ee211442881e9018a34ac24c85a910d907a609587c502fa1fc438f86d510b230e48208323068a1a6c34e8af9087206ee14c829301010606018831b062e0bbc30f80f5126905d60be88931a72142c34e897a82d30c6c6ec80f51d91033e1ba8610812f05e42698bfc812704ac41340898cb2409a042cafd143a0ebc580403180e60c6c18f831710e2245447e812b0062021400f831b124a01cc000831f062e23f4438891b02fa24540958031011224ac04989270ada1f6c3b487b30aa639a421d892d0cde187404b83230d36175468384f51ba6241204bc31b062e0c7c039800100620224495801f124a23f4438891b02fa24540958093124e1ecc734892d0c3a19bc3b4855308761c942b687db069a0a0c31585d50bfa13d4482888500b628f2049c9151236024c16d87250ed21ecc1a68553050610ec31585d50bde35cc496409386460c9c0f4892c8113)) (q (ReplayFast.packedGroup 6 0xdaa46fc95b042a237a0bcc85913ba05e44524b15908226b40bc8888962308544704b0d912e25ac4a48041137d033e33e856b019d2c2e34085c695ff234c617909495b3348c56c8afe960b19c4581852b0d861e3c21983e9043e004c09c4b03866a0602580c6710d851b3e17487bd088a1b3c0404aff889633d44694ae188d62b841ad850695fb0ae43638fac95f7357457cce251f9109f613e869a95ef04ac6984af5818a171a2bdc57b05a92bce1a2823e8dcf1db43734af189b63352202c4dd1a46112c20288d3031630c467a4aef89ba2bba0adcd2302b62b52577c1871a451bd644986f51cad2bb643b862a95d714ac6e74ae389be1244237810095c311ac7e58e2894cb29940744adf9a7a33b24c1c443130509be13781e084432e741108df083131f540c4434f84de0d3a56ec65d2075128633184a083f3193c0fc4ad58896103a521c46d1ea5164e3408592911f19f46d041ed8d0207b2183c67f060d0cc632c833090933ff4521480d909220340bf888e95a7074c0d84ab78ce6194c55b8fb29437284c1f48d4314350a4e149820883f319540fc9060958319b4560437d8cae302c245837c959f11a459e80df1ead2b366e8866d04b717d412d892e958f06ac37286c0958338945014abd8ae23af20b1c07b02c52ade1c885a4955736542388f56954f0ac407b8f491e992a8632a8f531f650f4e1e98dc6929f074c4a745638a5e158a0c4c52b05d2373c3058188953f119428d859294cf004c1f4494f844206c236bc66d0dad10b62168612926324c44a7460f8422083c808860e94b3074c6f8461186f21842321c6430b01287e5ec8d688dff142c37f41f98a5607e24bccf5d0ac1151e2a3897883f307e434e45a3943e168c52c83b514cd1cd626d84690c0a1cd254ed03d0f652a6e60b8a958a56097a3c6c6270f1a2a5254bc2af09ed2a563128e230b3d2a4601786c0951f01dc0eb8f68951b389405c4a8b9c4a16721c9c5f70726167a051ca830ce2137c05147019476341c3804a8985322a1e0198210950b21dc7ff40b7816e03a2380c02f0c4a1c043134a618c3a2982541c3390bfa378a540cb9d091d165e2cb8dbe94ff100c280455d8236157253ec7cb0ac129ee3669028923b10e448e4a798c5a0a7c62b808090973204313480f901e05dc0be884a94ef29ac2074a7594d618b2537c43101dd29ae2278447010129965fa80b694c3431443b8a4f88a218b2061c3190185292e2308ed2948b0c9c75a486f90ce112c43781688e3f00bc38f4a4181ae171a38fc5ef0e3d28be227862c88eb2fd423a420b90ee082a514cf2d01dd28761a38550908f1a044234a1b9c5210c45094a17835e173a50acd3320e238a2509c46b2151280e5ce865693f742f404049f98bda18924fbc46b0cad27d623b847907d204e428249eb8bee17e404049e3973a1244247837b0d99272e2b986510ae21b3424849c3994e10224d5d08b010125a6017842f8896234c2178d2292970dfc66a44b98ca212e4800493383b219d42fa8dd1125f16742cf85711931245e0708090921b11ac64349078066289247fca2f048923ee1ac9000919b19ec76c455388c2154a451c18b18c1222e06f8016825f1184097488381e207ca1a7c67504e209cc1a746098c1618240404869880607ca431c67b0cfa278a423c67d12d1210e0788016857b0af407d4837864e20ce28a8d4a904b07440df820c817302e470c447388e63d5a16fc32f203a144409582de8437137c10d482189b2335240fc3e50b9520762858ac8903714443cf481381c636ea13ac2751ef50e2e109838a8c071804301808089ef085427b47db835a08c238ac17d017b013c05e4713912210822e0cdd10fb606aa1fac53b04bd090e2b587130e2a1dbc37c87810b02090c1fa85c08ec31df46d546878256119434344f7879211940958bfb09ed1d762738d368d0f1d746d5449f833e1a6424f8686894f17fc2b784a70cda1d82405c0df100711a47ab47fd9a5206fc5ce8490815302a434c47dd81c634a23edcc7706751f2e03c818c8f8f38440c945398a720202170c66f0a720b823e1c3dd1b511ef619c90308dff248c6854555841a32c4104419b8ca2066a203c209169a0832042c6510caa0212061cff70b2e038426f8187092e15942af840701861552031c09d00c51a9e0278aa4897f1bfc2e8429d8a56346210fc52b20c23e0428241cb8bde36141ee81cb0d4e09dc10f829d17fe12fa13bc5ef07ba072c35c81af0c9609dc0cf46a780fe01e435347af8bde1c7434c864d0c9619c42818d55208d1e963388d088f4317bc29586c30dc21c743268671208e3554830478f99be14123c1c2a10c4d1dd63278653056a067c5f99046846708cc3db82770d351dc622588d30aca320c67a47678ade406a3b0cbd720351d061c084088e730764357449f84ee06bc24f90748e6f191c6524687998e1a1c823471fa0921c0431247178bde18948248d851bf6172c65c864b033d1c063388de319721a6237fc49f0cad186e30d83f8893f19347e7849f19951bf67328d268dd715bc2ff85d28a1f34641ee909508ba113c287817b044e173a188cd25026e0f7418883428dc70f7404a907d0a091b8629586510c9614042e186c28dbb31f432b46d78a561f5405486c28dab136c69b46cf8316407a361c52b0d311af60df8f4d0aea) (q (ReplayFast.packedGroup 6 0x281c032830916f7433409c8a0c86130c248338a1496372c6c4104a07907e25d419e849109b6183426180650322007450390cd02722c5c3cb8b3315262fec5cf8f1911411cc601d82d5056e0ad4329864f0caa0c5419e831b0a261cc441f860d141f39942708c728fc73f8c1034731862a0c6c01d82d50ca6193c32a8513056e0ad4229833d0e620d94306883f07191cc618a831b08a600ec16a8655056a0adc329864f0a2620fc3068385062a0c6c329864f0caa144c024833d1f660e44625460d9faa125201dc315067a1cc44ba883f00761f8c63b403b88a6183401d8a0f16f61e5c5c98b9f13e63a7c4a947e3862a20fc229833d063615c41c28821183a2e4c5b5457185a20c6c18a87e301be15cc712857117b601ec30947318e6231de18a833d086a3994270883f18e70e1460e8b6c886b038c82f438d870a312a1b2cd3d072e0d941c684348e63073c63782d1062a0cf418e86730ade2d3439880b698df0c5441f4c6b90a620d44278f0f1079317e62f895698d326844d38d81133d319e5a58b4104762afa631c83f12ea2804630cbfd0b6227c2309c61318c1276e1798950937326e44ed4c61808e0cf440087d30fca201c402883f1aa5317e49d88dd1c1e263262dcc5b12dd2d4673284e116da31645a84c5b91de27a44f68db9129931661ba8b10989b3e8c4bd4b1193422c444ae495b8caa256a625cbcd16ce0ed45b74c1992d6279c4a488ed1832266a621c7951dc2349c3bb8480971f15d40e6c1cd171d185621a807f000d17163068c7d0b8a01ec30a4c418aea2f12139c2730545057622a815d006604823d6c67b0f5930f62cf8009041d24de263899a897724dc25d8b8507522e0235bc4e10d6d30ee0959050986b16bc4db46d192ca1b425bec4e11cca14f40ee8b7c8e630e142298731183b3074610899a8e632dac5958b9302361cc45914c2f8b5230746174c33809e2afa617cabf131623bc027889a940320fc5004a5b8f223adc52d4c2d994a2e22615cd6909e9308e32c8f1714b61a0c38c85af09f62e24707895287a715c45f483d284df0844137820c982b192c5e24b4f91e222746e2898c94b726844c68a4b136928064b5894913c20abc60a42df84b2109452d87910da21dbc72d8997134e24fc4ca895d05be221a46fcb6d11be2d424accc1d11b716a46b489e890ff19ec3408a0110fe256402788da96370e142298b9316d62d3c46fcb1b183a308446f4b218ba22c842e54c2186e20dd44c44c1d86e60dd44be4c199b72278260bc95f1fea239260ac96b194a23b252bca5711c12c4e7ea8512941b077429e8a0d16262ba456181491112229475a888c981b290c5de90cd07be3922058c3fd0161301e0198fae825f26dc4d2812f11412ffe4dd89a7025e22925fecc491b3d281e0c88a0697f70bcc4aa4be782ee2eea5f2ca931775281e32c880d140d2f8632881c317392f7e0e1817b163d2f4e4f689d30a2a26ca5e6c3a907462daa5e4c2f31275295e4d08ca512b9282e5b683bd14ad24c6498888092e33b0440c88311056214c5058970803b20c441582af003a2064418884f10a62ed632c8ca49263255c49d841713010ace1598fb3039a2ed2390c9310b521c821cbc39719a234f403f8a16968f3fbc2b790930bda2d1a5e2cfb50b9502ee7ea8fb501752ef60098bb097770bcc43c4b7194ae0e945b84b2f87363f4c597468790a6204442088451062213c41a868710312ee643585c68b1323d42c48856961b2c344cd49638cfe1a044b14bb58ca62e3c7d94bb393aa14544da46f78d8e1bdc00b46038c06167a003c22b000d2ec61f290cc975f269442b88a113922ff44bb4589931e269445089e50b1226da3e0d0910f8101064d28953114227240208976974725947708993134e221c4ca8a9f12b92e460e1841c8c2b15d458f8bdb0c292e3e1ed85d096c721444cf84d313a516b644d8851133e16b44e047c193821f044cf496d8d0225b2368cb6313cd025e45089a5139225dc42b809713b1077677381dd0da22e2e28689ba904323d44f7897712a626946dc89f289b313644108c0b12952e2647685af11e92e0e27d896a96eb19640f64b65996a2d6a5b1c897137e25ac092894894b727c44a88e7714b52cce599895096bf0e142d144c1822213025aec42b08ad29763168627089e111c6304a5594aa0f141dc83bf14b929a65348e071c110e7e5ae839f074a0edc5b74b5d96d629441d58b6689ab204426a888696b715bc5acccfb08e6005a5a9c3b707562d725a6c56f0fc529ce2048d3d0b45297e33986931c4a3f1a117c22f0361295652f83b5077a29ca479cb8f172216e45ac4767976623cc31242758bda424c13a8fee885b17b43b342798ae6167c0d8827908590e7e529839f14a92c5e4a48879128a254c58b8934965f2f5c5974b3392c227c44f0889d12e62ccc4e24b3790ae16bc4274b338cb204921e5c20307952cbe6b785d296572e4c4c789a51f062762003c0070b992c8613c822a963f17342e7804918f9297e5c283c314bd2c766b7836a963726841b8898c94c726d426389a094b722744d0897300822712524c01301d109b666b8bdb04d9291e523839f149128fe51f8a630b72296a26bc4d70b5e26bc4df851b13cd135e4db89c90a3627ca267c4cf09ae132c42044cf909a133c4d64b1788861964758495b8ca6) (ReplayFast.packedGroup 6 0xb5415b8aa1027201945f2801c84f30b4406f802f1006417a0a8c18d0ac904c62bd8495037e2f82080c5770b89021e0a5881080db35648478a7d073500ee01d815116e1017e6538821070900ee5b38a51075e2db2012c1cf00da0c6c18e8315004a06cc02f8425010e00ec1b683810d8e281c599403b862a0c7418d806d004a06cc02f80870076023a043c425183a283a01dc0250076017c212831500da0c6c0d9831d078e04c404382010e562f5c2cf85d518c5021e0128315063600ec0368087063a06cc02f83c702620cf441f8159084e0b4c395810117ae11341594131884a2ccc368813118b239620accc4b1dae2fa45eb840f0a4e01742b0405f862a0c7401d806d0636021c01282d3037e086c10b8491084220fc19e815900be156c59b81c99fb22f920acc315007601b418d8087004a0b4c10d82170922056418a831d007601b418d8087004a0b4c0df821b042e07242108b3d01fa224420580ef00ba25e20e4c421092202dc0accfd9068238a2098c83f143e27844f2842913cd02de1ad8a71026229f41f7408780f601f43094025862a01b441f831b063a02dc212802510b6021c16a8655054a0adc8668b33185a2e0a043c385084a0c7418a82d10702003c00984730d8e1b4426b85af0081009605b8425062a0c740ac802505aa195415b90cd0da216bc43688a0804b056401d80b7084a0c54036883f063625d419e831d004a30fc5ee840d183a2da455f86830e32317c1f98b6b039202945ae855e804b0c6c18a8545063a078c13c8bc7020601bc2068c1d14a22afc6a18025161e1acc36f8087021a2c8a13cc409183a29441e18b6a82b302dc18a806d06360c740248159187e09e416a864f06c2109c05284571f660f641e94361907e0cf42078c1d1dae2f345b3427986360c740ac8c3f00920f1c05b803b062a01b406282d117ba0d845db8427014a036c22b83a117ae0eec363801703a609e21b0c40f0aca158408e8a491e110566024803b062a01b441f833d063a056416a864f0ca60adc1b284271f660d846e34365873e2fa43968bd682b301241e380b700760c54036883f067a0c6c18e80c505a20d94213815901b638941d08bd707660eec363801703a606c47f28206877710944ba8b330da239643d18b110e9621ac4a343b3884a20fc19e8c1d16ce294450083af18450e863398aab1d1105662138a4907de417c0ac8ff086cb0e7c76b82111ca6103a05bc03b016e2cf416a8ae3056e03f205bc3b30869020e10b849480db00ec18a833d06360c7465a856f016e01b416981bf059e020c5ad8bd7107e04040e683d70702312c226905d0c050ace82e8c3c82a30eec1d08a52820320fc5eb833d070a312c21384570dda02940a8812119d604048398557002642320a8c385067a30740a8406d996a0c6c1b282d5056601b2356cce10ac101b618a831b06ca0b5415a80b700760cf41c2883f0d5a15bc65a8ba70b9a18046298c4b08ae01b451c46ad862a0c6c2b786550c9e144c3568bd70b411ab6327831d19ca3fc45df85a086cb02dc18a803b0ade32d418d831d0e6a07341c0836501b6005c35681d30ae2081c61f8445081d0d962b786b706ca075c2b8821086cb1adc3f183648e6b0c7418a80b7107e109419e831b070a1cd4032887f183a2afc0888b6d1452262444b804f11d928a62d783bf1712263c6e288a08e6b02dc1c2831d062a20fc168833d04d230745b2815189ca3ddc5b640b7807632d410d831506360c7405b8b3d042e124424a84c30e6a06fc0418fd511220f7459b8bbb10da26fc4b58949135e135c095815090db259432c84fb0b5e27cc4a981251391020e2b780831ad6174239ac0b7196a085c24a83150ade0c6c16a864f056a0adc58940b7862a00ec65a821b06360b4416980b703a61552398c94905e6213a1b2c5710d6e081a05bc56f196a2e7405b85cd174e08ac7f080771f2502de035855480770c6c1b283150e620c6c01d8365062a06fc05b8d9905a606cc18e8421173a0db424884c3107e1cd42738103143e27944f389cf10da312422185e8943f1964507ca0709e91cd62618735166e0bcc58b4a0d92d608544764a0792ea287c50048218702192c0e64365807602dc1b281ce871b0f7468c8e4f14510d9616781bf062a0cf418d8b650ade2c841ee8365107e2df21b2c53d17ae0c546cc81bf05a60cf42108401107e07745bc83a916e502de18e831b007602dc16981bf059e01940e7831b062a08c419e831d107e2c6c0588b9d08420dfc4488139181a11cc50640b7863600ec22981bf05a60c5419e80b70c2a208441f838d072e0d942ba8b2e90432f8424a461586fe22447ea85750c2902de16781bf05a60c5419e8cb516ca15bc41f8a0f084222447ea85d101062faa01dc821016e0b5401d8d9915420c5418d873090430c6c01d8d99016e0acc16a46b7987e2edc20740b7839e00ec18a831b063a02dc21a87310ade417c35b8c3f0066414c0e683808d6f138435b8caf014e084205bc31505a200ec18d831d076602dc398cc190b5e208205bc673194e15bc05b8b650d5a074c2b88207187e00cc2078c25081915c672982a30156103a1d9c2d1169a15c21d3cb7707662dac1d38b6687670e841d98b6e8b8b31f42e28047163d00ee18a833d06360c7401d82d50caa193c15a82b70e621f6c41f8b1b092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30741c28a0114ae2d2c6338b6111ca31242638552815f04745ee8d23183a0e146a18abf16da35e444484c7110d014618a833d004a0074035803b063a0c6c41f808700a20b3c11881050ece02bc007838f0215014618a833d004a0074035803b063a0c6c41f8087023e2d1c08182d51476083415286e900a2219c08a816880a30844141842512ea0cf40f18c1d070a01945008a57157e29446338b4115ca239402888d70afa11840a582d8823f0c6c18e82d105a6083405780f384620412057c59919ae1d9a043c31b062a2d1c18e840509ba30741c28b6d078a0efc0178a5116d600cc224887713f500ee035831b062a109441f803b1832047c18a831b007625d4035831d004a02bc21287910e8e0cf441f80b11832021c07981b31fb60b7c363838116a20d04313862d0bf229aa079c31d0162109418d831505aa19541528653056a0adc52b8e6d182e3b740798c3f0dee297c44281d714d503ce43b821080770c5418e831b004a01ac057883f010e007419e8b47034a02ec0df82cf00be4064625806f089e10341ed801700762f0c0bd8626807700ec07984e081770b5432982b5056e07340e18016815f02ec18a831b00d620fc212814500d60c5405d801d015e00cc08e831b063a30fc012883f01b60b44043833d034a017c1d39019081a31f45138c2481770c6c18e80af187e0c54012806b107e007406d82d1010e0cf45a38425183202ec1c0800f08e61b1c5be40bb92ea103c2068447078e0e846308b510baa3f9431340af815e0c5418d802500d620fc00e80db05a2021c19e84250176051660c811f98d216a462d40bb834a017c01d901901761382057c315063a01ac169883f003a036c1688087067a08340e986f716fa19cc65390191519021e035831506360c741c2883f028a30fc137811f015e009400e8145010e0b5415b826f00660c5418d806b107e0e1419e81c9028a045c00e426f803a05140198315063a0c6c01280af00d620fc2128385067a2d1c7d78a01040a3f9410180b105aa2d443498fb2828b0c540358385067a20fc60e8a51078a041450584b109c102be18e806b003a009418a833d06360b4c06d8065070a1094057811d0066051439080d9039306941d3845500fa01fc21385f1035e0d0a0a2c385067a2d1c7d78fe5107e307446f8c67096502be057831d063601940358025062a0cf41c284250e42051401d80d9034b34f41cb80151881051618a831d063601ac0578721070a007403280db05a60b4419e84e1023e02ec006826e823f0cf421280d9985e280205dcc7d14660412057c2d3018a01ac0128315067a0c6c5a3820d12ea0e142128ba7107e1e4460e8a5116961d1c1e28489162101ae00e8025017601ac54c821a80d700bc00e80e31b4e069433c806b062a0c7405d814505aa06fc18d8c3f14860fc423e8103067a085c7a68fc7092202bc2bc811f0e420e3429e80d8834b007407180bb004a01ac18a831d028a0b545e1862d0c4e0cf42fc883f016229aa06cc1dd15d22c9c06c8ac2828b0cf4550883f016101ae18a8025003a038c05d81071486369c18d831d00d619e4502821715420b5432b81bf0af205143078297053e29ac07741458802170c312406b803a038c05d81071b4e009418a833d063a20fc058821715420b543c685f700d6042e43b820e820f406404140bb804a00740718da706360c7418a81072106323444882170436042c5a3867915ae194c05d410b9122019419e8309107e2dea083c0e3140a020a043cbc3180d0076012801d020e112c18d810b010e05146418a22828b348c56484ad09c9042e0128c27003a290c085831b063a041c59e8a99089619e410b8fb30cae0b540d285790c4a170c0b44107862a0094613810b067a0c740c883610c1e041c12787210392213c2d48850820f0b5415a826e803b021c1c28087004a042c8418361191a09bc44882cf15ae309c00e8b3d0cf1007618a8087140a32344488c2718de0c740c8831b010e01940128315067a07247ea801d18fa2f12082c10514a20ec45b34105877a0e8c5294087862a0c7418d80250216309c1598145010e112c2078c3f14e5021e390833d020a30fc60e8bd1010d0416390833d00ca30bc60e8ae514a2041c4274087957e2b945918105010d051619e819109d220fc7608ae716da2c94082880d10220dd40a2814b107220bc82888288567309c18a833d063a020c24b8045008601d441f87cd0f8e2a4a13cc4c319aa133a085c025062a0c6c18e8b4704f20acc0858231870a0e041ad816882b329241c0410b862a0c7418d8025168e09e4159883f067a042c0ac8c3f15aa08c41028a4f006908c641f833d183a2b9421282d5054a1ba452b839f01a22eea0acc31b062a2d1c1b281b30462112c0ac8408846330741188c6a86cb0c6c18a8b47063a0b5410882b70dd20ebc031844b06ca10221d7cad5183a0e7c118ca51020e2b92085c31b062a2d1c18e82d3147600d41348231018a25d41088e5315aa30741cf8a511696042c7708b10856720fc19e84e903223b044b88be7164909e61598279167a03fa1cfc819109e20d41b98c66856700941598361976e268c01a42b384f20c7418a833d004a20fc05882170922139c15981bf059e2d641a086270b1e083a1a0c1ff072621da159c279063a0c5419e831b004a2d1c41f80b10322) (ReplayFast.packedGroup 6 0xc6c07f867106c210144b185890992169c84885ac899326bc42780710992266a2c4c58910ad101607f802f06360b540df86710106224420245bd909e26fc4cd87210b7913562d489d2819f21e444d887d110e223444e889709aa19a41578463019d09ee13d882a866324d44a488d7128636ac4a8427b90620abc13d40d992c624fc4ca8993133e266c4ae80d917420abc38c83308c23196452d427d97b2236a13dc82b106a2144420883d0cd215a4230861083c3078413d827c85b30b6446b40bd84de02f2063cbc9177609bc5528adb009e031a39ac7a10e5a1394319472d8a561f2c4fa821f0a021c5e5338138873f1c5c1b0839f0c96411a2c4c8a102ee162238ac819106a204438a884c861334cc29583088e5727bc4c78953136e23d445089c9152e25da390c99b09a6273a350c6810cfa25ca184c3091a151a6e5d48c1f0d350b6e1158bf300fe181c16d86a0882f1f343e287e50fc2105c3f7471d91b2206446b8865082e239a020c35300811bce6c1806f1862102403c8e9a82a305547ae8b5d02a11bb633a81d910291ba641280168dc73ef417646e18cee0ac400b81d101960bb2126c31d0cee0ac4541861d034e11d4744887714d6102c2048c3f06f6005c7a6824c8b3f19dc1588a830c3a069c744859f13851b7e54c867110e61b4643b8792845f2e5c11743d381be0f4a35bc0e31a52290c0788f4c8d671acc04381d7853e075a359cc31013a075a33cca99089619c45418873194e102404089030316407c1f744d98cee1362311c1d503fe304c2c146138ce203ec5fa82bc8c1f043c106460d8af22f2a2e1c60303fe07542e1445d8896117457f4603837e0ac433b8b9105da15d407b81631e9917e668880f1039917160bd85cc8b8718b42cfcd1114d5163e1bf88910b1d16665f683830b1f3f54620458383fe189a2bdc67705620c7418a8d2904d212241f285830af609a433b89c30092170c20e458383aa173c312844f184915ee5db800889130c74244455d9a52037c63e82b1063a0c542358bbd111607440d88225067e1e9a207c40f1c861d02207c62b1ca6017c20741cd98fa073400b40098012084221ac55d0ac10f965d38fe1084d0f8e0c78c7d086a193485483e507c6082e00b81d11c56082a1a1c01707ca0d0a2adcb1f008e31f440f8016835f34a4338819f1b0a17bc54183150562038c06d8b1f080a2e9c83a81af002a03d4258847a80ef17bc3128d6b17e601dc7d5871c896f007437980fe852f2e9c2f7855b052e3f8400a84b68ab718ac5db820689af17bc26b83610c56192c7f0904686ab29246c285ef0f4209dc3d784e30a6e333c43b83550c55151600e861d1b0a21dc824401b803a17bc31281bf00360f84296836109ae192c620839f208d14b62f7844b088e14b4823864b0a761a62296cbf30a761c721f0c1bf04ee0f841f28c4087c31e842f786251b0a3d3406d87af0a6e057200dc5ef0c4a133c296836109ae192c620904707c2006c5f9869e8a5b112c27044d786c2091c60a44cf8f42138225bd05904cd12c66c283e310ee1d9224fc5791b99122e06f801718162a02244c2b105da34a418a8c4f084d11f63388339188d11ce25b815488cf07547f1820888ab06fc2018bb11e9910d620981d11f4e06c2213ce2b040d101663e80171206172c2e8860704550fce32b849506be15e21e9c3bb0af2005c32b848b20310ef610b8421077a195a1e2c46b13ee0f0c77b90a887871efc4fb8d33077b2fd456b43bb86f6240c04743b78ce210840788ad6876719c41d8cc7d215d0e5e2b790c883030e5c0c0438d88060e320c0c1810a562c0419c8cfd0f1d0e5e33882b10a562c043ea86e10f1e104c71b81bf20110a7614e8396875f19b42ff856f0b3a0e9e5d390b481cb11ac07290a8874b0dfc69943a188d62ef43df801d0cda15bc4fb82b5056e222c30690cc873f17bc82486251fc2005412343978a5611ac2818d4314290d962f7866f0de6127a1b0c5ef093d0a7629586e1053a1b8c7464355870a2edc5344341842a214a16fc35508cd0b6617988188567248c855426f82ee05fc44a423193c226244ef89e70efe26fa0ebcfb10509074e33d867f139907265188b31074a2cb20e1ca2b16520edc2c1414b9836123a0a2cc43107626fa08fc13318f904565b185ac821726ec42c89a7099203ca082c573129d03ce5ff885881b32684470895d1c1e24fa063c0d111c102be246815880e3213c4cd89bf12d640cc44b406b90a6215c2ec885880a31244695864d1eb500ee5958c1d170900961848762803b0c54012801d00760c7418d806b00e230fc0198087107e0cf40288385187e30bc60e8989112e30cc47640878896103c42d80ee80e3009401d805100e20c5418e831b00d620fc19e80f31ade423c312407180a20c5418e831b004a0074035803b107e109419e84dd010e0e140388c3f006603640d28c4b089202bc3138a0502f502be14b8c650c4630942e74071870a041452a860f018e114414b8070810f13742028a9908961594469818b0a5a05ec5764051862a0c7418d8025003a01ac01d883f084a0cf45a38975010e014461f80af04623f6c5e18ad50c4e30742ea8b4b17fa2d82057c315063a0cf4012801d00d600ec18d883f168e021c0288c3f015e0b5415286e902161e4c0b48bd70795042e4ba8425067a)) (q (ReplayFast.packedGroup 6 0x30740a24151803600740038d290636039c0df81b308420db40a2c965052e0082098c91d0c2d00860cc8230800f0514169801b063604c40a28425048e001c5e380db18fa00841f28a3b17bd04062d489ec804300747158824800f006c00e814506360314098802101b604040038467041a082401982a2804313940a88020828b006c00e8d290262109412381b3028a08ac192c0f118f9091e40387e50fd629143f7422b839e006c00e8d29037e0ac418d8bc50456240c1f382470be21892115c01b003a34a409881b3028a03c400d801d063634a40df81cf02620bac0d98145034a1664513822b163e0c940198bde864b152c2d14145884a25947bb8071183a05141aa429d8cb230da134c51b0f59066673789e68263006c033812d81c60a72003c1d103aa001a033c01d063634a40df81310b1e185200dc31b0036069c033411583223b04274827b04de2cb2033c067022a006c0e78365074a16a44f4899f1382262c24189d2822b006c0e7836501ce2982033c01b0b1a019c0718065039e0d94062827b074a196435085a913163c844e94067803611a40e783650cde019c063c2b11a5202f60df83f280cf006c0e78365074a02f40d98da700cd02f632c86a104d20dcc46e89571276263410a807680cf006c33780bd05a900864b180970b7a169c08a401b8636019c06380e3003603140818065064a078c1628e6509c20e1460e8ac506c20b5c158867104460bec1d98b570e1600840cc823b02590d8660e842502ba1a8477083558b52267a192c1cf018e019400d806701c60c94158847d160a039c1c14325818a0c9429584350892350c10f4325983a0ad406c886b090e1d0c61c81af8b520d520c0c86b1d01006e18d8067018e038c192801b03020e7c1b081ae873f038c16d401b864a019c06380db01c60e7c2f78d8500362c7c2ad8c7d1732089425885ca873f0c9403380c701c60b6c2958d430a06193454a435592de226c4e0809312990c961cf81ce819f25ac1928948818f0c6c06380cf056219c41118d2906aa03ac58281b30ce20ece21286a103d639946538c1d14b60cc21d2c98913c225ac44b89bf06d604ac1e48d2c86ab019c06380cf056219c469481bf06aa06cc18d8065044611f40f58ca712c2039c0e78c1d06620e0c7328610870719c443988770102114405643558636039c1de415d93c225ac4a484ab11d9033e0e780c7019e03ac21286a106360e1460e83551cca13840ae81b31fb62d5c5888c4306d728344f0415d80ce031c07584e1070a0b5432785e30736057425d435580ce031c06780eb183a0e140e7831b0a561f540fc82d5036606fc7ed84030a020f1c835833112b21dcc3bc8c390e7a317c1fc843b203e18940c58d06866327844b588ed135e277c10a838916a903ae2358025804a34ca067c0c70636033c07582b501b221ac4b082b786ea1bf2075c31b018e073c06782b501b2039c1c280eb036625643b9877918721df43a58c5f06623be44da88e51c1e257a15ac98913c225ac44b8949137e23b454b89ae81d70b5432a864f0ca60ad415b887307d60e6c1b58016819f031c18d80e712c2019c10d80eb0cb2033c0d9826906e6261c440897f130205f42868ab884d3236c2d4877312de27a44e0898b0ec223ba067c31b05aa0a942d4896f13d2226c4d989c1131613dc47740c78636019c1348d29018e033c1aa8361899e0f821aac269019e060406382da83031e840c040cf863609a43388361039d031e33882b1018e033c4fb40c78562031a184c9b3133e13144e942db870a39942708453007509a60338269039e0b3e18d877500360b52134c3a50636031c3ba81ce81d726244b588971292273c4df88ed009e30ea063c31b05aa06fc06382db097e033e32885751b5d031e326864b092a22447ea85d10b96181c6b5406781d6019c06780c7056219c453280fd9436240c50940eb819e019c0638b050ce20ac469481bf078a138c075841306d22fd409c40c7818e09a407e8e1b09c60c6c0c880c500ca09ec16c8bbb179209bc353427b83221c52134c0c7019e019c396863309ca14ac6a18e28818f0c6c06780670d4209a40c8875d1c36138c398827b00ca031a134c0cf00ce1cb4319830909c9072613481c8853b037c07d40e790021f343f287d30fce039c3f741c994921832067c0cf00ce184a067c29d00ce033c062831b09921a1c38e893101b20de443584870e9a1b6c0e440cf853a1324033831b0d0e03642728f77070a0dd42e480ce853b019c30980fc83932eec0bb893881fb417c03380fd056234a433881bf005e0ef207ec1c9037e03f4502842081fb224407e42978cb209f20e4c2d50c9e02f615a80bc80cf019c15882b50c9e0b3c05ec1e10aa9022e03c83f480ef28843cb4067817a0a5c03381cf06360d52033c297017a0b5414e831b00ca06fc0e78735099e1ebc2f78d85096e01dc66381911c36019c312847d20d6022c636887503910a765f68383001e115205ec29706361efc20b80c500ca037c1d9829d03220b6438a8bbb017a2f2220bc297074b11ac5de83a4880b2c541c4880e852f0c6c20280c5052e09a452484d70636258c21284c90b121e8c3a585a70f810a5e20280c501be0a5c1d987cd0f8a1f943fd87ef02ee2dd214bc40505a6101406f80c5082e31f418d81cf0bde411c14b85ca880b) (ReplayFast.packedGroup 6 0x112c31285f10da1017653280f50039003e18d8007039e0174158847d001e1874043859f000e0ac423e861d010e19c46e683bb0af2003412640878bde36145358aec801f003c02e8671000e073c043812d011a1b1c2f182d3015e036c688820a815f19c4532408d839e0174338800f000e021c09682b10446072406d82d30ce20ac46888ca7015e005c481808d138502be00a81d10de606c2043c2b108fa02ea007c05d056211f43388007039e34a40df80af010e02ec23a8231001e127c68840bb8bde36145358624815f09dc36383c30af23444209408780ba34a40df81cf0ce20ac4003813d010e02bc05d84e1194e07ac25d806f1b06240c20640bb8562001c33c80fc815f19c415881eb017602bc02187eb0f9a1ffc1fe81f0810f17bc04340bb8dbe001a02ec1cf00ba069c2a280bb084a06bc0ae40bb80ba19bc2a7846901760b4c09840bb839e0174337800708d234ac05d80d9017a0b5206cca05154102ee33785ef095a1a6202ec107018a073c00380d904ee1a8402e80bb1cca109403b838702b9041e02e80bb039e001c06c827700ee10940ae86c709c23994083837503663f6c1c081ec80ef1094350895d127e2c4403b41ed8d422d5c6218b10820f0b5432a90171f65036606c80c500ba02ec21281ec81b302ec02e80ff039e0b3c06c80cf90d6033c4b182b6817703fc00381cf01c6041c05d82770f7e2a8416a81bf1fb60f0c0fc844f088e10046858a6b1a0e21dc34a8583050107e63df86250bf629e205dc007039e03fc071810706da017405d81f9087601bc12780450dca1f843e687e507fa1562127c963000e2a8410b82d5092206cc261829712d6225c4df89af0a66273a0fcc1cf01fe038c05d800703f2010c03e888483f303fc00381cf01c602ec55082d50c4a17ec442824f0c5902ee00380bb0bde06fc043c52d0c49017607f8007039e112c54c821b04ce14ac0fc901f086a0b540c5805d010d099e54c821b0896099c21a82d10a6221dc31585ef0d223cc44e142679532086c22582cf04f2425456a8c3f04ce004c48c86ac84cf2f541f7807f0bf6099a13cca990436112c1c0801306b6102c61f8c830d5906be4b186590d061c640d7409392d6225c4df89cf012634043f841ed92c61e4434181ed0f45033e4df89af019e14344e7426f92c63e5403b812b10f1091e49a82f3106100de3e687e90fca1fbc01b87f28463107400b81cd1dee0d7c04741ed8e8e1d7c38c81d703da080644388891aa222520f6c1e103da00dc0958827128907b64d48d51137907864c989952086265a0ebc95d12be35444b341a9914225dc1a9895308222722067c0cf1619024e4b58949012626fa0a8c0970b5e01c20a2c8a11efe215c0bb8bae80e3213c3908070826315540d481e0822b22744b989c5134240cc42940fd89ca2b62003c31d000d01b610086e30069019e7e08c6880770e142298ec109d200ea010c43f1305001e18a8006803733ac74e4009803a11ac3df80e3177a037c7a6855c800f006c00e831b000e00240128065018a008407a8385183a04546a18ff0804b00741588dcb08e234a40df802508ea3bdc8664025803a36546948677056203dc35e40218036007433b800705621efc2a7802501be008407e4025803a019c05740098036001c18d800900ca01b460e84250262036c0a28151036606fc7ed8025219a00bc2014151828a002409880db0036007400382b102a207440eb8ceb06d200bc20941d783aa074432690a9202e005c1ef8617039e21dc313415180360074003800900da073c09884890c9a42a480b8ceb1c56140c103843110ed0516004813101b60c6c0038145037e073c2ad85f31ad600bc1a14145801204c406d801b003a001c03682b107c6073a098c01b003a0c6c003800900da109460e80651a5206cc0df81cf028a3f6c31180250262100c0b18f9c804b0964835827d0049051600e8d29031e03c422a406d800e006c071806701d5002600d825900123ddc2728385183a01b40628a4907322e0477089930712267a036c0090036007418d8425183a0e142728f7704b2001c69481b3039e1e8c39e806d028a3f6c52d836b16ad05160df84e5031e069420184bb08760fe41e3813199d6141a036c4251312310c4be4009851e0022012c989112e23b44d789df06d6013c1c48ab480431efc00e84550ab90026003846b0036019c0124007803600740038021001203d45e340098036007469481bf000e00841588145172203dc004402180da006c00e80070a9e19dc18d82b101ce02bc06280650042196426c827b04de16a44b7889b03da2702084c01d0dc22edc37440af856234a40df83bc80db006c00e80070562019c6e680df001300bc63e40078012001c00d831b02a203141188425004225945d185a9077e226c4c58dc511dd002600482d302a10026003801b02a2038c05782310012077429e84e704f22e1a004c01b003a0c6c00380e702a2073c11880af01c61a1c06281d7006a091c0e881d5150204c4036843b1e4e0024084424782a2038c2aa423180420dcc2d4898a82132fc4198865912ca2d3c51f8109046104c60eb81310c4902be00d801d000e0c6c0738151191a0ac407180af09160bac2aa42318cb225943d186d90b5225bc44d8c1113810546003801b003a34a40a8814484570d244da41458366))) (q (q (ReplayFast.packedGroup 6 0xd64b1801d000e0c6c012800b006a10943418719035201142d7805e808b0c6c00e8009000e15bc2ff83a700723a5c1c88ab7000e0b5467d8f4c806b004c6d38008802700740048013063a069a009c31d00260094003801d00160542012c01d01da0022009c31b003a0024003858d0016004c18e8963015e017a009c0090636007400385ff074e2d3401c8ab6801706ac0cb833a8013001c012800900160074158867503b20bb40b1833f00fe09fc00980851105004e07d906d08f23a72005c007001624cc0058013063a00940048035008a0b4c158800703b211f418d866d084e0b6c6538570808b03c40228d28806b001c23587bf1105004e00582b1000e076433682ed001203ec83684790a061a5c497400b8636001c336805d0026002c350842502ba01dc21287910e8e0dd45f78c3480270c74004803501c634cc1b6831b0f7e009400380130d4203ac55082d503661b0402f865917b230aa02fc89713ca23b41b589cf12d625240be828b03bd00d618e831b001200943ae800908d6001c33680130fb61efc01280df01ca019c7d986c704ad004e00483a1000d0026003800900260074158867503b23a540b1833f110601fc13f80848027258c012800700260c7401a84251266017c3c88797018a1d1c3ab820103ae3994046405f802634a400480f1006a0094022c2db037e0c74158831b000e19b42708ca704da366425d8883002e01bc1b3840c806b0024009831d05620c6c012800701c634a449981bf076e32d46cc80e680270c7418d8013004a002c067807680270c7400480e30636001c01285c100260114021807500f61b943e683fd0161004e004802501c600d418d80070b82004c550872b0b5e0ad2009c00901c6085c012831b000e19b432b8e250116020c448825f0a7610ac537400b894e001a004c025000e002400e853d03ba0ac433a81d905da03ec0a0816300260c7405980bf0bce0cfc687856f00fe09fc24e84e70ffa386c479811480130094003800901f6002c18e80710d8216bc04b4009804a002407d800b01be139c3fe4009863a009401a831b12c6017c39886590f2e1d5c341871905b2091c10a80091c1e09bc4a28c51128100d6003831b094d009600380bd056219d40ec82ed006a0094035831d01e201b42448163037e100c57d406d8faa2c0436785ff160901ae0128035000e02f433a82b103b20bb4191831b057a03ec836828f0ca2159c2b7836900160c7483085070a061a847de8c4f078e142c618818d14ba042c05b87ed00d617647bf812e804b00d400380bd0cea0ac40ec82ed00da03c4012848902c60cfc7a68e2504fe335c2d24025817a001c49980bd0636001c33a82b103b20bb401a806d01e202ec11182e908fa0c740a080c7004a01d43e687d30fca20043f7880519b604ac10a828b160d00960408445031615940128560818f07640738afb1c4a11ec1b19000817715bc2ff8ca11d2e0d8c23d406d806a001c05e867505620764176831d00da0cfc03f854309ca0552036c4c901f6002c36085af028900d605e82b1000e076433a82ed063a33ac036846b102641847de8c4f006a289205bc8f113de214c44e828b143101b605d80bd063a001c33a82b103b20bb418d82bd01f60a3c32885730ade002c69484950e2602dc0638c4f00da2892063c47d05d20204007809d187e289205ec31d000e007418d866d017a2a545668425094e1a843418719035216bc0ae40bd81fe02ee017821a81630a8c25140af8cb21a0c38c85af0351019e0038e250cda2b0432b81bf14b1017e4ed885280bb096c6e840258aae329c0128903081100965ea85570e81006e0e1834b149a2d4c5234007862a001a007c4450815001e18e80068013250c1798844800f001c007801d06360ac4004801b004a01740df84751a2208c202ec01d0cee01746944025801e007400d8009039e0c6c00380f50b8615ea00dc01b05a6006c06280250012073c007801d06360ac412c8007084a017c73287910f2e1d1c3ab81d70402019c06d808d0dee0744244864b1c5608ba046cbb903c1019e12c84250f221d1c0eb80f300ce0c9c2e385bb0c8e305a02fc31b0d66001a00dc0250012001c0e7800f003a0c6c12c8d29037e109468886b31cca006c3cb8b9f03ba1e643d5843b0c4a3ec461880ef0866221200dc4030035009601282d3004a002400381cf001e007418d82b100be036c1f18d11039a31f400a81d103620894535840e80bf00240e78425001e009418d8007086e017c0c884e31cca14f40ee8b3502f20d1c324879e80bf13940ac815a804b002400381cf001e0074158831b1a5206fc02f8d11034a17e4272845d071a06442728f770a7a07745c68405166900260e7800f011a009400480df000e153c00e867706360ac41e983bb001a0422004c02501be001c046854f001e007433b81cf05620ec40048a99100e1ffc3f287fb0fde1fcc33083270cb2206a012c08d08d2153c007801d0cee0ac46948025167a28b406381bf0c0603dc09e819115ae07fc02181630f9a092c058408d815e0b4c046800f003a001c01786b6811b003c00e80af011a073c00381bf148615e418d82bd0c9a124443784e6815f003c00e812d1a510236096800f003a34a40df800706360234078802f03990236007801d1a5206fc5f08491000e073c07d84e70016) (ReplayFast.packedGroup 6 0x96433a809504f902460308007180a098c048853d03ba074c099815f09aa09d45ce8319015d09d60708a43180a0e6460184c30cb236d43d5826d03720ea45a1426d925a24441a38eb482bf30141184133980a16a411889c0812303845218fad08d60c640788afb0122073a030c007180a19640998061049a057c4ee89ad137a3ad4193831912cd057e003824d03a640e43b48319000e093c23680e1180a08ac0bc815e849f03840bc849482673014127406182660c6403080af1739057e24b809d898602662d4826c80c303846028c03092a07740e982751122130c32c8db502da29b40af809900c202741084133980a11ac13a81331d3909d62d4822513a504ce09180e11a6e301418c8d3306da130c003865904ea04cc32282c7055216044af895712f61b9c3bc427581c234dc602846b0632096400384c30cb2048c0999039066e1da42b4826d04df07640e4426d93162f4c5bf41c9822e0832099c92d122223f428a887a80e703845218fad08fa19c4699846b039204cc4fb80f11c4e02042bc803300e5099e47288f711ce291446c4263980a196447588e511ee132c33d851504c6239c3a48eb484c703845218fad08d60c64078809115f623d42d388ee84571954328864d03b21c3c0f6c1ed067d02be0e880af1be106c64f8822b12e5047e5d989f0812303845218fad01e202440e88c05046211ac69b811f0c96098c0d88fe51d75098e35c8d190be217cc796853e823f03842358d371486301408f86570af20744176833f022e2e5a12dc671150624cc2f1808110ee00cc10382e505ce302c32b8257833e15e2127c24f11ce239447b8eb5064e0c6446c424f81c2301469b84c3063223ac47288f711ba09647fd424d81c205e4699424b87ae285a123c67503b22a2a05bc3150896001c3ee84df102607046918771016e0022058cafb1c4a02c2121c4df0146112c69188d3031603bc2188543021a36ea119c6b10419024e049909284630384521900d01e215cc48b422f8aca3dd42af422581c20764106811700a1076e33a8fad05da076c421421b83b21a4c2aa80f70079085e0e881bd0411082e33a84df0216272c4c281db13c501c633880708403137c0858671015214c40568fad08f907fe0ea829283f3072457e847d010107c61819092819319d417680c90b49075e17487bd015b111404081bb00b602b2076c4df0216076433a80f1139600f40eb81ed067e0ae40768a0283db01fc13f8e6a83af07643878f9d057629ea03cc29b150619c40ef81d701e228f453581bd04a6005c03c90cb110907ae1bd8e1f07b62c720f0c0f1173a005c36e837b1c3e0f6c6b7895a83bf29ac56541d7950619c410380331479073619a8e3a831f004407d413f827e147208fc319031e0f742358513023e3a720e5c1a1038904ce23587c307ba349468c813318fa1ae43488512839311ac29b83d48387387c2e681bf8452005a0dbc3dd215506be26f8564835719640dc8ba483532a6422583dd0816016c128817b0c55069e6c285ef03961ae4328864b0622067a0d2c45f0921065e2ea8cf0831b0f740b44179991a07120bbc2a1036d057633d896c82b70004190415989ba158a0aac379090d054633885ff03b20e5a0a2c5d5216d0506193838a827f15bc13a413d8cf61e42098c1b907d904be2328592825b029422b4105837a0412092c46b177903b62b980ec824330142cb40bd8ae602f208ac4990da5042e23686048213196c2a940b58caa02d2083c681024903fe33f8f2281372a6404d40fd8cc6166a07cc079123902160428c8681e719fc09f40ed857e253a075c1b90485039e33185e881cb3d7471740df85720cd418c89f70b2903663df846b1f91033e7ea8a7e818f151c4dc40c1a15634dc69f835b143502ee23580ba817311ac05c89f6817f218409040bd8576175a05dc8491d3902e60608e9c816f062c0bd400f81f2003a058c1db0bae02be6878f9c81570e2c180409785e22552049cbd70859009e197812b004d02362f6856f0c4e289c48089f881170a341614083800e2aba012c025003a001c18d808280ef01dc32b4085800e322a041c5f50f061b0203bc1b1173901c62ab844506721a72037c2631c721592036c4db1a5d01ae40b88bd099a2302033c989137e0f244f0405f87ae020202ec0db002d01260d18cdc808b259c4ae84c512bd01060d682328077196c3ca403980722504333894c807319a433589b2806f2394027897e806b131c2dd4025800e147200ec007210d004e0be8eb880172e7481440098c5635b458f4007862a001c004867300160ac40ec82ed0026009400e8d9b02c5007618e801c804b0c7400582b1000e07640a08013001219cc17680f506360074023804900ea058c3e687d30fca1f143f786eb031a05dc0958da31001007600382b10ce6076407b80f506362a9c401848903b2109c23e82e10d8202040ac8bc1015615c481a803a8027001c004800b056203d418d831d1a5206fc5538b6500ea1f343e987e5100206343e4400b863a007400481a7063a0c6c0128013006a038c062800b0fd2196c01b400b800e002400e80250016004c01a803901c6031433980450caa3ecc1c884c10a1601042d78092808b001c06d8e25001219cc55e80b91e9a1a6c569403981b6007400480070ade17fc1d380391d2e2adc7ab84b51b9d)) (q (ReplayFast.packedGroup 6 0x1e40e88842815f0044080806c80ef25fc4c3888112ae2604286812e80db01b45218da700be073a024cfad0ce211ac0fc8049151101b60e780af00ca0184338865903b242b407886a102721e5403b8777017601b40678373185606cc10680330c122a2a057c065039e03d40a840658022043c5218065092a11bc01e8017062e02ba032c065017a043c00880d30265047e4ea89f1113a26d44e2811f12e504ce1b68011026606cc78b829682670a6c0ff8a74817b043c52180111f5a02f44214125913627b44e989b312de270408fc17d0996119409581e4821f0044032810181a603d4030810f0201045e45289bb09961ea2087c891191a0dfc5ce8317181a0262080cd330131037e092809881a70a6c0ec80f10412289401e803314863eba063c1bd03a2088405740bd837a07ba032c01100ca290c6d381cf017303c418b823115f101960e780110cb2076407a80f100ca074c3ca8777017202ec05e84948177018433a81d901e200441b68c8d185606cc1068e2d06fe38945ce8edb06b235742d283cb0f6e095205cc06500c219d40ec80f101ea004432c856f072e175405c80bb017b11b4115803d044102ee0e987970eae0774249865709860ae406387ad0cc622243d489ac817307642b780a191f60dfa032c06103b203d400886591a6e34cc1b680651e2e1e543bb8c2b0366072204ac98d023e2dfc4ea40658cea15bc18b80b880230184032801101a6023e33880070d820c8419a819f1c76037c0e889e30af20444521405f81e20402008c06500c2001c32c80bd01ea034c04a853d03a60044062805f0f2a1ddc05080d5011e0dec131808f06f61b340e8860e8143074c32c8797173e1e4438181dd0176057c166841f0c7625ec62687ac80bf004406e80d300ca02f407a81e90142070c2f8805f0d9a2e740f5405f83a22a1402f401181a6019405e80f5012a07740e9853d000e196400887970f462e7c3b68799022e03540878133092e10242618d0c826719643ca877706da236c5ce81b303a237c41858f9c821f07740e986590f2e2e7c3cc87a30eda1e543bb849509220db426188db0aa215f4087826d1229045e32c81d30f461db43cb8b9f0f2a1be43bb8a4303ba06c405d82671ad20db424b8d830986012c2a8834b04890046069806501420044328805f053e28ba008c06501a602845218061017a03d404a849109860c94008410f8cb206e408b401185720e640ee81d30a7a001c32b865f026605cc0e281a1002217342ea82490646043a0b9cb4300be00cc2278a3707562d12099c1b300be00cc14f8210822f23ac47288e711de0b1c079405f8b8a05ec113805f0b95028603080a0821f19643d18d9f0eda135444988a48177074c32c879704ce2e7c0dc815e812b0194069806101ea001c0878095017605cc08b8f2d06f60f64618840c817703d405d81111a7d02ee24680ba812b11ac0f48094821f11ac069806500c202f407a80070cb234dc5218d3309860db4087864b012a045c78b87950f2e1e8c26a8777173e1b643b688db02be06e416586f510c9045e00381731e5a04cc72784ff01dd025668c86b9012a3cb410e410f94863eb469b80f5000e24344fb810f03a207842bc410f85da045c0998b97061a0cfa069c065039e02f600380f501a602f452186a920190406712900c8143001c190406580c2019407a81010cb203840038101039e0284338890d0ce2178c43b810f0421040605080dd1c4a03d40ec8671000e066c0e580850465028600386590142073c08080f501c104063388d33191a0c8415c83351816095c4fb40a18d8242b40ec80f1027201dc4b180070cb21e543c887970df21c0c61c8b890b5e13ec39c88a11256028427a40cf92fe263c4c3898117260c1a04ec91b120a1f4443840778daa34cc570852119461522032c07700ca034c067809d0449033e33d8100813b03d432c87a30eda1354067809d1a7d033e06e8c8d019e3cb47d5854108721892069c0dd000e03d4712900d002a071405e406580c2001c0698065044b03d404cc65901c1019632c86d51a6e34cc261817900ca04c43d1876d01321352098c67b114a24b447b81311321034e00380bd02f2034a05ec67503b203c4106820900660d3c7128a8b0522400203bc061017a073c06e800701ea389403b81c5002a403203bc00703b238940cd8675044a0ae44e3830b00ed066e23580d91db60c8205ec007017a05e40e780d383361252063c1d3018e229406989dc846311b411540bd839e018405e42258cb2074c3cb8757173e077429e845304ce057c0dc8b45172622844ec89b712ee410c4e4415f925a246c488834911f902f633a800706420ae44e3830b017a1084605837e826711ac74e4061863e0182048c67103b218242d24061980a001c0308671012208c42d4815f121a0214099819b0cfe26cc286827482bf057c38081ce8123001c6028091049a093c0e5c659033603862d480e08123024460286590b520894070c4d51382262c4d9843d060d02460708c051a6e34cc2358c8d04b609bc0e7406180c2024411880e1180a072c0ee81d304ea04ca118cc050462135213ac1b301c2290c60286590f2a40e43cb87770ed21d5c79a8631078e098c24b84c309e1098e0d9800706da1aa40e2900d0342174446d41cb8366001c32c8d33063224340e5836d0d52) (ReplayFast.packedGroup 6 0x42b4008847d01e2073c58182b9066a0924772853101020744338819f070608b403480570275002e04a831700be002c00380f506aa0dd432c85a913663dbc057405f812a0c5c05080f50016001c02f86ed01da3c5c60e809f013a244448284c71495027678b86590f2a1e4404e87770e061d1c5318d690596038204fcf170cb2242c47089a10f2a06e479f405f812a271c1998323014203d400580df013e017c06c844506ea19643c887470e06038404e82cb01ae130c0b8829d0c5e18dc79c8f9881b319643c887470e06307407080d701b103862438efd08c23d0202fc5af00bd036618c862e813f001c7b540958142002c06c809501c20a6c0728671150621cc1c18a3d015a03d404f8cf700660a141c28d6f0035039606c80e10536025400583550c4e175400085a9136627b44b783271c6236cc73640e1839e025606c80950536038204ac0a101b20394174809481cb03d4005800704b2037c27d85af125626dc4f982a9098e198c08440d98142002c06c80e50ce22a0c439838310ee020404f8cf700660564512839b0f262d7a072c0d90142002c00380e511c6002c05080d901ca0d5407a82590b5226cc4b78e31098e0aa408440e584b2001c07a80ed183a0394485802980522442072cb4701d61964072895f13760aa41938c1681cb096423084c71da6264446e898d01ca255a076c8670f2617dc43b40e5864e0392075c9a711c2257458889a1064e0aa42b581fd192e1754075886712f9036600580f50b5e0362072c2a91769036606f80070cb203644db8f63015f131c05740df8b5e2692069c4611481030633d8ff8817719645d640a181ea02841ba80d28143002c0508e65000e02ec14d80df01c203042d489250e3e27a433e809c8183002c05080bb01be0a6c07085a91cca274c4d989ed0d9637fc3dc87450ed20302070ca2501e200cc4f5824681bf038406f89a681c3265c4c98e650a2a198c18f888702fa352c18b8fc08177002c05080d301c224cc05d40e1800e038437680bb800e16a405d40e19cca3c5c32c809d0f46246c48886cb1259034e00580a101a6037e499835481a7265c4c98e650cb202f44d340cf898a02f2060c9b30612034c4f6405b88c239ec2dd403d818200f471285a117ae0e3c02d80ce8143028400585af01b30dd44d240d38a2a2874346405b80b6116c20440cf97ae060c20640c18412389454589850b4213bc1ac8590817b198c28a867b1e4a3b6205dc6591ede0c24057cc430c7a18fc44f8580814316bc0e789d90016269426880071256017c04ec6591dc20b2c621405f8cf61a044f990ad12ed010648d8e511215004633881cc8017004426f805f0186028c00589e31a46074407a8243053606f40638207023240a2005c01100be030c05184df01ea010418b829b0566028400581d50139002e14d8217041e01e400540a1889203e431540418022017c02081d1173a004402f804103b203d426f80c300de001c05186592052123c0bc81310142080c08c85650abe10ec285836d015e19247eb87ac815f229447b8dc513210286108829f10ee11245e78434813b150c4d5404181ea028c26f8007008201e404e848f02f2083204ec4df08d6043411740798186001c358405f8022017c03c820101ea03b40e7407980f2004433884df00be024404e81d10d9a2e74247835f05ca0df204ec01109be01e433880a90a62017c04880990376083a04cc119025a159204ac1bb0f7a241c04040918ce2137c054853120521954237846d08fa00f4544808080f3004402f81cf09be272c0ec80f5014208c40a5900080bf004402f81cf00cb03d4105405f8022017c06184df000e0194338858d015214c40368d5700f202440e881d5038a2a1c0404091800e08cc1078179025a12ea03cc0071aae01e41198f13040613f203cc00702f20814534406d800e42b419040658022073c02f80dd1c4a076407a80c3000e137c03080650d622892032c67501ca336c1398f9d02961692030c46b01b23b6c159405f967a010410581ce808340a423684df06fe125a008c06500220104048805f150601e40e889e3023a1234030825314ed018614d821080bf0044048806500be010403680f501ba018404a831703ba3c5c32c811f024a1e5c5cf87991cd2045a04ac29b062e001c37b81bd03a21ac41034077800e1b340e88232809307e4024805b219501b607a81e900da11b40f5404181ea0044030809100ca017c03b80950cb2038403b83170d4219c406e846b0bc603048668a1b00820e6c261811d091a046c48182a5000e0a6c06286590f221e8c381876d013a0b340d982551df6006a04ac0f5062e19640038f170f461db43cb8b9f0f221c0c14d80dd018a057c04c846b0182433426183c7012a16c472c85d5189a084c20f81b304aa3bec312409180be073a03bc06d01ea0c5c06f406d81ba1b3401e81f480bf019406e806d0022389407a81d900ee017c0859003053206ec1c7809080ef0194036801101ea02e4088810a80db004403280dd1c4a028407a81d90cea01b414d8933046240342d0900302dd01b6030801100ca037471280a1000e03d40ec865900da1a843ca8777015e01dc1b98c2b036608ca057c1110181028633a82b9020a280a036c0dd1c4a01b418b80f502a208c4088848e80db076405040658022019403680af1486)))) (q (q (q (ReplayFast.packedGroup 6 0x1abc015836b214d017e00584431d5623b44f3867b0b561aac4ef85d50bb219d40ec905513c1016e11d8b4880a70db43ac876b09e101162b6805a802f19ec26384611482198c1458f1d1a4e1e8c3ca868300b616ec1bb836f0eaa1be439380cd05962e54122819d0d4a1a8c38d86b500a632541a686ab064e31741d184a48023196c32e89088017002c02f8011001a37dc18a87e5004a201c0b1831b064e05dc3e94011808a03d402f831b00d60114008805f0016005c8438065004a3c5c0d9865905a601a47a89099183a0a7452d856b14c501a618a844b1e9e032c0ed40658cea421c18a8092802f017c022831d0016004403582b1004a196418a8d290fba096406280db01622bec712801710d20d8c1ae836701922e9c2e880b3210e425460e81f716720604588404580be0c7402f831b00ca01ac008805f00d219d4022808480d301ac02f801100ca01a469480f701d101a61588ace80cb017c18d800b00ca070407d406580be0a3c69440458ca20ac425484728023017c18d801101ea002c072801100d6011402f802505620c54034404580be0c74012800b0cb20c5469487dd04b2019405780c501421a0c02281fb03ee12f2008c05f063a039406c81b3001601bc02f80250cb2147400883150b0a023412c8fdb0d061bec07c8191102e202442e88b91166231c068821515a100460088677001601bc02f82b1004a2d342c383151e2e19643cb8c390b66232c42e88b3118e2bdc45f401180be0c74005805f004a0c5400840d9801601bc072805f004a0ac432c83151a520c7412c80c5002219dc06c8ba700d6023440586830df6037c07580f983f60be4418823f10a503ae0c888091166231c10a8b1880df01bc45340df8afe07dc40b88c1117222cc269903681b30c5415882ed02ae02567ee884b0c5901ae005851c8023096432c806b002207ec0fb806f011a0be404a8ba480cb19d402f802504b240e43d9809300c902be43288eb11ee23944708d4d11b1028646088cb1172015c45e406b9012196446088cb00d6233445e40118cb2004403782f910b22134408883102fa0c9c14385ea80df0be440c401190122304465801100d622f441b88b280d319d455782ed0cea07047a78c751c4a07b2032c1b113a901164b3804512be02f44bd405f80161cbc057800b01be01940058fa1063e002c03480a1210e030c7c6851d1eda017c7778f0f011a39d202fc00b0142421c034818715de2b24225879310ce3f0c02f850b18ae17543318e7518aa15ac7bc8dc880cb01bc0058ec31f4219ec05080690cb2421c0328f8d01ae036477787910e8e055423080f51f8503664b484c309ba16ec7e140658016421c050851d00d2196426f80f500ca0c5c7e1805f1dde0acc73a8c7111a901be072800b01b23db47618fa10cf619640378f8d01ae24f2037c00b1f4202840e3867b00d2137c07580f51dde01bc02f804f1cea2ac42b583b9053903ae26f842e8143002c05080df8b6622a2050c0af014102ee10a8681174a0d1465240af80160394548851c8143028418c80ae80bf147433a8fef00be424a057c00b1f42028403480df180a421c17a88b9063e002c45982a9064e19ec32c8f6d01b240e465286830f6639d43848719013e02bc20f88c50cc202ea072c00b210d02860058fa101ca0ae407582f5062e19ec0058ecf0cb21e443a3876f1eda01a428e80a11cea35a472d836d15e222e2050cb4d014103ae0058fa11d9e3f0c32c84cb017903960ad80df80163f0c7d0867b1d9e40e43d982f501bd03863dd868c81bf0d2445940d985ea229a059c2590cb2217445988cb117a2a7c45f40af916605047b840a1873a22e204fc6751fde2e9c40a4095868220c2034c00b1bb1017e5eb8df480af351c1a3854c8023198433188ba8017001c005900f0021006615d81d1034606b400c40518bb21eb2008c00b000e014404f801100ae3d9402f4011800e002c02f8007001601a404a80510142004404f805703b21a4c1c980af0c82001c753867b06ea196441d87a309860efc39e89691e5e28d2057cce30da20fa2034c00b00ae1bb403440a58cc609a2050c0510016027c0508b3d08d219dc0ec80b30d261c8c2aa409f813e001c005805f000e002c0ec818f062e07142aa409f8016027c03440a1800e002c02f409f800e002c028809f05d21ef404085af04ba17d443b8284813f002c0ec8675013e0cfc1388a8e813f3e2407d4069800e017a028c0070016014402fc5a910a20bdc4924051800e002c13286590cea0764028806900ae1bb404e83930d263c5c3c8874700be271c19980f709721c8c203405f800e002c3768095013a3a9c32c821b00be196430f82f7064e242c46887371da101a6028846900d20ae407b8afa80d3014402b809d0016001c376821b00d102760ec83931ba217d454188770a7218a40528a2480d302542b5867d04ca1964753805f05ee187c468832702fe27f47dd85eb0876217c447405f9062208c7e2881880a3002c003865900ae1bb404a80510cfa42b44e38ea70646017a028c05700a21bb43508007001624cc03440959d4a249a034c6590f221e5c3b78747173e057c17b884d073a20f2028c00b09ce0764147805080bf1e5c5cf805f05ee3fac48d405f909a1a344204057800e002c2d7825c80233d8441e400b805e028404a82b90016) (ReplayFast.packedGroup 6 0x30e434784ed0de100ae0dc81b511f2001c45740218372330200cc5af129100560dc82a9042a35a43b9877b18721bec57983008023030c18e8dc2801722ac458400992063ba2001c02f000603d401040038016000c0038009003200ac06d8e250cea004400a89d68023000c00486750016001c00c802b01c60ac465380108057000c0038009005600941588315063600cc33a82ed1f7a0252019c0030562020c16a40118016000c00380090056006406d81f31c4a038c012831d018a00cc33a82b100ba104c05a81f106064254158800b062a0c6c11180108043002c001800700310026001831d0011006e7c388b71172008445e400980060c6c005801b1336000c01289e7135e0024263867b018a16ea019c00b13ce26bc4cd8057139d00260058003000e23b400d802b004a0ac418a82d50066230c0e081b302ba109444b89df13ce26bc4b58287095e02144c4844b031a00244df85d50d11006e0158003004a006c00383150fba038c18d8033016e3d4484c4033801623b4461889713ce26bc0cc89cf050e1a340be8dfc80570074001401b800e002c00cc8c305f2213a008c89712d626fc033836b02562c22001c00b0f3a00440008003002200f4005829b0dde00ac3388a8310e6028c00c86c1147a0e6c0568cf708a200cc1c2801a8057000c00586ef002200f44d789e70cf601244cd893708c205ac01540498536002c02481d1037a031c10380792051012626f80c3062e278c44b8e6f12d60acc24d89be807b002c4d789cf1d5600440248989007a278433e87a30eda132c3e8831f112d00f60058003007a1c7c4f340498016000c4d78011139e00f44f386ef123e3aac14d831f112e01244cd8f0d1c29012600586c113be2a0c14d81df13c215b418b896b055203cc02489be807b002c00889af0016273c28a866309961a1400589cf063e225c0be8d4b062e0662010c3711d0d000e005803d0042000c02989e7001626bc4cd8461126e017c0154053800600f433d800b135e266c230893700573c744c440038016014c0108011007a137c01589e70ce2024405480dd0a6202640dd8a250a6206ec3388d57041e084453482e5000500ae0108053007a137c00589af039e198c00586851d5600ac75a89bf0dfe1e7a010c011063e002c01e8eab13ca26bc4e780210996019403481ce807b01640058053002200f44d78061126e073c0eb89e70cf6247c44b80d3133501860088053007a137c4f181bd0216080406380772051016618f8010807b004418f800b1d56273c4d784cb13ca110c01e81cf00d2018402c40698886132c342802b01cd00f600589cf135e132c7558443007a01964f381cf00c342b40a888471cba225a01ec01100a61a14030867503b202e4078837b007901860058be280b3274444c89b1124226742218e1480a7002c377401995060e0a008c01100161e7200bc347032900460058011123e002c03540118016006402980610022247c00589af1336118475784c7002e01644ef80ed12661bb460e88631a4d01664cd84c7030e199c1c4806513ce19c454188730f4a0e0c040850b00b230745fb40658cf6266c26384610f2e349c3a78c1d103a380200bc00b135e131c23088ed13ca073c00b805f215a05444b5806913c1005e00587f70ff20b5c00b89e68057002c015405f8cfe1a0402f40618032014c005891f01863aba029c00b0032014c48f89af112e01844cd80d7098e01944ef89330dda218c2dd4065898e035c23084850e861d3c61c86670712303c285806513ce19c44398ee31dca01cc191896b06d6325a032c4c708c219ec52040618016247c7578897135e23b4755801909be028c12189e7131219ec331804f0d061b6c0308153018a0b2c69b84af137e0d1475a406182da0d1c79c855e80a7002c00c82d700a6004448f87f90fee23b44d7889713ca266c23080d7098e16ec00b8b0b0cfe279c02fc96b160626fa029c00b00323aac48f88ed135e225c4f28eaf09be073c4e5820b00da26244f3804f087e19ec3c883ff00c21d4c1dc83a3094226fa022ca9d0d15004e33f801280570c8c4e381988033002c4e7800b0f36002c48f805300ca017c0158019008a11c429a809d15be3bca022c02b003219c42f1893307361384732865d001626bc4ef899b0712199c5088073008a2782039ca830ce217bc34c850b010e30845fb401980160064035c0f51d5d006623586710cba002c48689af09963abc00c89e10cfa01ac0908073191a096a00cc671121a11ac0cf8019066a0c8412d8120805700ac00589e4811b132c21e80c0810b0dac4f0856d0bc2223a029c00b123e002c02988c280d30aa432e85c7059602ea029c0650056002c4df89e51d5e01a40058eaf150619fc042899b08c6023444b80530c3a02040c2803315ea02fa029c463126626bc4ef850d0cce38041c48c090ea21d4c5fb805313110236231867f148102160058eaf0cfe19740358319180a25ac49989af0552277c2868465181e03cc3a885670ada1d644f083d1121d01ae0058897011e05f4559898880cb1974035806480df19846a5406b801601ac034c4cb00d101ae00589e7001602f4034c0f5135d01960058eae805716d4015800b139d00ae015805f8016230a015c44300be19c40058eab123e23b470290ad03b225ac34082a90d061aac38c85d50b3a)) (q (ReplayFast.packedGroup 6 0x1a0481387910d061c943d9876f0db61c6406c8055125a0c9c1a490230bd6000c488828911f219945cd82af0f0e3a7c3c48e0f1fa208e410c85170a3200fc0918129027e00f40a98905175601942408511028205541e382df1e0d015617e811b00a9056e0a0810d008103ee18b88fd0d0200c40af86830e3221c48138769010605740ad80fb1222058c28584cb1125058e018815d02be0c5c47e868102361a0c38c807310e2409c041817d02b603ec3b48099021a01042f2415b862e23f4438812b02b5057e018831711fa1a04438800902561a0c38c815a82bb0c5c47e86810d061c64091815b904e029a04cc50301310566282809882af141c04c41558a1202620a8c3dd0131052e2938098826f04dc04c4135826a02620a1c477013105062388098814b036417d40398cb60292018c13b00e605042ea8031007105060a08eab125a0c5c47e832720ad05064968665014d04fe28585110a2a02641e78910827716bc032405580aa04ec11a83ae827708d47e888fd0d0204ec5cd80a682771c6405f80648273044447e892d116a029e00188f880c7046c0128871019205f403180a708b22a8a08ec2c500bd033e26f89e280b7047402d8ab5046e2aea02dc0cf00b504ce00380a8826321c4097c2ef015904b606c88b28027132c009412582122342090c2a9054e24d208fc5350131047659d8aad04722cfa08dca91023301a42d48064822f036445c4111800604444a841158f663002088c0d905de231c0038926821f12cc1ba81b91df903d649680f500e504362358098820b0e645eb90928207140404c40bd9c52026204dc0bd1191006618f801f030e0c64061801900ca04240dc8003107e0b14051825900be026c2af850b06ea3cec31b829c81370b1412c809b003e130c26e8103020a0162084c0031bb50416032805f06ea1184769883b010e02645648d110a521b42081c2c501e303c40324019858a0c6403280030b52006456380f0820319743cb40fb9c66026204ec43d0f5501960328007013903e6003808e8013002404c40f58bb2249a072c73301c903762ea85db01b9026607a809881ef0de4321815481eb001c06c88be81e70de414e40a7814e064a078c5af00e503b63368069004a16a404e40eb804a01ca008c01112a103a64b581b911f9039e0128007119606d44f34085810a30a2072c0850d7d038604286c481bf17642ed892701bb42dc03440db8cf620b206cc2f103c601da060c0c1192d03461538704819f08e411e8b3a819b228444e85d91149032e32d868281932414438804f11a1031e061801e817f19643414085817e0bbc3ec8007010a1f3a060c71901c102fe00187de817b001c039407f80fe092a05dc88102fa261a04ec09d123d02e642e817d118102de6248115137502d60c5844d035d02ce26580c08163144478840af865e3b52056c00310f102ae00184148153000c18740a380063d2a050c0031dfd02760018e668137000c6e040058c02001204cc0031e8500f6193803c811304fc843408380060b72038c073000e021446440098012020c575860b0a56098417487d5088a01c2004c08305d214ac31a821f04c219b40048b05013101c604e901e8013020c29582610cda3e1418c80090caa41841718a9a8013020c33687d50632062436b852b001201c412f40098112020c0c4852b0c6a19b40044089810619b418c852b1f0a14140018a9a8107026c041901f0faa02240e7409b96021b0c32690610f62356a01bc0371111020e00181cf0106026c04180a1039d026e01287a10a561b0c326850120c2035419d807f003e035404d81870e2d02863ea85fb013b228c00f4083839e14ac34e869f0c9a17ec2fe9061010613ca04cc30d04bd025e20f8095800624d2049c02b11ad02462b5829c811f232c001809681131144683400b8006002a043c0031e89021617880768107062c00f408189ba007a015c02b129101e626887a880ef000c4a480030b6622ba010c103003d00460088942803f008400f407380061492037c6590c6100ce193803280db398c495406b879210a2034c003209a147c00388c480cf1994197881a80cb000c1fb40618cba409a010c0070041017e0018f0480bb21e406b893e80b3000c48882ef128100fe01f8cbe80af13ac29e40538cb6033a024c003067900e60018ec88043000c7c7401f8006370a00cc003209900463f083dd0032254c849894d003e069c4aa867b0022235c01089490ad200ac01c829d127e0db4235850e8043008449f89490073007c00888d70032254c0d389550cf60f74849894d0ad200ac1ba829c8043007c00888d70032254c0d389550cf60f74849894d05fe0db44a4856900560a72008c01912a6007c0d3895510f200444a283dd2126253418b800103ce25040be851500de0eb426181b7127d007e00c89530632007c18f8276803f0f7400c8953212625344a4856912aa198418c893502860c7447c82a9003e235c0158021127e11ac68589130a16079c7af40218022251418c893505520f7400c8953212625344a4856912aa1984340802b01121fd414e876908be0db423f817480230f7400c89532126253469a81a9212a01244a08039063a235c1b68011063223e449f893508c22524010856915ba1dca024c3dd035205a201ec645015500ce32e86810bb210a481387970f66) (ReplayFast.packedGroup 6 0x14c02c4001863e032400480010141002600d805f01b6006c730811b015a24b401488fd064e00f4482844b023624b447e83270062002404f850b0226004a01ec009023600c449680bf0a16027a014c11b0062002403c8028802b06e400a8581007a0442056c01b0236028c056868101b6006c7308327003204043d18c390e961bc409180a9090e401c22f86391e720262056c01b0236028c00c867b01b6006c73087a305de1d2c00180ad126a040c18b8079128103ee001883e81b70354064c01b00bd000600d8e6102360c5c12c87910e8e03246a8800100b1032600d8e6101f602a606b812e80ab142c064401b800e046c06c80771172232c33283290cb619ec18d88a700aa22dc065871920ae175418e80a901b622cc03c801a81b719ec32d8e0f212e044410985cf078e3c6a02ac31d000e036418d88a70236232c33d88b90cb601dc194866501521e7c341850b0e32015418a88b280ab0abc06d8fdf020e048c02a81108207035c08141138b16007a075c13b023603aa087c8fd01ef000c7cf40d18cb2415c31c89468193050404c4079863201e2053c003019102964858081800e045a03cc0a5014e01e4040896880f30294032811b000601e4162802f1dea0bbc089893f12aa024c1bc867b01a20386322829c81a30de41668f030e0e1d2c07b40a7805e01e41628003014a029c089811b12aa19ec49f865d00ca024c3d187910e961c0c0878d1e814f0bbc03c40a58276038403c409b8a16056203cc315005e242c4388e610026142c04d852f023e020c33f8078813700bc73080130a16242c048c92d0cf642243d98040805f04d4017408982223c5c048402f88d2344c00080650b5e000c04489530126046c4aa867b005e029c04d402f8112000c03285af12a6046c4aa867b0002024c04d810b000204640178b4d05822d1a044c089000e000408c80650b5e00bc0528111169a034408582c1168e01ca068c089000e01942d78073014f04642f681651295029605280010112001c17788d0814b022400380650b5e01cc08d80a700ca15ac33e8089000e1964001829d037204da044c0030112044403285b3115e000445384691a56123c062836d01a202944544137925a1994093413589b6007a093c92d024e3ce400940e7804a039c47b40e1858a01ca05fc03111a224b40048797187204d40328013063202fc5a38118817f23f40888fbb119e22b418283c701c1027e3cb8b9f11a21e1c3cf88f90c76198403480bf013e044209ac013064e0c6447e412d824604d441388fc8253001c09640f38c6e19fc032866500be024c0794127865223e2058c67f0a2239f40588f97078e065a064c99101923a7c49d410388c2121a076c0d901d3232c00380a281c3048c0ac404b80961eb206fc92d122200e448540d586ea0192064c98f0bb2264205fc0650ad63aac14e8ca501d1029e602801e814b153c00f409b81220442036c10d0921018e6ee8b8b13b900fe0868102802703ec4688013007e2414064806300e60a2c004879704822e7c109800311f201b449680ed0d32175421f86aa80db01cc74f85d501bd002633d867f001224b2031c063023603ec496867b0026019401f80c9120a05b41b98e9907fd018e03280fb11a200fc4828871023624b433d80bf0f2a1cec36d90390f6603240a78123000623e472583731e3e0f1c2768158807f004c01f807302362b24496816d00ca19ec81c87250f66000c47c83291d3e0d342ea8283188900fe00980fb11a200fc004867f1b121c9403186ab087615840b69023064603b434e40638baa03b434c403f81f623441458619007e048c43887d7125a19ec34187970e4e2e7c031812700da03d42ee85df01ba084c1208147009a408c070832900421c34052406d9d3e029a031c92d0cf61e5c5cf87950f021864468805502b2012c0318927078e04e447c88e90b7e0c8c1098928809724b403985d501ea176c0254063925a01cc74f8e0d0baa03d4025c06902a233c201fc0f1002603ec438811b1592234c225892d02da130c33d86830f2e1b6c3ab814f029a012c0628ad508160db41e3832101aa2fe427c890b167a2442009c871010605f401f88fd0026018c03687290d061e5c35d87690db61d5c06280d919fe012c09d809b023624b409485111a72365c07f84c3034a242a094c08301aa040c205815b133103560a880d480db00bc33f867d124e01540a88137020619440a181bf0ba1018e438808301f6234448280c910aa1b6c341867b125a046c039828b00c5004e04180fb11a2048c009867b0cfe19f44968927023601cc1458055120a0324031c44100c6282471c89fe80ab05440ac4013824600fc47e8871010605f407d88d10e521e5439286f90026015405e890b02b202640a8845f0caa056c06a85c700e605248118d050646084c1894055810603c439487b3023624b428880419c96029a009c0fb10e2020c0be86830db61e5439d8123120a03240a98013010602f4020814102aa0f1c02a4041810624440208f37119a01b2009c871010604a40098910825321c4041817d01f61a0c36d80c902a6031448288d10e521e5c3ab87950e761da4094890b027e39f43ad806d925a046c036413f90e2020c394876909da3b1c449412990e201542768893098634aa02ac43d07f500fe438808302fa03ec46887d705fa))) (q (q (ReplayFast.packedGroup 6 0x137c085812500220034023804300ea01ec03e8a99038a0a8c1ca805a802301940928001003e0024075802f019e000c0518059016e00cc00885770036043c11485d1078e0544232851b00dd00460dc867b0002196401a8111000200bc02c84df021a146c02880730896234c05a8aa901dd002600480c700010026075831900120054008831d000a03ac000802f125a244447e80831fa20d2428a84cb0f661ed438887531c063dc2008c0eb0012005418c80010026004200ac31b0061004e000802f01d6018c02b8013063203ec0028b8f020a01245b94013863a03c2004c3190032002418f801480230044009843900fd005616280eb000200bc0018059021e0494041883f002900261628008802b019415486630182008c08c4005800a0c6407580650cb20004001801f004a0c740618014804b0004002831901d6000c41f802f04b20194162801901460164041868d20721eca011c659042a206c0148110800b000400180eb0016019400d810f062e04940198025021a06e4051867b005e016400f86590f221c0c01a80830a2a008c19b82cd0ad215ac0628069022201b400284c3013a021a011c0650cb203ac00580a30cf6000400d810f062e049439487b3005e016400f8003006606e4012810d006a020c34686c904d6108c34186db025e00b432282ad05560b2414e8e8506a2008c196804d010900d632c87910e06137c814848f018a0db407082cc806703ac000802f016e019432c8126804b000401780eb00160164051851b08ca006c0878317024a000c05b8065025e06e433d802d0cb203fc3cf879500de1eb40b3834506561be41ab841b035612bc12285b9079a0134072401b800200bc075800b00b2028c00182fd107e009400d849b025d009617e8001004a142c67580bc804b000400180eb107e002c051802f016e0454075800b014619ec81c8064801700040178003016e007c06c8007062a038c05588cb1166002c012810d00da40bc26180b910662302013c0eb11ee009c032402b809e424c7f783c704261cfc78f40278372039c4964025800200bc45e849b10b9006e232892d11fa21c447c851b004d00160028012802f0004017867b016600dc1ff4015800200bc488892d010623e407e88fc802700bc2a0801182a200fa000c00100e2006c009865d002e03ac0128011062e096434182ef0e1202a404b4011804a03ac00b801b0026197416280150b6e000c177812f0146049402e867b027a0a2c2578703174a24ec04b8213002201e406e803900b100960098025000600f2012c013003604bc009865d01d60c5c12c87a30e961a0c38c8015002e035c02082ef000620fc49a8c970426037401a4017823a004e0528013004a001c32d8015002e0964341871901b201dc46588b321720f040158b9a802f0c54009c65b0036004c28580eb0121005607580170036000400a8033007604cc438403b8002006c00b80150066044432d803b0bb203e407a403b807603e4496403b9de21ecc74f80950cfa1a0c38c8ef10f660c9c21490570d1e0f1c31d850b1fd2048c09581588067196c088867d0d061c6477887b3006601042ec803a80830b14051403b8cfa03ec06b865b0f461d2c01ac0d100c900ce08888a510fa033419386f1006610a43478123078e026a00ac01b0076001c09880170cb604440008ef10f660054053803b000e005c08880410036196c00083171de21ecc03c867d008a3a7c01a80131222037c2858663009500d618b80790cfa035c01a8003128101164dd892d2016034a020c00702221764051403b822200ec2ec808e8077000400b865b02220c5c778878b0cfa01e43d1874b011618841da85b5077e37fc45e4015802a005e040805e802b044432d80ed0bb200ec00a8ef10f663a7c04a401581da196c088831700f23bc43d980151a82000c05b401582220c5400d865b1de21ecc00a83170cfa006c06586db0212005c097403b822203b432d867d019600ec38c878102223bc43d985d9064e03646a088e900d61a3c31d8663078e142c7f4812302aa0504010c8bd000e016200dc0030632006c162802100bd00ae109814500d10086000801b058a01cc00d8121008200ac41f831f0d021974177895511ae0a2c6528111027a1ca43cb87950042106438187b30eae30e437c8fe902c201141f88011012602c447f8096808b010400d82c5024200ac41f831f05de255432e868111ae32943cb8c391fd2048c3ca873b022224ec02280b701e624ec0a0809902ae052c1e3894501aa1e12022c6810cba032c01d90570e321cec2ea85db192e01a4109856f0ba601941e383790c3500ae00d80010a46006c32e80410d021e5437c8045063e0bbc46b821500562e52022c01b0cba1a043ca86f902220bbc022821300a60c7c0494053972a0c7c46b4045a16a3812020cf9f0037006c18c812911f900a60a8856f19e217442ea82130089006e18e831f11f200040398e610d021e5c61c8b9b04261ca43d982fd1fa203ac07680dd015d002607580a28003046c00d8e610012000449680830cf61ca43cb87b31872005418c88fd0692244400188f900ce392c0968054802b24b473080130a160102000c01b1cc200a43408797187238fc3bb80610f66000406d811b0146049400a8064807b0bbc04940298002002400d811b01ee01e4051805f0142) (ReplayFast.packedGroup 3 0x3ac18b80fa801b03ac07d400b80ca0dcc0028659087a005a004c005010d000e075800901d60c640058319001a000c019400d81d60c64002800d00ca003c0dc8087025e0dcc044802b0231003e18b8124801b03c418a80eb0013002418e800a8013000400180c7006600640074005801a03ac0518001000a019432c802f0106002402c801189962332004c009000a0044041817d025d00460028009000203ac0328659005e020c438892d1222132c0be88cc801b0024075800a800b00240028317001a0074007c01b021d00360028001003e137c05a88d30f262a6414a8251001d001600480eb00160004002802f003e)) (q (ReplayFast.packedGroup 2 0x4017808d00b1003e03285b30cb20004017800d011a0082006c0650b66000c00a400b80ca16cc001800f001a0c64009801100160056460800701050046009800d0632000c00280650cb20004017897f130e02ec0084013801e003418c811900ca16bc00280eb132223dc01389f3114a0dcc0158088801f) (q (ReplayFast.packedGroup 1 0x1942d980e90016000c0028001005e001c006800f12fe02ec33184cb1065001e03285b30006005403285b3000a004445b80070011004618e80650cb2) (ReplayFast.packedGroup 0 0x1d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29640 : (runProg 6 (evenMask 217) (s29640,get4 s29640 0) p29640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h60 h64 h66 h75 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29640 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4716 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,Z6067,Z999,Z999⟩,Z1951,Z2863⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5010 u60 60) u124 124),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1177,Z6892,Z1177,Z1177⟩,Z2145,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z5367 u114 114),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R Z1469 u30 30),Z7303,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2342 u110 110) u125 125),Z3563⟩,⟨⟨(R u32 Z778 32),(R (R Z5730 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z7799,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,(R Z2585 u54 54),Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4793 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z6766,Z1054,Z1054⟩,(R u7 Z1995 7),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5054 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u96 96),Z6940,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2210,(R Z3263 u125 125)⟩,⟨⟨(R Z598 u92 92),(R Z5407 u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u94 Z1547 94) u96 96),Z7440,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2425,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R Z5784 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u36 Z1820 36),(R Z2663 u116 116),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4874 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6822,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2044,(R u57 Z2944 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5176 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z7005,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2236,Z3385⟩,⟨⟨(R Z651 u79 79),(R (R Z5479 u60 60) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7531,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2452 u79 79),Z3701⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z5830 u60 60) u124 124),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u36 Z1836 36),(R Z2744 u54 54),Z4012⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4927,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1141 7),Z6860,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2086 57),(R u57 Z3029 57)⟩,⟨⟨Z479,(R (R Z5275 u60 60) u124 124),Z479,Z479⟩,⟨Z1359,Z7114,Z1359,Z1359⟩,(R (R Z2289 u100 100) u124 124),Z3488⟩,⟨⟨(R u7 Z707 7),Z5562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z7713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2504 u110 110) u128 128),Z3754⟩,⟨⟨(R Z969 u67 67),(R (R (R Z5858 u60 60) u114 114) u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1909,Z2836,(R (R Z4364 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6515,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z1971 u110 110) u118 118),Z2868⟩,⟨⟨(R u7 Z337 7),(R (R Z5027 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1196 32),Z6896,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R Z2162 u46 46),(R Z3232 u64 64)⟩,⟨⟨(R u28 Z563 28),(R Z5376 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u94 Z1474 94),Z7337,(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R Z2347 u125 125),Z3570⟩,⟨⟨Z799,(R (R (R Z5741 u60 60) u114 114) u124 124),Z799,Z799⟩,⟨(R u36 Z1773 36),Z7814,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 Z2623 52),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z6773,Z1067,Z1067⟩,(R u71 Z2010 71),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u71 Z369 71),(R (R Z5086 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z6950,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u75 Z2219 75),Z3326⟩,⟨⟨Z605,Z5414,Z605,Z605⟩,⟨(R u32 Z1560 32),Z7461,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2429,Z3620⟩,⟨⟨(R u65 Z851 65),(R (R Z5794 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z2669 36) 52),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4883 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1104 94),Z6832,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2064,(R u57 Z2948 57)⟩,⟨⟨Z446,(R (R Z5190 u60 60) u124 124),Z446,Z446⟩,⟨(R u28 Z1291 28),Z7056,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2246,Z3415⟩,⟨⟨Z657,(R (R (R Z5497 u60 60) u114 114) u124 124),Z657,Z657⟩,⟨(R u32 Z1614 32),Z7636,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2461,Z3712⟩,⟨⟨Z938,(R (R Z5835 u60 60) u124 124),Z938,Z938⟩,Z1879,Z2764,Z4084⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4944,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z6865,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2112 121),(R u57 Z3033 57)⟩,⟨⟨(R Z488 u66 66),Z5294,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u75 Z1386 75),Z7142,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R Z2294 u100 100) u124 124),Z3501⟩,⟨⟨(R u7 Z720 7),(R Z5573 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z7770,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u28 Z975 28),(R (R Z5864 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,Z1920,Z2850,(R (R Z4584 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4749 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6639,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z1977,Z2874⟩,⟨⟨(R u7 Z341 7),Z5037,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,Z6920,Z1205,Z1205⟩,(R (R Z2185 u110 110) u122 122),Z3254⟩,⟨⟨(R u75 Z576 75),(R (R Z5388 u60 60) u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1487,Z7366,Z1487,Z1487⟩,Z2404,Z3591⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5752 u60 60) u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1805,Z7850,Z1805,Z1805⟩,Z2655,Z3833⟩⟩,⟨⟨⟨Z162,(R (R Z4824 u60 60) u124 124),Z162,Z162⟩,⟨Z1074,Z6789,Z1074,Z1074⟩,(R u71 Z2018 71),(R u57 Z2935 57)⟩,⟨⟨(R u1 Z392 1),Z5101,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z6955,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u75 Z2224 75),Z3353⟩,⟨⟨Z625,Z5426,Z625,Z625⟩,⟨Z1579,Z7470,Z1579,Z1579⟩,Z2435,Z3651⟩,⟨⟨Z859,(R Z5806 u114 114),Z859,Z859⟩,(R u52 (R u36 Z1828 36) 52),(R u52 Z2679 52),Z3881⟩⟩,⟨⟨⟨Z268,(R (R Z4896 u60 60) u124 124),Z268,Z268⟩,⟨(R u94 Z1116 94),Z6848,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2076,(R u121 Z2961 121)⟩,⟨⟨Z453,(R (R Z5206 u60 60) u124 124),Z453,Z453⟩,⟨(R u94 Z1320 94),Z7070,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u36 Z2253 36),Z3447⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5504 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z7656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2477 u46 46) u64 64),Z3718⟩,⟨⟨Z945,(R Z5842 u114 114),Z945,Z945⟩,Z1897,(R (R Z2770 u118 118) u125 125),(R (R Z4184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4950 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z6871,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2121 121),(R u121 Z3057 121)⟩,⟨⟨(R u75 Z522 75),(R (R Z5308 u60 60) u124 124),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7163,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2316 u46 46),Z3519⟩,⟨⟨(R u32 Z761 32),Z5580,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u36 Z1723 36),Z7778,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2547 121),Z3764⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R (R Z5871 u60 60) u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z1924,Z2854,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4782 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z6728,Z1046,Z1046⟩,(R u7 Z1987 7),Z2878⟩,⟨⟨(R u71 Z361 71),(R Z5046 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,Z6934,Z1220,Z1220⟩,Z2189,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z583,(R Z5397 u114 114),Z583,Z583⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7399,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2411,Z3596⟩,⟨⟨(R u1 Z817 1),Z5773,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1815 u67 67) u100 100),Z2659,Z3854⟩⟩,⟨⟨⟨Z194,Z4861,Z194,Z194⟩,⟨Z1079,Z6810,Z1079,Z1079⟩,(R u71 Z2023 71),(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5155 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z6983,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u75 Z2230 75),Z3375⟩,⟨⟨(R Z646 u79 79),Z5460,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1597,Z7504,Z1597,Z1597⟩,Z2444,Z3670⟩,⟨⟨Z882,Z5815,Z882,Z882⟩,(R u52 (R u36 Z1832 36) 52),Z2735,Z3885⟩⟩,⟨⟨⟨Z288,(R (R Z4903 u60 60) u124 124),Z288,Z288⟩,⟨(R u7 Z1132 7),Z6856,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2080,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z462,(R (R Z5233 u60 60) u124 124),Z462,Z462⟩,⟨(R u28 Z1342 28),Z7076,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2269,Z3456⟩,⟨⟨(R u94 Z684 94),Z5541,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1689 65),Z7682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2489,Z3735⟩,⟨⟨Z952,(R (R Z5850 u60 60) u124 124),Z952,Z952⟩,Z1902,Z2827,(R (R Z4307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4964 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z6887,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2128 121),(R Z3069 u124 124)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R Z5325 u60 60) u124 124),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7296,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2321,Z3531⟩,⟨⟨Z771,Z5585,Z771,Z771⟩,⟨Z1729,Z7788,Z1729,Z1729⟩,(R Z2556 u114 114),Z3782⟩,⟨⟨(R u28 Z987 28),Z6041,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z1945 u46 46) u54 54),Z2858,(R (R (R Z4687 u60 60) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4721 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1002,Z6233,Z1002,Z1002⟩,Z1954,Z2864⟩,⟨⟨Z334,Z5013,Z334,Z334⟩,⟨Z1182,Z6893,Z1182,Z1182⟩,(R Z2157 u46 46),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z546,Z5369,Z546,Z546⟩,⟨(R Z1470 u30 30),Z7304,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3566⟩,⟨⟨Z780,(R Z5732 u114 114),Z780,Z780⟩,⟨(R (R Z1763 u66 66) u114 114),Z7804,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2613,Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4797 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z6767,Z1056,Z1056⟩,(R u7 Z1996 7),Z2914⟩,⟨⟨(R u71 Z366 71),Z5055,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u96 96),Z6941,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2212 u11 11),Z3317⟩,⟨⟨Z599,Z5408,Z599,Z599⟩,⟨Z1553,Z7453,Z1553,Z1553⟩,Z2426,Z3614⟩,⟨⟨(R u65 Z845 65),Z5785,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u52 (R u36 Z1821 36) 52),(R Z2664 u116 116),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6823,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u36 Z2047 36),(R u57 Z2945 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5181 u60 60) u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z7006,Z1282,Z1282⟩,Z2242,Z3386⟩,⟨⟨Z652,(R (R Z5486 u60 60) u124 124),Z652,Z652⟩,⟨(R Z1605 u79 79),Z7549,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R Z2453 u79 79),Z3707⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z5831,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R u52 (R u36 Z1837 36) 52),Z2757,(R (R Z4041 u60 60) u124 124)⟩⟩,⟨⟨⟨Z297,(R Z4931 u114 114),Z297,Z297⟩,⟨(R u7 Z1143 7),Z6862,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2089 57),(R u57 Z3030 57)⟩,⟨⟨Z482,Z5276,Z482,Z482⟩,⟨(R u75 Z1379 75),Z7124,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R Z2291 u124 124),Z3489⟩,⟨⟨(R u7 Z713 7),(R (R Z5564 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z7719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2505 u128 128),Z3756⟩,⟨⟨Z970,(R Z5859 u114 114),Z970,Z970⟩,Z1911,Z2839,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1019 u116 116),Z6585,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R (R Z1974 u110 110) u118 118),Z2869⟩,⟨⟨(R u7 Z338 7),Z5031,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1197 32),Z6897,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2171,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z566 28),(R (R Z5380 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u94 Z1475 94),Z7339,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2401,Z3582⟩,⟨⟨Z802,(R (R Z5745 u60 60) u124 124),Z802,Z802⟩,⟨Z1791,Z7823,Z1791,Z1791⟩,Z2632,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4811 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z6785,Z1070,Z1070⟩,(R u71 Z2012 71),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z370 71),Z5088,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z6951,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2220,Z3335⟩,⟨⟨Z609,(R (R Z5415 u60 60) u124 124),Z609,Z609⟩,⟨(R u32 Z1562 32),Z7463,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2430,Z3645⟩,⟨⟨(R u65 Z853 65),Z5795,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u36 Z1825 36),(R u52 (R u36 Z2672 36) 52),Z3878⟩⟩,⟨⟨⟨Z247,Z4884,Z247,Z247⟩,⟨(R u94 Z1107 94),Z6833,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2070,(R u121 Z2955 121)⟩,⟨⟨Z447,(R (R Z5192 u60 60) u124 124),Z447,Z447⟩,⟨(R u28 Z1302 28),Z7059,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u36 Z2247 36),Z3443⟩,⟨⟨Z663,(R Z5498 u114 114),Z663,Z663⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7652,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2463,Z3713⟩,⟨⟨Z940,Z5836,Z940,Z940⟩,Z1893,(R (R Z2766 u118 118) u125 125),(R (R Z4113 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4945,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z6866,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2115 121),(R u57 Z3034 57)⟩,⟨⟨(R Z490 u66 66),(R (R Z5296 u60 60) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u75 Z1387 75),Z7148,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2295,Z3503⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5575 u60 60) u114 114) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z7771,Z1706,Z1706⟩,(R u57 Z2512 57),Z3760⟩,⟨⟨Z976,(R (R Z5866 u60 60) u124 124),Z976,Z976⟩,Z1921,Z2851,(R (R Z4616 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6713,Z1023,Z1023⟩,(R u7 Z1981 7),Z2875⟩,⟨⟨(R u7 Z342 7),Z5038,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1209,Z6923,Z1209,Z1209⟩,(R Z2186 u122 122),Z3255⟩,⟨⟨(R u75 Z577 75),(R Z5391 u114 114),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1499 u125 125),Z7367,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2405,Z3593⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5759 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,Z1808,Z2656,Z3837⟩⟩,⟨⟨⟨Z184,Z4825,Z184,Z184⟩,⟨Z1075,Z6794,Z1075,Z1075⟩,(R u71 Z2019 71),(R u57 Z2936 57)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5113 u60 60) u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1268 121),Z6973,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u75 Z2225 75),Z3355⟩,⟨⟨Z632,Z5427,Z632,Z632⟩,⟨Z1590,Z7475,Z1590,Z1590⟩,Z2438,Z3663⟩,⟨⟨Z864,(R (R Z5809 u60 60) u124 124),Z864,Z864⟩,(R u36 Z1829 36),(R u52 (R u36 Z2682 36) 52),Z3882⟩⟩,⟨⟨⟨Z269,(R (R Z4899 u60 60) u124 124),Z269,Z269⟩,⟨(R u94 Z1119 94),Z6849,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2077 u100 100),(R u121 Z2962 121)⟩,⟨⟨Z456,(R Z5216 u114 114),Z456,Z456⟩,⟨(R u94 Z1331 94),Z7071,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2255,Z3449⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5506 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z7659,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2478 u46 46) u64 64),Z3719⟩,⟨⟨Z947,(R (R Z5845 u60 60) u124 124),Z947,Z947⟩,Z1898,(R Z2771 u125 125),(R (R Z4248 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4951,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z6874,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2123 121),(R u121 Z3058 121)⟩,⟨⟨(R u75 Z523 75),Z5309,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7293,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2318 u46 46),Z3522⟩,⟨⟨(R u32 Z768 32),(R (R Z5582 u60 60) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u36 Z1724 36),Z7779,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨(R u52 Z980 52),(R (R Z5872 u60 60) u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,Z1928,Z2855,(R (R Z4668 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4785,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z6744,Z1049,Z1049⟩,(R u7 Z1990 7),(R u52 Z2884 52)⟩,⟨⟨(R u71 Z362 71),(R (R Z5049 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z6935,Z1221,Z1221⟩,Z2190,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z585,(R (R Z5401 u60 60) u124 124),Z585,Z585⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7407,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2413,Z3608⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1816 u67 67) u100 100),(R Z2660 u116 116),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4862 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z6812,Z1082,Z1082⟩,Z2030,(R u57 Z2941 57)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5160,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1276 121),Z6985,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u75 Z2233 75),Z3378⟩,⟨⟨(R Z647 u79 79),(R (R Z5462 u60 60) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7505,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2449 u79 79),Z3675⟩,⟨⟨Z885,(R (R Z5816 u60 60) u124 124),Z885,Z885⟩,(R u36 Z1833 36),(R Z2740 u54 54),Z3886⟩⟩,⟨⟨⟨Z289,Z4914,Z289,Z289⟩,⟨(R u7 Z1135 7),Z6857,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2081 u100 100),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z469,Z5234,Z469,Z469⟩,⟨(R u28 Z1346 28),Z7078,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2272,Z3458⟩,⟨⟨Z689,(R Z5545 u114 114),Z689,Z689⟩,⟨(R u65 Z1692 65),Z7701,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2498,Z3737⟩,⟨⟨Z958,Z5851,Z958,Z958⟩,Z1903,Z2830,(R (R Z4308 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4969,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2131,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z5330,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R (R u28 Z1418 28) u60 60),Z7298,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2332,Z3534⟩,⟨⟨Z773,(R (R Z5586 u60 60) u124 124),Z773,Z773⟩,⟨Z1743,Z7790,Z1743,Z1743⟩,(R u52 Z2563 52),Z3783⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z6043,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R (R Z1948 u46 46) u54 54),Z2859,(R (R (R Z4688 u60 60) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4724 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z6257,Z1008,Z1008⟩,Z1957,Z2865⟩,⟨⟨(R u7 Z335 7),(R Z5015 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1191 32),Z6894,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2159 u46 46),Z3211⟩,⟨⟨(R u28 Z558 28),(R (R Z5371 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1471 u30 30),Z7316,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2345 u110 110) u125 125),Z3568⟩,⟨⟨Z795,Z5734,Z795,Z795⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),Z7808,(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,(R u52 Z2619 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4798,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1062,Z6771,Z1062,Z1062⟩,(R u7 Z1997 7),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R Z5056 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z6942,Z1235,Z1235⟩,(R Z2214 u11 11),Z3319⟩,⟨⟨Z602,(R (R Z5410 u60 60) u124 124),Z602,Z602⟩,⟨(R u32 Z1554 32),Z7457,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2427,Z3615⟩,⟨⟨(R u65 Z847 65),(R (R Z5786 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u36 Z1822 36),Z2665,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4881 u60 60) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6826,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2058,(R u57 Z2946 57)⟩,⟨⟨Z440,(R (R Z5185 u60 60) u124 124),Z440,Z440⟩,⟨Z1288,Z7012,Z1288,Z1288⟩,Z2243,Z3388⟩,⟨⟨Z653,(R (R Z5492 u60 60) u124 124),Z653,Z653⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7558,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2454,Z3708⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R Z5833 u60 60) u124 124),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u52 (R u36 Z1838 36) 52),Z2758,(R (R Z4044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4935 u60 60) u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u7 Z1145 7),Z6863,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2095 57),(R u57 Z3031 57)⟩,⟨⟨Z485,(R (R Z5283 u60 60) u124 124),Z485,Z485⟩,⟨(R u75 Z1381 75),Z7137,(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R (R Z2292 u100 100) u124 124),Z3498⟩,⟨⟨(R u7 Z714 7),Z5565,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z7727,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2506 u110 110) u128 128),Z3757⟩,⟨⟨Z971,(R (R (R Z5860 u60 60) u114 114) u124 124),Z971,Z971⟩,Z1914,Z2848,(R (R Z4416 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4745 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6589,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R (R Z1975 u110 110) u118 118),Z2872⟩,⟨⟨(R u7 Z339 7),(R (R Z5034 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1200 32),Z6898,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2177,(R Z3234 u64 64)⟩,⟨⟨(R u75 Z573 75),Z5381,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u94 Z1476 94),Z7349,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2402,Z3586⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5748 u60 60) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1802,Z7827,Z1802,Z1802⟩,Z2651,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z6786,Z1072,Z1072⟩,(R u71 Z2013 71),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z386,Z5092,Z386,Z386⟩,⟨(R u57 Z1245 57),Z6952,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u75 Z2222 75),Z3341⟩,⟨⟨Z615,(R (R Z5417 u60 60) u124 124),Z615,Z615⟩,⟨(R u32 Z1563 32),Z7464,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2432,Z3647⟩,⟨⟨(R u65 Z854 65),(R (R Z5800 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z2676 36) 52),Z3879⟩⟩,⟨⟨⟨Z261,(R (R Z4887 u60 60) u124 124),Z261,Z261⟩,⟨(R u94 Z1110 94),Z6834,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2071,(R u121 Z2956 121)⟩,⟨⟨Z450,(R Z5202 u114 114),Z450,Z450⟩,⟨(R Z1313 u30 30),Z7061,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2249,Z3445⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5501 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7654,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2472,Z3715⟩,⟨⟨Z942,(R (R Z5837 u60 60) u124 124),Z942,Z942⟩,Z1894,(R (R Z2767 u118 118) u125 125),(R (R Z4116 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4946 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z6868,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2117 121),(R u121 Z3055 121)⟩,⟨⟨(R Z491 u66 66),(R (R (R Z5301 u60 60) u114 114) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1389 u92 92),Z7154,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2310,Z3505⟩,⟨⟨Z758,(R Z5576 u114 114),Z758,Z758⟩,⟨Z1712,Z7772,Z1712,Z1712⟩,(R u57 Z2518 57),Z3762⟩,⟨⟨(R u52 Z977 52),(R (R Z5868 u60 60) u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,Z1922,Z2852,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z6715,Z1032,Z1032⟩,(R u7 Z1984 7),Z2876⟩,⟨⟨(R u7 Z343 7),(R (R Z5040 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z6925,Z1212,Z1212⟩,(R (R Z2187 u110 110) u122 122),Z3256⟩,⟨⟨(R u75 Z579 75),(R (R Z5395 u60 60) u124 124),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7379,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2407,Z3594⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5766 u60 60) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R (R Z1813 u67 67) u100 100),Z2657,Z3840⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z4857 u60 60) u124 124),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1076,Z6797,Z1076,Z1076⟩,(R u71 Z2021 71),(R u57 Z2937 57)⟩,⟨⟨(R u65 Z418 65),Z5114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z6975,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2226,Z3372⟩,⟨⟨Z635,(R (R Z5429 u60 60) u124 124),Z635,Z635⟩,⟨Z1592,Z7483,Z1592,Z1592⟩,Z2439,Z3665⟩,⟨⟨Z877,(R (R Z5812 u60 60) u124 124),Z877,Z877⟩,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z2685 36) 52),Z3883⟩⟩,⟨⟨⟨Z270,Z4900,Z270,Z270⟩,⟨(R Z1125 u118 118),Z6851,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2078 u100 100),(R u121 Z2963 121)⟩,⟨⟨Z457,Z5218,Z457,Z457⟩,⟨(R (R Z1338 u92 92) u122 122),Z7073,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u36 Z2257 36),Z3451⟩,⟨⟨Z679,(R (R Z5508 u60 60) u124 124),Z679,Z679⟩,⟨(R u1 Z1668 1),Z7660,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2480 u46 46) u64 64),Z3722⟩,⟨⟨Z948,(R (R Z5848 u60 60) u124 124),Z948,Z948⟩,Z1899,Z2825,Z4276⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z6885,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2125 121),(R u121 Z3059 121)⟩,⟨⟨(R u75 Z529 75),(R (R Z5310 u60 60) u124 124),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7294,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R Z2319 u46 46),Z3524⟩,⟨⟨Z769,Z5583,Z769,Z769⟩,⟨(R u36 Z1726 36),Z7783,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2550 121),Z3778⟩,⟨⟨(R u28 Z981 28),Z6029,(R u28 Z981 28),(R u28 Z981 28)⟩,Z1931,Z2856,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1050,Z6764,Z1050,Z1050⟩,(R u7 Z1992 7),(R u52 Z2885 52)⟩,⟨⟨(R u71 Z363 71),(R (R Z5052 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z6937,Z1224,Z1224⟩,Z2194,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z587,(R Z5404 u114 114),Z587,Z587⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7408,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2415,Z3609⟩,⟨⟨(R u1 Z830 1),(R Z5778 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1817 u67 67),(R Z2661 u116 116),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4866 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z6815,Z1088,Z1088⟩,(R u36 Z2041 36),(R u57 Z2942 57)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5163 u60 60) u124 124),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1277 121),Z6988,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u75 Z2234 75),Z3382⟩,⟨⟨(R Z649 u79 79),Z5468,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7513,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2450 u79 79),Z3677⟩,⟨⟨Z891,(R (R Z5821 u60 60) u124 124),Z891,Z891⟩,(R u52 (R u36 Z1834 36) 52),(R Z2741 u54 54),Z3976⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4919 u60 60) u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1137 7),Z6858,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2082 u100 100),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z470,(R (R Z5266 u60 60) u124 124),Z470,Z470⟩,⟨(R u28 Z1348 28),Z7079,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2275,Z3470⟩,⟨⟨(R u94 Z692 94),(R (R Z5549 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1694 65),Z7705,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2501 u110 110) u128 128),Z3738⟩,⟨⟨(R Z964 u67 67),(R (R Z5852 u60 60) u124 124),(R Z964 u67 67),(R Z964 u67 67)⟩,Z1905,Z2833,(R (R Z4361 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4977 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z6889,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5338 u60 60) u124 124),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1447,Z7300,Z1447,Z1447⟩,Z2334,Z3545⟩,⟨⟨(R u32 Z774 32),(R (R Z5715 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1760 u66 66) u100 100),Z7791,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u52 Z2564 52),Z3801⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z6047,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R (R Z1949 u46 46) u54 54),Z2860,(R (R Z4703 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4732 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1017 u92 92),Z6313,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1963,Z2866⟩,⟨⟨(R u7 Z336 7),(R (R Z5019 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1193 32),Z6895,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2161 u46 46),Z3231⟩,⟨⟨(R u28 Z560 28),Z5374,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1472 u30 30),Z7332,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3569⟩,⟨⟨Z797,(R (R Z5736 u60 60) u124 124),Z797,Z797⟩,⟨Z1765,Z7812,Z1765,Z1765⟩,(R u52 Z2620 52),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,Z6772,Z1064,Z1064⟩,(R u71 Z2007 71),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z368 71),(R (R Z5071 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z6943,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2217,Z3321⟩,⟨⟨Z603,(R (R Z5413 u60 60) u124 124),Z603,Z603⟩,⟨(R u32 Z1557 32),Z7458,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2428,Z3619⟩,⟨⟨(R u65 Z849 65),(R (R Z5788 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u36 Z1823 36),(R u52 Z2667 52),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z6831,Z1103,Z1103⟩,Z2059,(R u57 Z2947 57)⟩,⟨⟨Z441,(R (R Z5188 u60 60) u124 124),Z441,Z441⟩,⟨(R u28 Z1290 28),Z7053,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u36 Z2244 36),Z3390⟩,⟨⟨Z654,(R Z5495 u114 114),Z654,Z654⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7634,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2459,Z3710⟩,⟨⟨(R (R Z916 u66 66) u114 114),Z5834,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,Z1871,Z2761,Z4060⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4941,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z6864,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2105,(R u57 Z3032 57)⟩,⟨⟨(R Z487 u66 66),(R (R Z5290 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u75 Z1384 75),Z7141,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R (R Z2293 u100 100) u124 124),Z3500⟩,⟨⟨(R u7 Z719 7),(R (R Z5570 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z7769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2507,Z3758⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5862 u60 60) u114 114) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,Z1919,Z2849,(R (R Z4548 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6597,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R (R Z1976 u110 110) u118 118),Z2873⟩,⟨⟨(R u7 Z340 7),(R Z5036 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1202 32),Z6900,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2183 u110 110) u122 122),(R Z3235 u64 64)⟩,⟨⟨(R u75 Z574 75),(R Z5384 u114 114),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1485,Z7362,Z1485,Z1485⟩,Z2403,Z3589⟩,⟨⟨(R Z806 u79 79),(R (R Z5750 u60 60) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1803,Z7837,Z1803,Z1803⟩,Z2652,Z3830⟩⟩,⟨⟨⟨Z141,Z4816,Z141,Z141⟩,⟨Z1073,Z6788,Z1073,Z1073⟩,(R u71 Z2016 71),(R u57 Z2933 57)⟩,⟨⟨Z387,(R (R Z5100 u60 60) u124 124),Z387,Z387⟩,⟨(R u57 Z1248 57),Z6953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2223,Z3351⟩,⟨⟨Z621,(R Z5425 u114 114),Z621,Z621⟩,⟨Z1566,Z7469,Z1566,Z1566⟩,Z2433,Z3649⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5805 u60 60) u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z1827 36),(R u52 (R u36 Z2678 36) 52),Z3880⟩⟩,⟨⟨⟨Z267,(R (R (R Z4892 u60 60) u114 114) u124 124),Z267,Z267⟩,⟨Z1114,Z6835,Z1114,Z1114⟩,Z2072,(R u121 Z2957 121)⟩,⟨⟨Z452,Z5204,Z452,Z452⟩,⟨(R u94 Z1319 94),Z7064,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u36 Z2251 36),Z3446⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5502,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z7655,Z1659,Z1659⟩,(R (R Z2475 u46 46) u64 64),Z3716⟩,⟨⟨Z943,(R (R (R Z5841 u60 60) u114 114) u124 124),Z943,Z943⟩,Z1895,(R (R Z2769 u118 118) u125 125),(R (R Z4183 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4948,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z6869,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2119 121),(R u121 Z3056 121)⟩,⟨⟨(R Z492 u66 66),(R (R Z5305 u60 60) u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7159,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2313,Z3506⟩,⟨⟨Z759,(R (R Z5579 u60 60) u124 124),Z759,Z759⟩,⟨(R u36 Z1714 36),Z7777,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨(R u28 Z978 28),(R (R Z5869 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,Z1923,Z2853,(R (R Z4644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4766 u60 60) u124 124),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1044,Z6725,Z1044,Z1044⟩,(R u7 Z1986 7),Z2877⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1215,Z6928,Z1215,Z1215⟩,(R (R Z2188 u110 110) u122 122),Z3257⟩,⟨⟨(R u75 Z581 75),Z5396,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7384,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2409,Z3595⟩,⟨⟨(R u1 Z814 1),(R (R Z5772 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1814 u67 67) u100 100),Z2658,Z3841⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4860,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1077,Z6803,Z1077,Z1077⟩,(R u71 Z2022 71),(R u57 Z2939 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5146 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6976,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u75 Z2228 75),Z3373⟩,⟨⟨Z644,(R Z5458 u114 114),Z644,Z644⟩,⟨Z1594,Z7503,Z1594,Z1594⟩,Z2441,Z3666⟩,⟨⟨Z879,(R (R Z5814 u60 60) u124 124),Z879,Z879⟩,(R u36 Z1831 36),Z2719,Z3884⟩⟩,⟨⟨⟨Z287,(R (R Z4901 u60 60) u124 124),Z287,Z287⟩,⟨Z1129,Z6852,Z1129,Z1129⟩,(R Z2079 u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z459,(R (R Z5220 u60 60) u124 124),Z459,Z459⟩,⟨Z1341,Z7075,Z1341,Z1341⟩,(R u36 Z2260 36),Z3454⟩,⟨⟨(R u94 Z681 94),(R (R Z5540 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1672 1),Z7663,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2485,Z3733⟩,⟨⟨Z950,Z5849,Z950,Z950⟩,Z1900,Z2826,(R (R Z4305 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4962,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z6886,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2126 121),(R u121 Z3060 121)⟩,⟨⟨(R u75 Z535 75),(R (R Z5312 u60 60) u124 124),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7295,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R Z2320 u46 46),Z3527⟩,⟨⟨(R u32 Z770 32),(R (R Z5584 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u36 Z1727 36),Z7787,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u121 Z2551 121),Z3780⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z6031,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,Z1937,Z2857,(R (R (R Z4685 u60 60) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4791,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z6765,Z1053,Z1053⟩,(R u7 Z1993 7),Z2888⟩,⟨⟨(R u71 Z364 71),Z5053,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,Z6939,Z1227,Z1227⟩,Z2195,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z590,(R (R (R Z5406 u60 60) u114 114) u124 124),Z590,Z590⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7430,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2423,Z3610⟩,⟨⟨(R u65 Z840 65),(R (R Z5781 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z1819 36),(R Z2662 u116 116),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4867,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6821,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u36 Z2042 36),(R u57 Z2943 57)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5170 u60 60) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1279 121),Z7001,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u75 Z2235 75),Z3384⟩,⟨⟨Z650,(R (R Z5471 u60 60) u124 124),Z650,Z650⟩,⟨(R (R Z1603 u79 79) u96 96),Z7515,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2451 u79 79),Z3679⟩,⟨⟨Z892,(R (R (R Z5826 u60 60) u114 114) u124 124),Z892,Z892⟩,(R u52 (R u36 Z1835 36) 52),(R Z2743 u54 54),Z3988⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4926,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u7 Z1139 7),Z6859,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2083,Z3018⟩,⟨⟨Z476,(R Z5271 u114 114),Z476,Z476⟩,⟨Z1352,Z7091,Z1352,Z1352⟩,Z2281,Z3472⟩,⟨⟨(R Z700 u110 110),(R (R Z5557 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z7707,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2503 u110 110) u128 128),Z3739⟩,⟨⟨(R Z966 u67 67),(R (R (R Z5855 u60 60) u114 114) u124 124),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1908,Z2834,(R (R Z4363 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4978,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z6890,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2138,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z5339,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1461,Z7301,Z1461,Z1461⟩,Z2336,Z3546⟩,⟨⟨(R u32 Z777 32),(R (R Z5723 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z7798,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,(R u52 Z2576 52),Z3803⟩,⟨⟨Z997,Z6059,Z997,Z997⟩,(R (R Z1950 u46 46) u54 54),Z2862,(R (R Z4704 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29640 ok29640)
